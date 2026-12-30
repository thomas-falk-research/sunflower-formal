"""Replay two rooted searches, compare labelled records and check Guards13.v."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from tickets import HERE, catalogue, cov, points

if not __debug__:
    raise RuntimeError('assertions required')

def mask(row):
    return sum(1 << x for x in row)

anchors = {i: (7, *(mask(t) << 3 for t in K))
           for i, K in enumerate(catalogue) if 1 <= len(K) <= 6}
assert set(anchors) == set(range(1, 59))

@cache
def fixed(tag):
    X = set().union(*map(points, anchors[tag]))
    assert X == set(range(len(X)))
    return frozenset(X)

@cache
def renamed(tag, extra):
    # Canonicalize just the root and fresh labels. Keep every label of
    # the disjoint triple family fixed. Ignore unused labels in small tests.
    n = len(fixed(tag))
    return [dict(zip((0, 1, 2, *extra), (*r, *v)))
            for r in permutations(range(3))
            for v in permutations(range(n, n+len(extra)))]

def normalize(tag, F):
    extra = tuple(sorted(set().union(*F) - fixed(tag)))
    return tag, min(tuple(sorted(sum(1 << perm.get(x, x) for x in t) for t in F))
                    for perm in renamed(tag, extra))

def valid(F, p):
    return (all(sum(t.isdisjoint(u) for t in F) <= p for u in F) and
            all(a & b != a & c or a & c != b & c for a, b, c in combinations(F, 3)))

def literal(tag, d, n):
    base = tuple(map(points, anchors[tag]))
    assert len(fixed(tag)) <= n
    add = [frozenset(t) for t in combinations(range(n), 3)
           if set(t) & base[0] and set(t) != base[0]]
    return {normalize(tag, base + a) for a in combinations(add, d-len(base))
            if valid(base + a, len(base)-1)}

def search(exe, jobs, d, n=None):
    data = ''.join(' '.join(map(str, [i, len(catalogue[i]), d,
                    *map(mask, catalogue[i])]))+'\n' for i in jobs)
    result = run([exe], input=data, capture_output=True, text=True, check=True)
    trace = [list(map(int, l.split())) for l in result.stderr.splitlines()]
    assert [t[0] for t in trace] == jobs
    found = set()
    count = Counter()
    for line in result.stdout.splitlines():
        i, *a = map(int, line.split())
        assert i in jobs and tuple(a[:len(anchors[i])]) == anchors[i]
        assert len(a) == len(set(a)) == d
        F = tuple(map(points, a))
        assert all(len(t)==3 for t in F) and valid(F, len(catalogue[i]))
        assert sum(t.isdisjoint(F[0]) for t in F) == len(catalogue[i])
        count[i] += 1
        if n is None or len(set().union(*F)) <= n:
            found.add(normalize(i, F))
    if exe.name == 'rooted13':
        assert all(count[i]==c for i, _, c in trace)
    return found, sum(t[1] for t in trace), sum(count.values())

def verify_table(records):
    text = (HERE/'Guards13.v').read_text()
    rows = []
    histogram = Counter()
    failures = 0
    for i, a in sorted(records):
        G = list(map(points, a))
        X = set().union(*G)
        covers = [t for r in range(5) for t in cov(G, r)]
        def works(x):
            off = [t for t in covers if x not in t]
            return all(len(t)==4 for t in off) and len(off)<=sum(x in t for t in G)
        y = next(x for x in sorted(X) if works(x))
        failures += not works(-1)
        histogram[len(catalogue[i]), sum(y not in t for t in covers)] += 1
        rows.append(' (['+';'.join(map(str, a))+']%N,'+str(y)+'%nat)')
    assert len(rows)==len(set(rows))==217 and failures==217
    block = text.split('list (list N * nat) := [\n')[1].split('].\n')[0]
    assert block == ';\n'.join(rows)
    print('Peak and avoiding-cover counts', sorted(histogram.items()))
    print('Absent-label mutation fails for', failures, 'records')

def main(exes):
    controls = Counter()
    for d in (3, 4, 5, 8, 9, 10):
        for n in ((6, 7) if d <= 5 else (6,)):
            jobs = [i for i in anchors if len(anchors[i])<=d and len(fixed(i))<=n]
            expected = set()
            for i in jobs:
                s = literal(i, d, n)
                controls[bool(s)] += 1
                expected.update(s)
            for exe in exes:
                found, _, _ = search(exe, jobs, d, n)
                assert found==expected, (d,n,exe.name,len(found),len(expected))
    assert all(controls[b] for b in (True,False))
    print('Literal controls positive', controls[True], 'negative', controls[False])
    for d in range(13, 18):
        previous = None
        for exe in exes:
            found, nodes, outputs = search(exe, list(anchors), d)
            print(exe.name, 'size', d, 'jobs', len(anchors), 'nodes', nodes,
                  'outputs', outputs, 'normalized', len(found), flush=True)
            if previous is not None:
                assert previous==found
            previous = found
        print('Normalized counts by peak', sorted(Counter(len(catalogue[i]) for i,_ in found).items()))
        if d==13:
            verify_table(found)
        elif d>=15:
            assert not found
    print('PASS both searches and exact Coq table comparison')

if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        programs = []
        for name in ('rooted13', 'order13'):
            exe = Path(tmp)/name
            run(['g++', '-std=c++17', '-O2', '-Wall', '-Wextra', '-pedantic',
                 HERE/(name+'.cpp'), '-o', exe], check=True)
            programs.append(exe)
        main(programs)
