"""Cross-check the local and graph calculations used at order 75."""
import argparse
import ast
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

from ceiling import profiles, build
from check_pair49 import check, universe
from check_root49 import canon, check_record, leaves
from g76 import largest, ordered, orbit
from pair49 import DATA, catalogue
from root49 import bases, cover, labels, patterns

if not __debug__:
    raise RuntimeError("assertions required")

PAIRS = list(combinations(range(4), 2))
NEED = {(9, 9): 15, (9, 10): 14, (10, 10): 13}


def splits(n, k):
    if k == 1:
        yield (n,)
    else:
        for v in range(n + 1):
            for rest in splits(n - v, k - 1):
                yield (v,) + rest


def input_rows(target):
    for z, m, p in profiles(build()):
        start = 1 + sum(map(bool, z)) + sum(p)
        if start + 28 + 3*m < target:
            continue
        cell = [start - bool(z[i]) - sum(n for e, n in zip(PAIRS, p) if i not in e)
                for i in range(4)]
        top = tuple(10 if i < m else 7 - (cell[i] >= 10) for i in range(4))
        if start + sum(top) >= target:
            yield z, m, p, top, start + sum(top)


def counts_at(target, inputs):
    for z, m, p, top, upper in inputs:
        for loss in splits(upper-target, 4):
            s = tuple(x-y for x, y in zip(top, loss))
            assert min(s) >= 0
            d, c, a, b = sorted(range(4), key=s.__getitem__)
            load = s[c]+s[d]+p[PAIRS.index(tuple(sorted((c, d))))]
            yield (s[a], s[b]), s[c], s[d], load, s, p, z


def projection(file):
    inputs = list(input_rows(48))
    shapes = Counter()
    counts = Counter()
    minima = {}
    for key, c, d, load, s, p, z in counts_at(48, inputs):
        counts[key] += 1
        if c < 6 or key not in NEED:
            shapes[canon(s, p, z)[:2]] += 1
        else:
            assert load >= NEED[key]
            minima[key] = min(minima.get(key, 100), load)
    assert minima == NEED
    assert counts == {(10, 10): 67718, (9, 10): 12250, (9, 9): 851, (8, 10): 72, (6, 10): 4}
    assert len(shapes) == 14 and sum(shapes.values()) == 79
    print('Score 48 before overlap exclusions', sum(counts.values()), sorted(counts.items()))
    print('Exceptions', sum(shapes.values()), 'shapes', len(shapes), 'ordinary minima', sorted(minima.items()))
    if file:
        decoded, records, special = (ast.literal_eval(block.split(': list')[0].strip().replace(';', ','))
                                     for block in file.read_text().split('=')[1:])
        assert decoded == [[sorted(a) for a in g] for g in catalogue]
        assert sorted(records) == sorted([*z, m, *p, *top, u] for z, m, p, top, u in inputs)
        assert special == [list(s+p) for s, p in sorted(shapes)]
        print('Exact Coq matches for', len(decoded), 'types,', len(records), 'inputs and', len(special), 'shapes')
    return sorted(shapes)


def exceptional(shapes):
    stats = Counter()
    for s, p in shapes:
        h = 47 - sum(s) - sum(p)
        assert 0 <= h <= 4
        known = set()
        for z in labels(h):
            stats['assignments'] += 1
            for F in bases(s, p, z):
                # Only the first singleton cell is needed. Permit extra
                # exterior points in the independent one-row replay.
                T = tuple(patterns([0]*4, F, 0))
                cost, tickets = cover(T, F, 0)
                cut = dict(kind='cover', cost=cost, point=0, pairs=[sorted(a) for a in tickets])
                row = dict(rows=[sorted(a) for a in F], cut=cut)
                known.add(check_record(s, p, h, row))
                stats['bases'] += 1
        rebuilt = set(leaves(s, p, h, stats))
        assert known == rebuilt
        stats['signatures'] += len(known)
    assert stats['bases'] == 65
    print('Exceptional exterior search and one-row replay', sorted(stats.items()))


def paired():
    pending = set(universe())
    costs = Counter()
    assert len(pending) == 9216
    for row in json.loads(DATA.read_text())['rows']:
        pending.remove(check(row))
        i, j, _, _, kind, cost, _ = row
        if kind == 'short':
            assert cost < NEED[i, j]
        costs[i, j, kind] = max(costs[i, j, kind], cost)
    assert not pending
    print('Repriced 9216 placements', sorted(costs.items()))


def graph():
    p = {v for v in ordered(75) if all(v[i]+v[i-1] >= 28 for i in range(5))}
    reps = {min(orbit(v)) for v in p}
    assert len(reps) == 92 and all(largest(v, 28) is None for v in p)
    print('Five groups at degree 28', len(p), 'ordered and', len(reps), 'classes, none feasible')
    V = range(8)
    N = [{(i+j) % 8 for j in (1, 4, 7)} for i in V]
    independent = [frozenset(S) for k in range(9) for S in combinations(V, k)
                   if all(not N[i].intersection(S) for i in S)]
    assert max(map(len, independent)) == 3
    assert [S for S in independent if len(S) == 3] == sorted(N, key=lambda S: sorted(S))
    for S in independent:
        for i in V:
            credit = len(S.intersection([i, i-1 if i else 7, (i+1) % 8]))+2-len(S)
            assert credit >= 0
            if len(S) == 3:
                assert credit == (S == N[i])
    # Check the class size equations independently of the inverse formula.
    valid = []
    for w in product([9, 10], repeat=8):
        if sum(w) != 75:
            continue
        d = tuple(sum(w[j] for j in q) for q in N)
        if min(d) >= 28:
            i = d.index(29)
            assert sorted(d) == [28]*7+[29]
            assert w[i:] + w[:i] == (10, 10, 9, 9, 9, 9, 9, 10)
            valid.append(w)
    assert len(valid) == 8
    print('Frame', len(independent), 'independent subsets, 8 triples and 8 rotated size vectors')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coq', type=Path)
    args = parser.parse_args()
    exceptional(projection(args.coq))
    paired()
    graph()
