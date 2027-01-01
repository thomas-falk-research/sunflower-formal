"""External experiment at order 73. No Coq theorem imports this search."""
import argparse
from collections import Counter
from functools import cache
import gzip
from itertools import combinations, permutations
import json
from pathlib import Path

from check_frontier74 import grow
from check_root49 import bits, canon, sig, PAIRS
from g74 import counts_at, input_rows
from pair49 import catalogue, mask, price, traces
from root49 import patterns, cover

if not __debug__:
    raise RuntimeError("assertions required")

OUT = Path(__file__).resolve().parents[2]/'results/disjoint-frontier73.json.gz'


@cache
def aut(i):
    family = catalogue[i]
    n = len(set().union(*family))
    return [p+(n,) for p in permutations(range(n))
            if all(frozenset(p[x] for x in r) in family for r in family)]


def representatives(i, j):
    n = len(set().union(*catalogue[i]))
    m = len(set().union(*catalogue[j]))
    seen = set()
    for k in range(min(n, m)+1):
        for domain in combinations(range(m), k):
            for image in permutations(range(n), k):
                mapping = dict(zip(domain, image))
                t = tuple(mapping.get(v, n) for v in range(m))
                if t in seen:
                    continue
                orbit = {tuple(p[t[x]] for x in q[:m]) for p in aut(i) for q in aut(j)}
                assert not seen.intersection(orbit)
                seen.update(orbit)
                new = iter(range(n, n+m-k))
                f = [next(new) if x == n else x for x in t]
                g = tuple(map(mask, catalogue[i]))
                h = tuple(mask(f[x] for x in a) for a in catalogue[j])
                yield g, h, t, len(orbit)


def intersecting(triples):
    # Largest pairwise-intersecting subset of a list of distinct triples.
    def search(n, pool):
        nonlocal best
        best = max(best, n)
        while n+len(pool) > best:
            t = pool.pop()
            search(n+1, [x for x in pool if x & t])
    best = 0
    search(0, list(triples))
    return best


def capacities(g, h):
    known = g+h
    pairs = [(a, b, a & b) for a in g for b in h]
    valid = [w for w in traces(max(known).bit_length())
             if not any(w & a == w & b == z for a, b, z in pairs)]

    def pay(items):
        tickets = []
        for w in items:
            if not any(v & w == v for v in tickets):
                tickets.append(w)
        return sum(price(t, known) for t in tickets)

    # Rows with an empty trace require the disjoint-neighbor bound.
    upper = min(34 + pay(w for w in valid if w & x)
                - sum(not x & y for y in known) for x in known)
    if 0 in valid:
        return upper, 100, 100, 100
    short = [w for w in valid if w.bit_count() < 4]
    tiny = [w for w in short if w.bit_count() < 3]
    # If there is no short trace of size <=2, each remaining singleton
    # triple lies entirely on this support. Otherwise skip this test.
    return (min(upper, pay(valid)), pay(short), pay(tiny),
            100 if tiny else intersecting(short))


def placements():
    for i, family in enumerate(catalogue):
        if len(family) < 7:
            continue
        for j in range(max(i, 70), 72):
            for g, h, t, size in representatives(i, j):
                yield [i, j, list(t), size, list(capacities(g, h))]


def partition(rows, order=73):
    table = {}
    for i, j, t, size, caps in rows:
        table.setdefault((len(catalogue[i]), len(catalogue[j])), set()).add(tuple(caps))

    @cache
    def limit(key, c, p, outside):
        return max((min(u-outside, b) for u, b, a, r in table[key]
                    if a >= p and r >= c), default=-1)

    for m in (49, 48, 47, 46):
        special = Counter()
        total = 0
        for _, _, _, _, s, p, z in counts_at(m, input_rows(m)):
            total += 1
            for a, b in PAIRS:
                key = tuple(sorted((s[a], s[b])))
                if key not in table:
                    continue
                d, c = sorted(set(range(4))-{a, b})
                t = p[PAIRS.index((d, c))]
                if s[c]+s[d]+t > limit(key, max(s[c], s[d]), t, order-m):
                    break
            else:
                special[canon(s, p, z)[:2]] += 1
        print('Score', m, 'records', total, 'exterior records', sum(special.values()),
              'shapes', len(special))
        for (s, p), v in sorted(special.items()):
            yield [m, list(s), list(p), v]


def unroll(signature):
    f = [frozenset(range(4))]
    cells = sorted({t for field in signature for t in field})
    for t in cells:
        d = {j: field.count(t) for j, field in enumerate(signature, 4) if t in field}
        base = frozenset(x for x in range(4) if t >> x & 1)
        if len(d) <= 2:
            f.append(base | frozenset(d))
        else:
            f.extend(base | {a, b} for a, b in combinations(d, 2) if max(d[a], d[b]) == 2)
    assert sig([bits(r) for r in f]) == tuple(map(tuple, signature))
    return f


def extend(q):
    m, s, p, _ = q
    h = m-1-sum(p)-sum(s)
    assert 0 <= h <= 4
    stats = Counter()
    bases = grow(s, p, h, stats)
    out = []
    for signature in sorted(bases):
        f = unroll(signature)
        for i in range(4):
            allowed = tuple(patterns([0]*4, f, i))
            if not all(len(t) >= 2 for t in allowed):
                continue
            x, y = cover(allowed, f, i)
            if x < s[i]:
                out.append([list(map(list, signature)), i, x, [sorted(z) for z in y]])
                break
        else:
            out.append([list(map(list, signature)), 4, 0, []])
    return [q, stats['attempts'], out]


def maps_to_base(signature, g, h, left=0, right=3):
    # The base uses points from 4 onward. Every point either occurs on
    # a different support label, or is absent from the aligned groups.
    f = unroll(signature)
    base = list(map(bits, f))
    n = max(g+h).bit_length()
    used = (1 << len(signature))-1
    choices = [[mask(t) >> 4 for t in patterns([0]*4, f, i)] for i in (left, right)]

    def fit(todo, free, names, projected):
        if not todo:
            new = iter(range(4+len(signature), 4+len(signature)+n))
            rename = [x << 4 if x else 1 << next(new) for x in names]
            rows = base[:]
            for i, group in ((left, g), (right, h)):
                for v in group:
                    r = (1 << i)+sum(rename[j] for j in range(n) if v >> j & 1)
                    if any(x & y == x & r == y & r for x, y in combinations(rows, 2)):
                        return False
                    rows.append(r)
            return True
        bit = todo & -todo
        known = used ^ (todo-bit)
        for j in [-1]+[a for a in range(n) if free >> a & 1]:
            target = 0 if j < 0 else 1 << j
            after = []
            for group, partial, allowed in zip((g, h), projected, choices):
                v = [w | bit if q & target else w for w, q in zip(partial, group)]
                if any(all(x & known != w for x in allowed) for w in v):
                    break
                after.append(v)
            else:
                if j >= 0:
                    names[j] = bit
                if fit(todo-bit, free-target, names, after):
                    return True
                if j >= 0:
                    names[j] = 0
        return False

    return fit(used, (1 << n)-1, [0]*n, ([0]*len(g), [0]*len(h)))


def lock(rows, shapes):
    trials = 0
    for (m, s, p, _), _, records in shapes:
        for signature, i, _, _ in records:
            if i < 4:
                continue
            assert (s[0], s[3]) == (7, 9)
            demand = p[PAIRS.index((1, 2))]
            load = demand+s[1]+s[2]
            for a, b, t, _, (all_rows, short, tiny, clique) in rows:
                if (len(catalogue[a]), len(catalogue[b])) != (7, 9):
                    continue
                if (all_rows < load+73-m or short < load or tiny < demand
                        or clique < max(s[1], s[2])):
                    continue
                n = len(set().union(*catalogue[a]))
                fresh = iter(range(n, n+len(t)))
                names = [x if x < n else next(fresh) for x in t]
                g = tuple(map(mask, catalogue[a]))
                h = tuple(mask(names[y] for y in x) for x in catalogue[b])
                assert not maps_to_base(signature, g, h)
                trials += 1
    print('Shared-label tests', trials)
    assert trials == 17


def emit():
    rows = list(placements())
    print('Paired representatives', len(rows), 'raw overlaps', sum(r[3] for r in rows))
    from multiprocessing import Pool
    with Pool(2) as pool:
        data = dict(rows=rows, shapes=pool.map(extend, list(partition(rows)), chunksize=1))
    lock(rows, data['shapes'])
    OUT.write_bytes(gzip.compress(json.dumps(data, separators=(',', ':')).encode(), mtime=0))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true', required=True)
    parser.parse_args()
    emit()
