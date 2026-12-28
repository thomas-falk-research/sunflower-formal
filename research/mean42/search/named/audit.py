"""Independent literal set verification, without solver or generation imports."""
from itertools import combinations, permutations, product
from collections import Counter


def audit(rows, n, record, floor=0, allow_flowers=False):
    if not __debug__:
        raise RuntimeError("use an interpreter with assertions enabled")
    assert len(set(rows)) == len(rows), 'duplicate'
    assert all(type(a) is int and 0 <= a < 2**n for a in rows), 'domain'
    pts = range(n)
    F = [frozenset(x for x in pts if 2**x & a) for a in rows]
    assert all(len(a) == 4 for a in F), 'rank'
    # Use every triple of distinct original rows, including empty core.
    violations = sum(a & b == a & c == b & c for a, b, c in combinations(F, 3))
    assert allow_flowers or not violations, 'sunflower'
    M = sum(bool(a & b) for a, b in product(F, repeat=2))
    assert M == record['M'] and M >= floor, 'meetings'
    assert (M-len(F)) % 2 == 0
    def binary(s):
        return sum(2**x for x in s)
    d, q, r = Counter(), Counter(), Counter()
    for a in F:
        d.update(a)
        q.update(permutations(a, 2))
        r.update(combinations(sorted(a), 3))
    assert record['d'] == {x: d[x] for x in pts}
    assert record['q'] == {s: q[s] for s in permutations(pts, 2)}, 'pair table'
    assert record['r'] == {s: r[s] for s in combinations(pts, 3)}, 'triple table'
    assert max(q.values(), default=0) <= 6 and max(r.values(), default=0) <= 2
    assert set(record['graph']) == set(record['q']) and set(record['repl']) == set(record['r'])
    assert set(record['hist']) == set(record['links']) == set(pts)
    exceptions = []
    for x in pts:
        L = [a-{x} for a in F if x in a]
        assert sorted(binary(t) for t in L) == list(record['links'][x])
        if L:
            # A split link has intersection as an equivalence relation.
            near = [{i for i, s in enumerate(L) if s & t} for t in L]
            if any(near[i] != near[j] for i in range(len(L)) for j in near[i]):
                exceptions.append(x)
            for t, hood in zip(L, near):
                k = sum(q[x, y] for y in t) - sum(r[tuple(sorted((x, y, z)))]
                                                   for y, z in combinations(t, 2)) + 1
                assert k == len(hood)
        assert sum(q[x, y] for y in pts) == 3*d[x]
        hist = record['hist'][x]
        assert len(hist) == 7
        for j in range(7):
            assert hist[j] == tuple(y for y in pts if x != y and q[x, y] == j), 'neighbour identity'
        for y in pts:
            if y == x:
                continue
            edges = sorted(binary(a-{x, y}) for a in F if {x, y} <= a)
            assert edges == list(record['graph'][x, y]), 'shared graph'
            assert sum(r[tuple(sorted((x, y, z)))] for z in pts if z != x and z != y) == 2*q[x, y]
    for t in combinations(pts, 3):
        v = sorted(binary(a-set(t)) for a in F if set(t) <= a)
        assert v == list(record['repl'][t]), 'replacement'
    assert record['exceptional'] == tuple(exceptions), 'link class'
    return violations
