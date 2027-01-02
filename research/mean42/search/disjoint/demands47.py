"""Test two uniform demands at order 74, without clique or shared-base filters."""
from collections import Counter, defaultdict
import gzip
from itertools import combinations
import json
from math import comb, perm

from check_frontier73 import DATA, decode, legal, orbit, symmetry
from check_pair49 import charge
from check_shapes47 import read_shapes
from frontier73 import catalogue, mask, price

if not __debug__:
    raise RuntimeError('assertions required')

SIZES = ((7, 10), (8, 9), (8, 10), (9, 9))


def minimal_costs(g, h):
    # Test each trace by subtracting the intersection with it. Use
    # the full list of inclusion-minimal traces as a candidate cover.
    pts = sorted(set().union(*g, *h))
    eligible = [frozenset(t) for k in range(5) for t in combinations(pts, k)
                if legal(g, h, frozenset(t))]
    nonempty = [x for x in eligible if x]
    tickets = [x for x in nonempty if not any(y < x for y in nonempty)]
    assert all(any(y <= x for y in tickets) for x in nonempty)
    return (frozenset() in eligible, *(charge([x for x in tickets if len(x) <= k], g+h)
                                       for k in (4, 3, 2)))


def bit_costs(g, h):
    # Independent direct equality-of-intersections test on every subset.
    left = tuple(map(mask, g))
    right = tuple(map(mask, h))
    pairs = [(x, y, x & y) for x in left for y in right]
    support = set().union(*g, *h)
    assert support == set(range(len(support)))
    tickets, empty = [], False
    for t in range(1 << len(support)):
        if t.bit_count() > 4 or any(v & t == v for v in tickets):
            continue
        if not any(x & t == z == y & t for x, y, z in pairs):
            if t:
                tickets.append(t)
            else:
                empty = True
    return (empty, *(sum(price(x, left+right) for x in tickets if x.bit_count() <= k)
                     for k in (4, 3, 2)))


def classify(costs, sizes):
    # V has L+27 rows, of which L meet R and at least p meet it in
    # the complementary pair. A nonempty trace bound uses one witness.
    empty, full, short, tiny = costs
    load, p = (15, 1) if sum(sizes) == 17 else (14, 0)
    if empty:
        assert 34+full < 27+load
        return 'nonempty', full
    if full < 27+load:
        return 'full', full
    if short < load:
        return 'short', short
    assert tiny < p
    return 'two', tiny


def run():
    rows = json.loads(gzip.decompress(DATA.read_bytes()))['rows']
    seen, tally, limits = defaultdict(set), defaultdict(Counter), defaultdict(Counter)
    for i, j, t, weight, _ in rows:
        sizes = len(catalogue[i]), len(catalogue[j])
        if sizes not in SIZES:
            continue
        current = orbit(i, j, t)
        assert weight == len(current) and seen[i, j].isdisjoint(current)
        seen[i, j].update(current)
        g, h = decode(i, j, t)
        costs = minimal_costs(g, h)
        assert costs == bit_costs(g, h)
        key, amount = classify(costs, sizes)
        tally[sizes][key] += 1
        limits[sizes][key] = max(limits[sizes][key], amount)
    raw = Counter()
    for i, f in enumerate(catalogue):
        for j, g in enumerate(catalogue):
            sizes = len(f), len(g)
            if i <= j and sizes in SIZES:
                n, m = symmetry(i)[0], symmetry(j)[0]
                assert len(seen[i, j]) == sum(comb(m, k)*perm(n, k) for k in range(min(m, n)+1))
                raw[sizes] += len(seen[i, j])
    shapes = Counter()
    for (a, b, c, d), p in read_shapes():
        if (c, d) not in SIZES:
            assert c == 6
            continue
        assert a+b+p[0] >= (15 if c+d == 17 else 14)
        assert c+d == 18 or p[0] >= 1
        shapes[c, d] += 1
    assert shapes == {(7, 10): 10, (8, 9): 11, (8, 10): 89, (9, 9): 7}
    for k in SIZES:
        print(k, 'shapes', shapes[k], 'raw', raw[k], 'orbits', sum(tally[k].values()),
              'covers', sorted(tally[k].items()), 'maxima', sorted(limits[k].items()))
    print('All', len(seen), 'type pairs,', sum(raw.values()), 'raw overlaps,',
          sum(sum(v.values()) for v in tally.values()), 'orbits,', sum(shapes.values()), 'shapes')
    # Checks of strict inequalities. A cover meeting its demand is insufficient.
    for costs, sizes in [((False, 42, 15, 1), (7, 10)), ((False, 41, 14, 0), (9, 9)),
                         ((True, 7, 0, 0), (8, 10))]:
        try:
            classify(costs, sizes)
        except AssertionError:
            continue
        raise AssertionError('accepted an equality at the demand')
    print('Rejected three boundary corruptions')


if __name__ == '__main__':
    run()
