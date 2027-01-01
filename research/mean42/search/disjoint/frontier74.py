"""Exploratory order-74 certificates. These are outside the Coq proof."""
import argparse
from collections import Counter
import gzip
from itertools import combinations, permutations
import json
from pathlib import Path

from check_root49 import canon
from g74 import counts_at, input_rows
from pair49 import catalogue, mask, price, traces
from root49 import labels, bases, patterns, cover

if not __debug__:
    raise RuntimeError('assertions required')

OUT = Path(__file__).resolve().parents[2]/'results/disjoint-frontier74.json.gz'


def partition():
    records = []
    for n in (49, 48, 47):
        inputs = list(input_rows(n))
        shapes, pairs, loads = Counter(), Counter(), {}
        for k, c, d, y, s, p, z in counts_at(n, inputs):
            eligible = k in {(9, 9), (9, 10), (10, 10), (8, 10)}
            if k == (7, 10):
                eligible = y >= 15 and y > c+d
            if c >= 6 and eligible:
                pairs[k] += 1
                loads[k] = tuple(map(min, loads.get(k, (100,)*3), (c, d, y)))
            else:
                shapes[canon(s, p, z)[:2]] += 1
        print('Meeting', n, 'total', sum(pairs.values())+sum(shapes.values()),
              'pairs', sorted(pairs.items()), 'minima', sorted(loads.items()),
              'exceptional', sum(shapes.values()), 'shapes', len(shapes))
        for (s, p), multiplicity in sorted(shapes.items()):
            h = n-1-sum(p)-sum(s)
            assert 0 <= h <= 4
            rows = []
            for z in labels(h):
                for F in bases(s, p, z):
                    T = tuple(patterns([0]*4, F, 0))
                    assert all(len(t) >= 2 for t in T)
                    cost, tickets = cover(T, F, 0)
                    assert cost < s[0]
                    cut = dict(kind='cover', point=0, cost=cost, pairs=[sorted(t) for t in tickets])
                    rows.append(dict(rows=[sorted(a) for a in F], cut=cut))
            records.append([n, list(s), list(p), multiplicity, rows])
    print('Residual shapes', len(records), 'bases', sum(len(r[4]) for r in records))
    return records


def decide(g, h, n):
    pairs = [(a, b, a & b) for a in g for b in h]
    allowed = [t for t in traces(n) if not any(t & a == t & b == u for a, b, u in pairs)]
    if 0 in allowed:
        assert all(t.bit_count() == 3 for t in allowed if t)
        cost = sum(price(t, g+h) for t in allowed if t)
        assert cost <= 10-len(g)
        return 'rare', cost, allowed
    cover = []
    for t in allowed:
        if not any(q & t == q for q in cover):
            cover.append(t)
    full = sum(price(t, g+h) for t in cover)
    if full < 49-len(g):
        return 'all', full, cover
    short = [q for q in cover if q.bit_count() <= 3]
    cost = sum(price(t, g+h) for t in short)
    if cost < 22-len(g):
        return 'short', cost, short
    # In the seven-triple branch there must be a row whose root trace
    # is the complementary pair, leaving at most two exterior positions.
    assert len(g) == 7 and all(t.bit_count() >= 3 for t in allowed)
    return 'pair', 0, []


def paired():
    records = []
    stats = Counter()
    for i in range(59, 70):
        g = tuple(map(mask, catalogue[i]))
        n = len(set().union(*catalogue[i]))
        assert set().union(*catalogue[i]) == set(range(n))
        for k in range(7):
            right = set()
            for shared in combinations(range(n), k):
                for q in permutations(shared + tuple(range(n, n+6-k))):
                    right.add(tuple(sorted(mask(q[x] for x in t) for t in catalogue[71])))
            for h in sorted(right):
                kind, value, tickets = decide(g, h, n+6-k)
                stats[len(g), kind] += 1
                records.append([i, list(h), kind, value, tickets])
    print('Additional placements', len(records), sorted(stats.items()))
    return records


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true')
    args = parser.parse_args()
    data = dict(shapes=partition(), pairs=paired())
    if args.emit:
        OUT.write_bytes(gzip.compress(json.dumps(data, separators=(',', ':')).encode(), mtime=0))
    else:
        assert data == json.loads(gzip.decompress(OUT.read_bytes()))
