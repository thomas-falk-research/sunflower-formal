"""Exterior-first cross-check of the residual score-47 shapes at order 72."""
from collections import Counter
import gzip
import json

from check_frontier73 import DATA, PAIRS, check_pairs, check_record, exterior, feasible
from check_shapes47 import read_shapes
from frontier73 import unroll
from root49 import cover, patterns

if not __debug__:
    raise RuntimeError('assertions required')


def covered(s, p, h, sig):
    f = unroll(sig)
    for i in range(4):
        allowed = tuple(patterns([0]*4, f, i))
        if any(len(x) < 2 for x in allowed):
            continue
        price, tickets = cover(allowed, f, i)
        if price < s[i]:
            record = dict(rows=[sorted(r) for r in f], cut=dict(
                kind='cover', point=i, cost=price, pairs=[sorted(t) for t in tickets]))
            assert check_record(s, p, h, record) == sig
            return i
    return None


def pair_cut(costs, s, p):
    for a, b in PAIRS:
        key = s[a], s[b]
        if key not in costs:
            continue
        c, d = sorted(set(range(4))-{a, b})
        count = p[PAIRS.index((c, d))]
        params = 72-47, count, count+s[c]+s[d], max(s[c], s[d])
        if not any(feasible(cap, params) for cap, _, _ in costs[key]):
            return key
    raise AssertionError((s, p))


def replay():
    costs = check_pairs(json.loads(gzip.decompress(DATA.read_bytes()))['rows'])
    single, joint, shapes = Counter(), Counter(), set()
    bases = 0
    for s, p in read_shapes():
        h = 46-sum(s)-sum(p)
        actual, n = exterior([47, s, p, 0])
        bases += n
        for sig in actual:
            i = covered(s, p, h, sig)
            if i is None:
                joint[pair_cut(costs, s, p)] += 1
                shapes.add((s, p))
            else:
                single[i] += 1
    print('Bundled bases', bases, 'signatures', sum(single.values())+sum(joint.values()))
    print('Covers by root index', sorted(single.items()))
    print('Remaining shapes', len(shapes), 'pair exclusions', sorted(joint.items()))
    assert single == {0: 5625, 1: 218, 2: 8}
    assert len(shapes) == 18 and sum(joint.values()) == 24


if __name__ == '__main__':
    replay()
