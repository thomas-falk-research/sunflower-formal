"""Set-based replay at order 72. Recompute pair capacities and all matching tests."""
import argparse
import gzip
import json
from pathlib import Path

from check_frontier73 import (DATA, PAIRS, check_exterior, check_pairs, consistent,
                              controls, feasible, profiles)

if not __debug__:
    raise RuntimeError('assertions required')


def joint(f, q, costs):
    m, s, p, _ = q
    assert m == 46 and s[3] in (9, 10)
    a, b = (2, 3) if s[3] == 10 else (0, 3)
    assert s[a] == 7
    c, d = sorted(set(range(4))-{a, b})
    t = p[PAIRS.index((c, d))]
    params = 72-m, t, t+s[c]+s[d], max(s[c], s[d])
    compatible = [(g, h) for cap, g, h in costs[s[a], s[b]] if feasible(cap, params)]
    assert compatible and not any(consistent(f, g, h, a, b) for g, h in compatible)
    print('Shared labels', s, p, 'positions', a, b, 'incompatible placements', len(compatible))
    return len(compatible)


def run(path):
    rows = json.loads(gzip.decompress(DATA.read_bytes()))['rows']
    costs = check_pairs(rows)
    pending = profiles(path, costs, order=72)
    assert len(pending) == 97 and sum(pending.values()) == 1220
    data = DATA.with_name('disjoint-frontier72.json.gz')
    shapes = json.loads(gzip.decompress(data.read_bytes()))
    saved = check_exterior(shapes, pending, costs, joint, (97, 16834, 5, 31))
    controls(rows, costs, saved)
    _, g, h = costs[7, 10][0]
    assert consistent([frozenset(range(4)), frozenset({2, 3, 4, 5})], g, h, 2, 3)
    print('Accepted a compatible 7+10 placement at positions 2 and 3')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coq', required=True, type=Path)
    run(parser.parse_args().coq)
