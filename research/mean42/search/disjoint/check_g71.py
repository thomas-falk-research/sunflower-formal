"""Independent reconstruction of the final seven shape searches."""
import csv
from collections import Counter
from itertools import permutations
from pathlib import Path

from check_frontier73 import PAIRS, exterior
from check_g73 import local_cover, patterns, unroll
from check_shapes46 import read_shapes

if not __debug__:
    raise RuntimeError('assertions required')


def rename(s, p, order):
    q = tuple(p[PAIRS.index(tuple(sorted((order[i], order[j]))))] for i, j in PAIRS)
    return tuple(s[i] for i in order), q


def finish():
    path = Path(__file__).resolve().parents[2]/'results/disjoint-shapes46-remaining.txt'
    records = [tuple(map(int, line)) for line in csv.reader(path.read_text().splitlines()[6:])]
    assert len(records) == 16 and sum(r[-2] for r in records) == 270
    remaining = set()
    totals = Counter()
    for r in records:
        a, b, c, d, i, j, k, l, u, v, h, weight, signatures = r
        if d == 9 and ((c == 7 and a+b+i >= 15 and i > 0) or (a == 7 and b+c+l >= 15 and l > 0)):
            continue
        remaining.add((r[:4], r[4:10]))
        totals.update(labelled=weight, earlier_signatures=signatures)
    assert len(remaining) == 7
    print('After the 7+9 cut', len(remaining), 'shapes', sorted(totals.items()))
    ends = read_shapes('FinalSearch46')
    assert len(ends) == 7
    checked = Counter()
    for s, p in sorted(remaining):
        order, (t, q) = next((order, rename(s, p, order)) for order in permutations(range(4))
                             if rename(s, p, order) in ends)
        ends.remove((t, q))
        h = 45-sum(t)-sum(q)
        assert 0 <= h <= 4 and t[0] == 6
        if q[:3] == (3, 3, 3):
            tasks, h = q[:3]+(0, 0, 0), 0
            mode = 'three cells'
        else:
            tasks = q
            mode = 'all cells'
        # The thinned plan has no triple tasks and asks for fewer rows.
        actual, n = exterior([1+sum(t)+sum(tasks)+h, t, tasks, 0])
        for key in actual:
            f = unroll(key)
            valid = list(patterns(t, f, 0))
            cover = local_cover(valid, f, 4, 5)
            assert cover is not None and all(len(e) == 2 for e in cover)
            assert all(any(e <= w for e in cover) for w in valid)
            assert sum(2-sum(e | {0} <= w for w in f) for e in cover) <= 5
        checked.update(bundles=n, signatures=len(actual))
        print(s, p, 'order', order, mode, 'bundles', n, 'signatures', len(actual))
    assert not ends
    print('Totals over the seven tests', sorted(checked.items()))


if __name__ == '__main__':
    finish()
