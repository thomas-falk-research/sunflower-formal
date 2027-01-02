"""Check the exterior reductions and list the remaining score-46 obligations."""
from collections import Counter
import csv
import sys

from check_frontier73 import exterior
from check_g73 import local_cover, patterns, unroll
from check_shapes46 import read_shapes, test_counts

if not __debug__:
    raise RuntimeError('assertions required')


def check():
    left, ext = test_counts()
    empty, covered = read_shapes('Bare46'), read_shapes('Covered46')
    assert len(empty) == 20 and len(covered) == 10 and not empty & covered
    assert empty | covered <= set(left)
    totals = Counter()
    for s, p in sorted(empty | covered):
        actual, n = exterior([46, s, p, 0])
        assert len(actual) == ext[s, p]
        if (s, p) in empty:
            assert not n and not actual
        else:
            assert n and actual
            totals.update(bundles=n, signatures=len(actual))
            for key in actual:
                f = unroll(key)
                allowed = list(patterns(s, f, 0))
                tickets = local_cover(allowed, f, 4, s[0]-1)
                assert tickets is not None
                assert all(len(t) == 2 for t in tickets)
                assert all(any(t <= r for t in tickets) for r in allowed)
                assert sum(2-sum(t | {0} <= r for r in f) for t in tickets) < s[0]
    print('Empty exterior searches', len(empty), 'direct covers', len(covered), sorted(totals.items()))
    remain = set(left)-empty-covered
    assert len(remain) == 16
    print('Remaining shapes', len(remain), 'labelled records', sum(left[q] for q in remain),
          'earlier exterior signatures', sum(ext[q] for q in remain))
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['s0','s1','s2','s3','p01','p02','p03','p12','p13','p23',
                     'triples','labelled_records','exterior_signatures'])
    for s, p in sorted(remain):
        writer.writerow([*s, *p, 45-sum(s)-sum(p), left[s, p], ext[s, p]])


if __name__ == '__main__':
    check()
