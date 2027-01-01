"""Independent checks of the nine-row contact, frame and five-group calculations."""
from collections import Counter
import csv
from itertools import combinations, product
from pathlib import Path

from g76 import largest
from g78 import orbit
from tickets import catalogue

if not __debug__:
    raise RuntimeError('assertions required')


def contact():
    small = Counter()
    for g in catalogue:
        if len(g) >= 8:
            pts = set().union(*g)
            pairs = [t for t in combinations(pts, 2) if all(set(t) & x for x in g)]
            small[len(g), bool(pairs)] += 1
            if len(g) >= 9:
                assert not pairs
    assert small[8, True] and small[9, False] and small[10, False]
    print('Triple systems by size and existence of a two-point transversal', sorted(small.items()))
    with (Path(__file__).resolve().parents[2]/'results/Family50.csv').open() as file:
        data = list(csv.DictReader(file))
    rows = [int(q['mask']) for q in data]
    assert len(set(rows)) == len(rows) == 50
    assert all(x.bit_count() == 4 for x in rows)
    assert all(not (x & y == x & z == y & z) for x, y, z in combinations(rows, 3))
    counts = [sum(bool(x & y) for y in rows) for x in rows]
    assert counts == [int(q['meeting_count']) for q in data] and counts[0] == 44
    print('Family50 positive control, triples checked', len(list(combinations(rows, 3))),
          'root score', counts[0])


def frame():
    positions = 'abcdxyzt'
    partial = 'ab cd ax ay bz bt cx cz dy dt xt'.split()
    for edges in (partial, partial+['yz']):
        masks = [set(t) for k in range(9) for t in combinations(positions, k)
                 if not any(set(e) <= set(t) for e in edges)]
        assert max(map(len, masks)) == 3
        print('Frame edges', len(edges), 'independent sets by size', sorted(Counter(map(len, masks)).items()))
    # In the full frame the triples are precisely its open neighborhoods.
    triples = [t for t in masks if len(t) == 3]
    nb = {v: set(''.join(e for e in edges if v in e))-{v} for v in positions}
    assert len(triples) == 8 and all(t in triples for t in nb.values())
    for v in positions:
        # Find the three degree terms recovering the size of each cell.
        formula = [s for s in combinations(positions, 3)
                   if all(len(set(s) & t) == 1+(t == nb[v]) for t in triples)]
        assert len(formula) == 1
    assert 3*72 == 8*27 and 3*27-72 == 9 and 8*9 == 72
    print('Full frame, 8 cell identities checked, forced sizes at 72', [9]*8)


def clean(p, k):
    for i in range(5):
        a, b, c, d, e = p[i:]+p[:i]
        if min(a, d) >= 9 and min(b, c) >= 12:
            if k in (c+d, e+a) and k in (a+b, d+e):
                return True
    return False


def paths():
    # Enumerate adjacent sums independently of any presumed dihedral symmetry.
    for n, k, total, classes, old in [(69, 26, 495, 57, 4), (69, 27, 35, 5, 0),
                                      (70, 27, 126, 16, 0), (71, 27, 330, 38, 1),
                                      (72, 27, 690, 76, 1), (73, 27, 1190, 128, 1)]:
        rows, before = set(), set()
        for s in product(range(k, 35), repeat=5):
            if sum(s) != 2*n:
                continue
            p = tuple(n-s[i-1]-s[(i+1) % 5] for i in range(5))
            assert min(p) > 0 and sum(p) == n
            assert tuple(p[(i+2) % 5]+p[i-2] for i in range(5)) == s
            rows.add(p)
            if largest(p, k) is not None:
                before.add(p)
                assert clean(p, k), p
        reps = {min(orbit(p)) for p in before}
        assert (len(rows), len({min(orbit(p)) for p in rows}), len(reps)) == (total, classes, old)
        assert before == set().union(*(orbit(p) for p in reps))
        print('Order', n, 'floor', k, 'ordered', total, 'classes', classes,
              'old survivors', sorted(reps), 'after clean paths 0')
    print('At 73 this checks only the five-group branch. Frame deficit', 3*73-8*27)


if __name__ == '__main__':
    contact()
    frame()
    paths()
