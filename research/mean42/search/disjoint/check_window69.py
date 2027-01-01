"""Read all 488 placements from OrbitData49 and verify the cheaper covers as sets."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

from check_frontier73 import legal
from check_pair49 import catalogue, charge, decode

if not __debug__:
    raise RuntimeError('assertions required')


def replay():
    source = Path(__file__).with_name('OrbitData49.v').read_text()
    changed = []
    for i, j, count in [(9, 9, 411), (9, 10, 59), (10, 10, 18)]:
        section = source.split(f'Definition plans{i}_{j} ')[1].split('].')[0]
        plans = re.findall(r'\(\[([0-6;]+)\],(\w+),\[([0-9N%;]*)\]\)', section)
        assert len(plans) == count
        tally, maxima = Counter(), Counter()
        for assignment, kind, raw in plans:
            t = [int(x) if x != '6' else 6+k for k, x in enumerate(assignment.split(';'))]
            assert len(t) == len(set(t)) == 6
            g = list(catalogue[i+61])
            h = [frozenset(t[x] for x in v) for v in catalogue[j+61]]
            assert (len(g), len(h)) == (i, j)
            points = set().union(*g, *h)
            cover = [decode(int(x[:-2])) for x in raw.split(';') if x]
            assert all(c <= points for c in cover)
            old = charge(cover, g+h)
            if kind == 'All49' and old >= 34:
                kind = 'Short49'
                cover = [c for c in cover if len(c) <= 3]
                changed.append((i, j, old, charge(cover, g+h)))
            n = charge(cover, g+h)
            if kind == 'All49':
                assert n < 34
            elif kind == 'Short49':
                assert n < 15-(i+j-18)
            else:
                assert kind == 'Rare49' and n <= 20-i-j
            tally[kind] += 1
            maxima[kind] = max(maxima[kind], n)
            for size in range(5):
                if (size == 4 and kind == 'Short49') or (not size and kind == 'Rare49'):
                    continue
                for v in combinations(points, size):
                    w = frozenset(v)
                    assert any(c <= w for c in cover) or not legal(g, h, w)
        print((i, j), 'plans', count, 'counts', sorted(tally.items()), 'maxima', sorted(maxima.items()))
    assert changed == [(9, 9, 39, 14), (9, 10, 37, 12), (10, 10, 35, 10)]
    print('Full to short', changed)


if __name__ == '__main__':
    replay()
