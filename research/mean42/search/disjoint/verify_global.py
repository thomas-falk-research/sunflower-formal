"""Mask-based cross-check of the global obstruction census and run metadata."""
from collections import Counter
import csv
from itertools import combinations
from audit import BASE, records
from triads import NAMES
from verify_prices import original

if not __debug__:
    raise RuntimeError('assertions required')

# Avoid importing the constraint solver for standard-library replay.

def verify():
    tables = list(csv.DictReader((BASE / 'disjoint-triads.csv').read_text().splitlines()))
    reports = records('global')
    strengthened = records('global-triads')
    assert [r['name'] for r in strengthened] == list(NAMES)
    assert len(reports) == len(NAMES) and set(r['name'] for r in reports) == set(NAMES)
    assert [item['type'] for item in tables] == list(NAMES)
    from mincheck import generate
    from joint_counts import tally
    from joint_check import possible
    from audit import points
    for row in tables:
        name = row['type']
        rec = next(r for r in reports if r['name'] == name)
        f0, raw = generate(name)
        to_mask = lambda a: sum(1 << x for x in a)
        f = [to_mask(a) for a in f0]
        T = sorted(set(raw)-set(original(name)), key=to_mask)
        masks = list(map(to_mask, T))
        widths = Counter(map(int.bit_count, masks))
        assert rec['pool'] == int(row['pool']) == len(T)
        assert rec['slots'] == widths[2]*12 + widths[3]*2
        assert rec['conflicts'] == tally(name, f0, T)[1]
        assert not rec['restricted'] and rec['limit'] == 5
        assert rec['rounds'][0]['status'] == 'UNKNOWN' and len(rec['rounds']) == 1
        assert rec['seconds'] > 0 and rec['used'] >= rec['limit']
        tr = [t for t in masks if t.bit_count() == 3]
        assert len(tr) == int(row['width3'])
        # Walk every length-two path of contacts. Compare to the independent
        # scan of all unordered triples with equal visible intersections.
        adj = {a: [] for a in tr}
        for a, b in combinations(tr, 2):
            if any(a & r == b & r == a & b for r in f):
                adj[a].append(b)
                adj[b].append(a)
        visited = set()
        counts = Counter()
        for b in tr:
            for a, c in combinations(adj[b], 2):
                if a & b != a & c or a & b != b & c:
                    continue
                key = tuple(sorted((a, b, c)))
                if key in visited:
                    continue
                if any(possible(name, points(i), points(j)) is None for i, j in combinations(key, 2)):
                    continue
                visited.add(key)
                counts[any(a & s == b & s == c & s == a & b for s in f)] += 1
        assert counts[True] == int(row['forced_by_one_seed'])
        assert counts[False] == int(row['need_multiple_seeds'])
        assert len(visited) == int(row['total'])
        run = next(r for r in strengthened if r['name'] == name)
        assert run['triads'] == len(visited) and run['four_extras'] == 5
        for field in ('version', 'pool', 'conflicts', 'slots', 'equalities', 'restricted'):
            assert run[field] == rec[field]
        assert len(run['rounds']) == 1 and run['rounds'][0]['status'] == 'UNKNOWN'
        assert run['seconds'] > 0 and run['used'] >= run['limit'] == 1
        assert tuple(sorted(map(int, row['example_masks'].split()))) in visited
        print(name, widths, 'pair conflicts', rec['conflicts'], 'forbidden triples', len(visited))


if __name__ == '__main__':
    verify()
