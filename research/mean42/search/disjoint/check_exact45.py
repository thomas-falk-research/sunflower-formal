"""Verify the order-71 plans on every orbit, with explicit sets for traces."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

from check_cap46 import discount
from check_exact46 import price
from check_frontier73 import legal
from check_pair46 import catalogue, plans, rows

if not __debug__:
    raise RuntimeError('assertions required')

HERE = Path(__file__).resolve().parent


def parse(code):
    return [(tuple(map(int, assignment.split(';'))), kind,
             tuple(int(w.removesuffix('%N')) for w in data.split(';') if w))
            for assignment, kind, data in re.findall(r'\(\[([0-7;]+)\],(\w+),\[([0-9%N;]*)\]\)', code)]


def verify():
    tables = plans()
    tables[70, 71], _ = rows()
    code = (HERE/'ClashData.v').read_text()
    for i in range(59, 67):
        group = code.split(f'Definition seven_nine_{i} : list plan73_type := [')[1].split('].')[0]
        tables[i, 70] = parse(group)
    source = (HERE/'Reprice71.v').read_text().split('Definition fits71')[0]
    changes = {}
    for a, b, line in re.findall(r'^ \(\((\d+),(\d+)\),(\(.*\))\)', source, re.M):
        [(t, k, data)] = parse(line)
        changes[int(a), int(b), t] = k, data
    assert len(changes) == 20
    trials = 0
    tally = Counter()
    replaced = Counter()
    for (i, j), group in tables.items():
        x, y = len(catalogue[i]), len(catalogue[j])
        demand = 31-x-y
        assert 12 <= demand <= 15

        def fits(t, k, c):
            n = price(i, j, t, c)
            if k == 'All73':
                return n-discount(i, j, t, c, True) < 25+demand
            if k == 'Short73':
                return n < demand
            if k == 'Rare73':
                return 34+n < 25+demand
            assert k == 'Tiny73'
            return demand >= 14 and n == 0

        for t, k, c in group:
            if not fits(t, k, c):
                k, c = changes.pop((i, j, t))
                assert fits(t, k, c)
                replaced[x, y, k] += 1
            names = [v if v != 7 else q+7 for q, v in enumerate(t)]
            assert len(set(names)) == len(names) == 6
            a = tuple(catalogue[i])
            b = tuple(frozenset(names[u] for u in r) for r in catalogue[j])
            points = set().union(*a, *b)
            tickets = [frozenset(s for s in range(13) if m >> s & 1) for m in c]
            assert len(set(c)) == len(c) and all(0 < m < 8192 for m in c)
            assert all(q <= points for q in tickets)
            lo, hi = {'All73': (0, 4), 'Short73': (0, 3), 'Tiny73': (0, 2), 'Rare73': (1, 4)}[k]
            for size in range(lo, hi+1):
                for r in combinations(points, size):
                    trials += 1
                    w = frozenset(r)
                    assert any(q <= w for q in tickets) or not legal(a, b, w)
            tally[k] += 1
    assert not changes and sum(tally.values()) == 3985+8144
    print('Score 46 at order 71, 25 disjoint rows, plans', sum(tally.values()), 'traces', trials)
    print('Final covers', sorted(tally.items()))
    print('Changed plans', sum(replaced.values()), sorted(replaced.items()))


if __name__ == '__main__':
    verify()
