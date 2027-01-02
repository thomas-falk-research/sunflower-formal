"""Independently test the order-69 demands against profiles and finite sets."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

from check_exact46 import price
from check_g73 import catalogue, check_plan, plans, replay
from check_shapes46 import read_shapes
from check_shapes47 import canon, PAIRS, counts_at, input_rows

if not __debug__:
    raise RuntimeError('assertions required')


def classify():
    groups = Counter()
    cases = Counter()
    for *_, s, p, z in counts_at(47, input_rows(47)):
        options = []
        for a, b in combinations(range(4), 2):
            x, y = sorted((s[a], s[b]))
            c, d = sorted(set(range(4))-{a, b})
            v = p[PAIRS.index((c, d))]
            load = s[c]+s[d]+v
            if x == y == 10:
                assert load >= 12
            if x >= 9 and load >= 51-2*(x+y) and x+y+load >= 32:
                assert 22+load >= 34+20-x-y
                options.append(('large', x, y))
            if x >= 7 and ((x+y == 17 and load >= 15 and v) or (x+y == 18 and load >= 14)):
                assert y >= 9 and 22+load >= 54-x-y
                options.append(('ordinary', x, y))
        if options:
            groups[min(options)] += 1
        else:
            cases[canon(s, p, z)[:2]] += 1
    assert sum(groups.values())+sum(cases.values()) == 176100
    assert set(cases) == read_shapes('Six47') and len(cases) == 6
    print('Score 47 records 176100 by first sufficient demand', sorted(groups.items()))
    print('Residual records', sum(cases.values()), 'shapes', len(cases))


def changed():
    path = Path(__file__).with_name('PriceAt69.v')
    rows = re.findall(r'^ \(\((\d+),(\d+)\),\(\[([0-7;]+)\],(\w+),\[([0-9%N;]*)\]\)\)', path.read_text(), re.M)
    data = {}
    for a, b, assignment, kind, masks in rows:
        key = int(a), int(b), tuple(map(int, assignment.split(';')))
        assert key not in data
        data[key] = kind, tuple(int(m.removesuffix('%N')) for m in masks.split(';') if m)
    assert len(data) == 42
    return data


def discount(i, j, t, masks, third):
    names = [x if x != 7 else k+7 for k, x in enumerate(t)]
    rows = tuple(catalogue[i])+tuple(frozenset(names[k] for k in a) for a in catalogue[j])
    tickets = [frozenset(k for k in range(13) if m >> k & 1) for m in masks]
    total = 0
    for u, v in zip(tickets[::2], tickets[1::2]):
        if len(u) == len(v) == 4 and u != v:
            if not u & v or (third and any(u & v == u & w == v & w for w in rows)):
                total += 1
    return total


def covers():
    tables = plans()
    replay(tables)
    patch = changed()
    need_third = rare = trials = 0
    tally = Counter()
    for (i, j), group in tables.items():
        x, y = len(catalogue[i]), len(catalogue[j])
        load = 32-x-y
        assert 14 <= load <= 15 and y >= 9
        for t, k, masks in group:
            cost = price(i, j, t, masks)
            if k == 'Rare73':
                assert 34+cost <= 37 and 33+cost < load+22
                rare += 1
            if k != 'All73' or cost < load+22:
                continue
            kind, replacements = patch.pop((i, j, t))
            trials += check_plan(i, j, t, kind, replacements)
            assert set(replacements) <= set(masks)
            tally[kind] += 1
            if kind == 'All73':
                assert set(masks) == set(replacements)
                need_third += cost-discount(i, j, t, replacements, False) >= 22+load
                assert cost-discount(i, j, t, replacements, True) < 22+load
            else:
                assert kind in ('Short73', 'Tiny73')
    assert not patch and rare == 20
    print('Rechecked', sum(tally.values()), 'alternative plans', trials, 'traces', sorted(tally.items()))
    print('Use third witness in this ordering', need_third, 'rare cases needing one extra miss', rare)


if __name__ == '__main__':
    classify()
    covers()
