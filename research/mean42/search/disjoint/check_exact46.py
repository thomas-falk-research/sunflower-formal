"""Recompute the order-73 price changes and the two local exclusions."""
from collections import Counter
from pathlib import Path
import re

from check_frontier73 import exterior, symmetry
from check_frontier74 import grow
from check_g73 import check_plan, check_record, local_cover, patterns, plans, unroll
from check_pair49 import charge
from check_shapes47 import read_shapes
from tickets import catalogue

if not __debug__:
    raise RuntimeError('assertions required')


def price(i, j, t, masks):
    n = symmetry(i)[0]
    assert all(x < n or x == 7 for x in t)
    f = {k: x if x < n else k+7 for k, x in enumerate(t)}
    g = list(catalogue[i])+[frozenset(f[x] for x in a) for a in catalogue[j]]
    return charge([frozenset(k for k in range(13) if m >> k & 1) for m in masks], g)


def tighten():
    summary = Counter()
    for (i, j), group in plans().items():
        x, y = len(catalogue[i]), len(catalogue[j])
        load = {(7, 10): 16, (8, 9): 15, (8, 10): 14, (9, 9): 14}[x, y]
        for t, kind, masks in group:
            if kind == 'All73':
                amount = price(i, j, t, masks)
                if amount >= 26+(15 if x+y == 17 else 14):
                    short = tuple(m for m in masks if m.bit_count() <= 3)
                    tiny = tuple(m for m in short if m.bit_count() <= 2)
                    assert amount == 41
                    if amount < 26+load:
                        assert (x, y) == (7, 10)
                    elif price(i, j, t, short) < 15:
                        kind, masks = 'Short73', short
                    else:
                        kind, masks = 'Tiny73', tiny
                    print('Price 41', i, j, t, kind, price(i, j, t, masks))
            check_plan(i, j, t, kind, masks)
            if kind == 'All73':
                assert price(i, j, t, masks) < 26+load
            if kind == 'Rare73':
                assert 34+price(i, j, t, masks) < 26+load
            summary[kind] += 1
    assert summary == dict(All73=3862, Short73=34, Tiny73=10, Rare73=20)
    print('Retested', sum(summary.values()), sorted(summary.items()))


def residual():
    text = Path(__file__).with_name('LastTwo47.v').read_text()
    data = [(tuple(map(int, s.split(';'))), tuple(map(int, p.split())))
            for s, p in re.findall(r'\(\[([0-9;]+)\],cnt ([0-9 ]+)\)', text)]
    stats = Counter()
    for s, p in read_shapes():
        a, b, c, d = s
        if c < 7:
            stats['previous six'] += 1
        elif c == 7 and a+b+p[0] < 16:
            if b == 7 and d == 10 and a+c+p[1] >= 16 and p[1] > 0:
                stats['change pair'] += 1
                print('Change pair', s, p, 'new load', a+c+p[1])
            else:
                assert (s, p) in data
                stats['local'] += 1
        else:
            stats['direct'] += 1
    assert stats == {'previous six': 6, 'change pair': 1, 'local': 2, 'direct': 114}
    print('Shapes', sorted(stats.items()))
    assert len(data) == 2
    total = Counter()
    for s, p in data:
        h = 46-sum(s)-sum(p)
        actual, n = exterior([47, s, p, 0])
        assert grow(s, p, h, total) == set(actual)
        total.update(bundles=n, signatures=len(actual))
        for key in actual:
            f = unroll(key)
            pairs = local_cover(list(patterns(s, f, 0)), f, 4, s[0]-1)
            assert pairs is not None
            cost = sum(2-sum(t | {0} <= x for x in f) for t in pairs)
            cut = dict(point=0, kind='cover', cost=cost, pairs=[sorted(t) for t in pairs])
            assert key == check_record(s, p, h, dict(rows=[sorted(r) for r in f], cut=cut))
        print('Local', s, p, 'bundles', n, 'signatures', len(actual))
    assert total['bundles'] == 62 and total['signatures'] == 18
    print('Local totals', sorted(total.items()))


if __name__ == '__main__':
    tighten()
    residual()
