"""Replay both branches on sets. Read the proposed plans directly from Coq."""
import ast
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import re

from check_frontier73 import exterior, legal, orbit, symmetry
from check_pair49 import charge
from check_root49 import check_record
from check_frontier74 import grow
from check_shapes47 import read_shapes
from frontier73 import unroll
from root49 import patterns
from tickets import catalogue

if not __debug__:
    raise RuntimeError('assertions required')


def local_cover(allowed, f, depth, budget):
    if budget < 0:
        return None
    if not allowed:
        return []
    if not depth:
        return None
    for pair in combinations(min(allowed, key=len), 2):
        t = frozenset(pair)
        price = 2-sum(t | {0} <= x for x in f)
        assert 0 <= price <= 2
        tail = local_cover([u for u in allowed if not t <= u], f, depth-1, budget-price)
        if tail is not None:
            return [t]+tail
    return None


def six():
    text = Path(__file__).with_name('Six47.v').read_text()
    data = [(tuple(map(int, s.split(';'))), tuple(map(int, p.split())))
            for s, p in re.findall(r'\(\[([0-9;]+)\],cnt ([0-9 ]+)\)', text)]
    assert data == [q for q in read_shapes() if q[0][-2] == 6] and len(data) == 6
    total = Counter()
    for s, p in data:
        h = 46-sum(s)-sum(p)
        actual, n = exterior([47, s, p, 0])
        # Independent one-row traversal. No assumption on how a two-
        # or three-row cell is bundled, or on the order of its rows.
        counted = Counter()
        assert grow(s, p, h, counted) == set(actual)
        total.update(counted)
        total.update(bundles=n, signatures=len(actual))
        for key in actual:
            f = unroll(key)
            pairs = local_cover(list(patterns(s, f, 0)), f, 4, s[0]-1)
            assert pairs is not None
            cost = sum(2-sum(t | {0} <= x for x in f) for t in pairs)
            cut = dict(point=0, kind='cover', cost=cost, pairs=[sorted(t) for t in pairs])
            assert key == check_record(s, p, h, dict(rows=[sorted(r) for r in f], cut=cut))
        print('Six', s, p, 'bundles', n, 'signatures', len(actual))
    assert total['bundles'] == 1454 and total['signatures'] == 198
    print('Six totals', sorted(total.items()))


def plans():
    text = Path(__file__).with_name('OrbitData73.v').read_text()
    for i in range(59, 72):
        autos, = re.findall(rf'autos73_{i} : list line73 := (.*)\.', text)
        observed = ast.literal_eval(autos.replace(';', ','))
        assert sorted(map(tuple, observed)) == sorted(symmetry(i)[1])
    sections = re.findall(r'plans73_(\d+)_(\d+) : list plan73_type := \[\n (.*?)\]\.', text, re.S)
    out = {}
    for a, b, rows in sections:
        i, j = int(a), int(b)
        assert (i, j) not in out
        out[i, j] = group = []
        for row in rows.split(';\n '):
            m = re.fullmatch(r'\(\[([0-7](?:;[0-7]){5})\],(All73|Short73|Rare73|Tiny73),\[([0-9%N;]*)\]\)', row)
            assert m, row
            t, kind, masks = m.groups()
            group.append((tuple(map(int, t.split(';'))), kind,
                          tuple(int(x.removesuffix('%N')) for x in masks.split(';') if x)))
    return out


def check_plan(i, j, t, kind, masks):
    n = symmetry(i)[0]
    assert all(0 <= x < n or x == 7 for x in t)
    # Retain the gaps in the Coq numbering, including position 6
    # when the first system has only six vertices.
    names = [x if x != 7 else 7+k for k, x in enumerate(t)]
    assert len(set(names)) == 6
    g = tuple(catalogue[i])
    h = tuple(frozenset(names[k] for k in a) for a in catalogue[j])
    support = set().union(*g, *h)
    assert support == set(range(n)) | set(names)
    assert all(0 < m < 8192 for m in masks)
    cover = [frozenset(k for k in range(13) if m >> k & 1) for m in masks]
    assert all(x <= support for x in cover) and len(cover) == len(set(cover))
    cost = charge(cover, g+h)
    load, count = (15, 1) if len(g)+len(h) == 17 else (14, 0)
    low, high, bound = {'All73': (0, 4, 27+load), 'Short73': (0, 3, load),
                        'Rare73': (1, 4, 4), 'Tiny73': (0, 2, count)}[kind]
    assert cost < bound and (kind != 'Rare73' or 34+cost < 27+load)
    tested = 0
    for size in range(low, high+1):
        for q in combinations(support, size):
            tested += 1
            w = frozenset(q)
            if not any(y <= w for y in cover):
                assert not legal(g, h, w)
    return tested


def replay(groups):
    sizes = {(7, 10), (8, 9), (8, 10), (9, 9)}
    assert set(groups) == {(i, j) for i, g in enumerate(catalogue) for j, h in enumerate(catalogue)
                           if i <= j and (len(g), len(h)) in sizes}
    tally = Counter()
    raw = checked = 0
    for (i, j), rows in groups.items():
        n, m = symmetry(i)[0], symmetry(j)[0]
        assert m == 6
        remaining = {tuple(zip(xs, ys)) for k in range(m+1)
                     for xs in combinations(range(m), k) for ys in permutations(range(n), k)}
        raw += len(remaining)
        for t, kind, masks in rows:
            current = orbit(i, j, [n if x == 7 else x for x in t])
            assert current <= remaining
            remaining -= current
            checked += check_plan(i, j, t, kind, masks)
            tally[kind] += 1
        assert not remaining
    assert raw == 272823 and len(groups) == 15
    assert tally == dict(All73=3866, Rare73=20, Short73=31, Tiny73=9)
    print('Coq data', len(groups), 'pairs', raw, 'overlaps', sum(tally.values()), 'plans', checked, 'traces')
    print('Covers', sorted(tally.items()))


def control(group):
    i, j = 59, 71
    t, k, masks = group[i, j][0]
    assert t == (7,)*6 and k == 'All73' and masks
    for args in [((0, 0)+t[2:], k, masks), (t, k, (8192,)), (t, k, ()),
                 (t, k, masks*2), (t, 'Tiny73', masks)]:
        try:
            check_plan(i, j, *args)
        except AssertionError:
            continue
        raise AssertionError('corrupted plan passed')
    try:
        replay({**group, (i, j): group[i, j][1:]})
    except AssertionError:
        print('Rejected five corrupted plans and one omitted orbit')
        return
    raise AssertionError('missing orbit passed')


if __name__ == '__main__':
    tables = plans()
    replay(tables)
    control(tables)
    six()
