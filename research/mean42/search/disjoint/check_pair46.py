"""Replay the matched ticket covers as finite sets."""
import re
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

from check_frontier73 import catalogue, legal, orbit, symmetry
from check_g73 import plans
from check_pair49 import charge

if not __debug__:
    raise RuntimeError('assertions required')

HERE = Path(__file__).resolve().parent


def rows():
    source = (HERE/'TicketData46.v').read_text()
    lines = re.findall(r'^(?: \(\((\d+),(\d+)\),| )\(\[([0-7;]+)\],(\w+),\[([0-9%N;]*)\]\)', source, re.M)
    assert len(lines) == 59+24
    new, changes = [], {}
    for a, b, assignment, kind, data in lines:
        t = tuple(map(int, assignment.split(';')))
        record = (t, kind, tuple(int(x.removesuffix('%N')) for x in data.split(';') if x))
        if a:
            changes[int(a), int(b), t] = record
        else:
            new.append(record)
    assert (len(new), len(changes)) == (59, 24)
    return new, changes


def review(i, j, plan, test):
    t, kind, masks = plan
    a = tuple(catalogue[i])
    names = [v if v != 7 else pos+7 for pos, v in enumerate(t)]
    assert len(set(names)) == len(names) == 6
    b = tuple(frozenset(names[x] for x in r) for r in catalogue[j])
    z = 31-len(a)-len(b)
    points = set().union(*a, *b)
    assert all(0 < u < 8192 for u in masks)
    tickets = [frozenset(k for k in range(13) if m >> k & 1) for m in masks]
    assert all(r <= points for r in tickets)
    paid = charge(tickets, a+b)
    discount = 0
    if kind == 'All73':
        for r, s in zip(tickets[::2], tickets[1::2]):
            if len(r) == len(s) == 4 and r.isdisjoint(s):
                assert charge([r, s], a+b) == 2
                discount += 1
    limit = {'All73': 26+z, 'Tiny73': int(z == 14), 'Short73': z, 'Rare73': 26+z-34}[kind]
    if not test:
        return paid-discount < limit
    assert paid-discount < limit
    lo, hi = {'All73': (0, 4), 'Short73': (0, 3), 'Tiny73': (0, 2), 'Rare73': (1, 4)}[kind]
    trials = 0
    for size in range(lo, hi+1):
        for xs in combinations(points, size):
            trials += 1
            w = frozenset(xs)
            if not any(q <= w for q in tickets):
                assert not legal(a, b, w)
    return trials, discount, paid >= limit


def ticket_check():
    tables = plans()
    tables[70, 71], changes = rows()
    raw = trials = matched = needed = 0
    tally = Counter()
    for (i, j), group in tables.items():
        n, m = symmetry(i)[0], symmetry(j)[0]
        assert m == 6
        unseen = {tuple(zip(xs, ys)) for k in range(m+1)
                  for xs in combinations(range(m), k) for ys in permutations(range(n), k)}
        raw += len(unseen)
        for plan in group:
            t, kind, masks = plan
            images = orbit(i, j, [n if x == 7 else x for x in t])
            assert images <= unseen
            unseen -= images
            if not review(i, j, plan, False):
                plan = changes.pop((i, j, t))
            count, discount, necessary = review(i, j, plan, True)
            tally[plan[1]] += 1
            trials += count
            matched += int(discount > 0)
            needed += int(necessary)
        assert not unseen
    assert not changes and raw == 286150 and sum(tally.values()) == 3985
    print('Overlaps', raw, 'plans', sum(tally.values()), 'traces', trials, sorted(tally.items()))
    print('Plans with discounts', matched, 'that need the discount', needed, 'replacements', 24)


def clashes():
    code = (HERE/'ClashData.v').read_text()
    raw = trials = discounted = only_with_third = 0
    kinds = Counter()
    for i in range(59, 67):
        lines = code.split(f'Definition seven_nine_{i} : list plan73_type := [')[1].split('].')[0]
        n = symmetry(i)[0]
        unseen = {tuple(zip(xs, ys)) for k in range(7)
                  for xs in combinations(range(6), k) for ys in permutations(range(n), k)}
        raw += len(unseen)
        a = tuple(catalogue[i])
        for row in lines.strip().split(';\n '):
            match = re.fullmatch(r'\(\[([0-7;]+)\],(\w+),\[([0-9%N;]*)\]\)', row)
            assert match, row
            assignment, k, data = match.groups()
            t = [int(x) for x in assignment.split(';')]
            images = orbit(i, 70, [n if x == 7 else x for x in t])
            assert images <= unseen
            unseen -= images
            names = [x if x != 7 else pos+7 for pos, x in enumerate(t)]
            b = tuple(frozenset(names[y] for y in u) for u in catalogue[70])
            points = set().union(*a, *b)
            values = [int(x.removesuffix('%N')) for x in data.split(';') if x]
            assert all(0 < v < 8192 for v in values)
            cover = [frozenset(j for j in range(13) if v >> j & 1) for v in values]
            assert len(cover) == len(set(cover)) and all(t <= points for t in cover)
            cost = charge(cover, a+b)
            lo, hi, bound = {'All73': (0, 4, 41), 'Short73': (0, 3, 15),
                             'Tiny73': (0, 2, 1), 'Rare73': (1, 4, 7)}[k]
            if k == 'All73' and cost >= bound:
                discounted += 1
                third = 0
                for x, y in zip(cover[::2], cover[1::2]):
                    if len(x) != 4 or len(y) != 4:
                        continue
                    if not x & y:
                        cost -= 1
                    elif any(x & y == x & z == y & z for z in a+b):
                        third += 1
                if cost >= bound:
                    only_with_third += 1
                cost -= third
            assert cost < bound
            for size in range(lo, hi+1):
                for q in combinations(points, size):
                    trials += 1
                    w = frozenset(q)
                    if not any(t <= w for t in cover):
                        assert not legal(a, b, w)
            kinds[k] += 1
        assert not unseen
    assert sum(kinds.values()) == 8144
    print('Seven plus nine overlaps', raw, 'plans', sum(kinds.values()), 'traces', trials, sorted(kinds.items()))
    print('Need discounts', discounted, 'using a singleton row as third witness', only_with_third)


if __name__ == '__main__':
    ticket_check()
    clashes()
