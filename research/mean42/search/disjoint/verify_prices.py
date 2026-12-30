"""Independent checks of the integer trace cuts on ordinary sets."""
from collections import Counter
from itertools import combinations
from audit import BASE, good, records, rejects, points
from mincheck import generate, score, shape
import json

if not __debug__:
    raise RuntimeError('assertions required')

DATA = json.loads((BASE / 'disjoint-trace-prices.json').read_text())


def row(xs):
    assert all(type(x) is int and x >= 0 for x in xs) and len(xs) == len(set(xs))
    return frozenset(xs)


def add_pivot(planted, q):
    n = len(set().union(*planted))
    assert q <= set(range(n)) and 2 <= len(q) <= 4
    return planted + (q | frozenset(range(n, n + 4 - len(q))),)


def table(name, planted, step, skip):
    V = set().union(*planted)
    assert V == set(range(len(V)))
    assert len(set(planted)) == len(planted) and all(len(s) == 4 for s in planted)
    costs = Counter()
    charge = 0
    for k, *data in step['fees']:
        p, *other = map(row, data)
        assert p <= V
        if k == 'T':
            assert not other
            charge += {1: 20, 3: 2, 4: 1}[len(p)]
        elif k == 'M':
            assert p in planted and not other
            charge += 50
        else:
            assert k == 'X' and len(other) == 1 and other[0] <= p and p in planted
            charge += {1: 10, 2: 3}[len(other[0])]
        costs[k, p, *other] += 1
    bonus = Counter(map(row, step['bonus']))
    assert set(bonus) <= set(planted)
    scale = step['scale']
    assert type(scale) is int and 0 < scale and charge < 69 * scale + bonus.total()
    paths = [tuple(planted[i] for i in path) for path in step['paths']]
    assert all(len(set(p)) == len(p) == 4 for p in paths)
    counts = Counter()
    for k in range(5):
        for subset in combinations(sorted(V), k):
            q = frozenset(subset)
            paid = sum(v for (tag, p, *other), v in costs.items()
                       if (p <= q if tag == 'T' else bool(p & q) if tag == 'M' else p & q == other[0]))
            if paid >= scale + bonus[q]:
                counts['paid'] += 1
            elif skip(q):
                counts['prior'] += 1
            elif any(not good(a, b, q) for a, b in combinations(planted, 2)):
                counts['sunflower'] += 1
            else:
                # Complete with fresh points before testing every cyclic order.
                full = q | frozenset(range(len(V), len(V) + 4 - k))
                assert any((w := shape(path + (full,))) and score(w) < score(name)
                           for path in paths), (name, planted, q, paid)
                counts['cycle'] += 1
    return counts


def original(name):
    cuts = [points(r['pivot']) for case in records('cascade7') if case['name'] == name
            for r in case['steps']]
    if name == '11113':
        lifted = json.loads((BASE / 'disjoint-lift13.json').read_text())
        cuts += [points(r['pivot']) for r in lifted['tests'] if r['total'] < 63 * lifted['scale']]
    return cuts


def check(name):
    item = DATA[name]
    planted, initial = generate(name)
    assert tuple(map(row, item['seeds'])) == planted
    earlier = ['11111', '11112', '11113', '11122', '11212']
    assert sorted(''.join(map(str, w)) for w in item['avoid']) == [
        w for w in earlier if score(w) < score(name)]
    trace_list = [row(s['pivot']) for s in item['tests']]
    assert trace_list == original(name)
    prior = set()
    n = len(set().union(*planted))
    totals = Counter()
    for t, step in zip(trace_list, item['tests']):
        required = set(map(row, step['prior']))
        assert required <= prior and t not in prior and t in initial
        lifted = add_pivot(planted, t)
        totals += table(name, lifted, step, lambda q: (q & set(range(n))) in required)
        prior.add(t)
    first = item['tests'][0]
    rejects(lambda: table(name, add_pivot(planted, trace_list[0]),
                          dict(first, fees=[]), lambda q: False))
    assert (len(initial), len(prior)) == {'11113': (736, 53), '12122': (562, 3)}[name]
    print(name, len(initial), 'minus', len(prior), 'leaves', len(initial) - len(prior),
          'projections', totals.total(), sorted(totals.items()))
    return set(initial) - prior


if __name__ == '__main__':
    for name in DATA:
        check(name)
    print('PASS cut identities, dependence order, integer charges and empty-price controls')
