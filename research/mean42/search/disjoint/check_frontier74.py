"""Independent reconstruction of the external order-74 experiment."""
import argparse
import ast
from collections import Counter, defaultdict
from functools import cache
import gzip
from itertools import combinations, product
import json
from pathlib import Path

from check_pair49 import orbit, sets, charge
from check_root49 import bits, canon, check_record, sig, PAIRS
from tickets import catalogue
from g76 import largest, ordered, orbit as cycle

if not __debug__:
    raise RuntimeError('assertions required')

RESULTS = Path(__file__).resolve().parents[2]/'results'
DATA = RESULTS/'disjoint-frontier74.json.gz'


def scores(file):
    decoded, inputs = (ast.literal_eval(block.split(': list')[0].strip().replace(';', ','))
                       for block in file.read_text().split('=')[1:])
    assert decoded == [[sorted(a) for a in g] for g in catalogue]
    print('Coq inputs down to 47', len(inputs))
    tally, minima, special = Counter(), {}, Counter()
    for t in inputs:
        z, m, p, caps, ceiling = t[:4], t[4], t[5:11], t[11:15], t[15]
        assert len(t) == 16 and ceiling >= 47
        base = 1+sum(map(bool, z))+sum(p)
        assert base + sum(caps) == ceiling
        for i in range(4):
            k = base - bool(z[i]) - sum(x for x, e in zip(p, PAIRS) if i not in e)
            assert caps[i] == (10 if i < m else 6 if k >= 10 else 7)
        for loss in product(range(ceiling-46), repeat=4):
            n = ceiling-sum(loss)
            if n not in (47, 48, 49):
                continue
            s = [u-v for u, v in zip(caps, loss)]
            assert min(s) >= 0
            d, c, a, b = sorted(range(4), key=lambda i: (s[i], i))
            pair = p[PAIRS.index(tuple(sorted((c, d))))]
            load = s[c]+s[d]+pair
            key = n, s[a], s[b]
            tally[n] += 1
            if s[c] >= 6 and ((s[a] >= 9) or (s[b] == 10 and
                    (s[a] == 8 or (s[a] == 7 and pair > 0 and load >= 15)))):
                minima[key] = tuple(map(min, minima.get(key, (100,)*3), (load, s[c], pair)))
            else:
                special[(n,)+canon(s, p, z)[:2]] += 1
    assert tally == {49: 33088, 48: 80895, 47: 176100}
    assert len(special) == 31 and sum(special.values()) == 179
    print('Exact scores', sorted(tally.items()), 'special', sum(special.values()))
    return special, minima


def grow(s, p, h, stats):
    # Grow one row at a time, collapsing equal incidences after each
    # insertion. sig reconstructs every (possibly partial) cell.
    forbidden = {1 << i for i, n in enumerate(s) if n >= 8}
    pairs = [bits(e) for e, n in zip(PAIRS, p) for _ in range(n)]
    result = set()
    for excluded in combinations((1, 2, 4, 8), h):
        states = {(): [15]}
        for t in [15 ^ i for i in excluded] + pairs:
            after = {}
            for F in states.values():
                k = max(F).bit_length()
                for i in range(4, k+1):
                    for j in (range(i+1, max(k, i+1)+1) if t.bit_count() == 2 else [None]):
                        w = (t | 1 << i) if j is None else (t | 1 << i | 1 << j)
                        stats['attempts'] += 1
                        if w in F or any(w & a in forbidden for a in F):
                            continue
                        if any(a & b == a & w == b & w for a, b in combinations(F, 2)):
                            continue
                        g = F+[w]
                        after.setdefault(sig(g), g)
            states = after
        result.update(states)
    return result


def check_shapes(data, special):
    stats = Counter()
    for n, s, p, multiplicity, rows in data:
        assert special.pop((n, tuple(s), tuple(p))) == multiplicity
        h = n-1-sum(s)-sum(p)
        assert 0 <= h <= 4
        saved = {check_record(s, p, h, r) for r in rows}
        assert saved == grow(s, p, h, stats)
        stats['certificates'] += len(rows)
        stats['signatures'] += len(saved)
    assert stats['certificates'] == 1741 and stats['signatures'] == 296
    assert not special
    print('Exterior one-row search', sorted(stats.items()))


@cache
def decode(m):
    assert type(m) == int and 0 <= m < 8192
    return frozenset(i for i in range(13) if m & (1 << i))


def placements():
    for i, g in enumerate(catalogue):
        if len(g) not in (7, 8):
            continue
        n = len(set().union(*g))
        for pattern in range(1 << n):
            k = pattern.bit_count()
            if k > 6:
                continue
            names = sorted(decode(pattern))+list(range(n, n+6-k))
            for f in orbit(catalogue[71]):
                yield i, frozenset(frozenset(names[x] for x in t) for t in f)


def one(row):
    i, right, kind, cost, tickets = row
    g = tuple(catalogue[i])
    f = tuple(map(decode, right))
    assert len(f) == len(set(f)) == 10
    L = frozenset().union(*g, *f)
    assert L == frozenset(range(len(L)))
    t = list(map(decode, tickets))
    assert len(t) == len(set(t)) and all(x <= L for x in t)
    assert kind in ('all', 'short', 'pair', 'rare')
    if kind == 'rare':
        assert frozenset() in t and all(len(q) == 3 for q in t if q)
        assert all(a & b for a in g for b in f)
    else:
        assert frozenset() not in t
    if kind == 'pair':
        assert not t
    assert charge([q for q in t if q], g+f) == cost
    limit = {'all': 4, 'short': 3, 'pair': 2, 'rare': 4}[kind]
    for w in sets(len(L)):
        if len(w) > limit or (w in t if kind == 'rare' else any(q <= w for q in t)):
            continue
        hits = defaultdict(list)
        for b in f:
            hits[b & w].append(b-w)
        assert any((a-w).isdisjoint(other) for a in g for other in hits[a & w])
    return i, frozenset(f)


def pair_costs(rows, minima):
    pending = set(placements())
    assert len(pending) == len(rows) == 9960
    costs = Counter()
    for row in rows:
        pending.remove(one(row))
        i, _, tag, price, _ = row
        key = len(catalogue[i]), 10, tag
        costs[key] = max(costs[key], price)
    assert not pending
    print('New placements checked by transpositions', len(rows), sorted(costs.items()))
    older = json.loads((RESULTS/'disjoint-pair49.json').read_text())
    # check_pair49.py validates the older finite covers separately.
    for a, b, _, _, kind, cost, _ in older['rows']:
        tag = 'rare' if kind == 'empty' else kind
        costs[a, b, tag] = max(costs[a, b, tag], cost)
    assert len(minima) == 12
    assert {(i, j) for i, j, _ in costs} == {(a, b) for _, a, b in minima}
    for (n, a, b), (load, c, count) in sorted(minima.items()):
        missing = 74-n
        for (i, j, tag), cost in costs.items():
            if (i, j) != (a, b):
                continue
            if tag == 'short':
                assert cost < load
            elif tag == 'pair':
                assert count >= 1 and cost == 0
            elif tag == 'all':
                assert cost < missing + load
            else:
                assert tag == 'rare' and cost < c
                bound = max(k for index, k, _ in older['transversals'] if len(catalogue[index]) >= c)
                assert bound + cost < missing
                # The shorter argument covers every nonempty trace.
                assert cost <= 3 and 34+cost < missing+load
    print('All four cover thresholds hold for', len(minima), 'score and size combinations')
    for kind in ('pair', 'all', 'short', 'rare'):
        sample = next(x for x in rows if x[2] == kind)
        bad = sample.copy()
        if kind == 'pair':
            bad[2] = 'all'
        else:
            bad[3] += 1
        try:
            one(bad)
        except AssertionError:
            continue
        raise AssertionError('accepted corrupted '+kind+' record')
    print('Rejected four corrupted cover records')


def graph():
    for n in range(69, 74):
        p = {v for v in ordered(n) if min(v[i]+v[i-1] for i in range(5)) >= 28}
        assert all(largest(v, 28) is None for v in p)
        print('Band', n, 'ordered', len(p), 'classes', len({min(cycle(v)) for v in p}), 'survive 0')
    p = ordered(74)
    for delta in (27, 28):
        possibilities = {v for v in p if all(v[i]+v[i-1] >= delta for i in range(5))}
        classes = {min(cycle(v)) for v in possibilities}
        surviving = {v for v in classes if largest(v, delta) is not None}
        assert len(surviving) == (6 if delta == 27 else 0)
        print('Degree', delta, 'ordered', len(possibilities), 'classes', len(classes),
              'survive', len(surviving), 'frame room', 222-8*delta)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coq', type=Path, required=True)
    args = parser.parse_args()
    data = json.loads(gzip.decompress(DATA.read_bytes()))
    special, minima = scores(args.coq)
    check_shapes(data['shapes'], special)
    pair_costs(data['pairs'], minima)
    graph()
