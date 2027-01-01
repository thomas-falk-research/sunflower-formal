"""Set-based replay of the order-73 experiment, including shared exterior labels."""
import argparse
import ast
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
import gzip
import json
from math import comb, perm
from pathlib import Path

from check_pair49 import sets, charge
from check_root49 import PAIRS, bits, canon, check_record, sig
from root49 import labels, bases
from tickets import catalogue

if not __debug__:
    raise RuntimeError("assertions required")

DATA = Path(__file__).resolve().parents[2]/'results/disjoint-frontier73.json.gz'


@cache
def symmetry(i):
    g = frozenset(catalogue[i])
    n = len(frozenset().union(*g))
    assert frozenset().union(*g) == set(range(n))
    # Test every permutation preserving the vertex degrees.
    degree = [sum(x in t for t in g) for x in range(n)]
    out = []
    for p in permutations(range(n)):
        if any(degree[k] != degree[x] for k, x in enumerate(p)):
            continue
        if frozenset(frozenset(p[a] for a in e) for e in g) == g:
            out.append(p)
    return n, out


def orbit(i, j, t):
    n, left = symmetry(i)
    m, right = symmetry(j)
    assert len(t) == m and all(0 <= v <= n for v in t)
    mapped = [(k, v) for k, v in enumerate(t) if v != n]
    assert len(set(t)-{n}) == len(mapped)
    return {tuple(sorted((r[k], l[v]) for k, v in mapped)) for l in left for r in right}


def decode(i, j, t):
    n = symmetry(i)[0]
    name = [x if x != n else n+t[:k].count(n) for k, x in enumerate(t)]
    assert len(set(name)) == len(t)
    return tuple(catalogue[i]), tuple(frozenset(name[x] for x in a) for a in catalogue[j])


def legal(g, h, w):
    groups = defaultdict(list)
    for y in h:
        groups[y & w].append(y-w)
    for x in g:
        for r in groups.get(w & x, ()):
            if r.isdisjoint(x-w):
                return False
    return True


def maximum(rows):
    # A disjoint pair forces one deletion or the other.
    @cache
    def go(f):
        for x, y in combinations(f, 2):
            if not x & y:
                return max(go(f-{x}), go(f-{y}))
        return len(f)
    return go(frozenset(rows))


def recalc(g, h):
    known = g+h
    n = len(set().union(*known))
    valid = [w for w in sets(n) if legal(g, h, w)]

    def cost(f):
        return charge([x for x in f if not any(y < x for y in f)], known)

    high = min(34 + cost([w for w in valid if w & x]) - sum(x.isdisjoint(y) for y in other)
               for group, other in ((g, h), (h, g)) for x in group)
    if frozenset() in valid:
        return [high, 100, 100, 100]
    tiny = [w for w in valid if len(w) <= 2]
    short = [w for w in valid if len(w) <= 3]
    return [min(high, cost(valid)), cost(short), cost(tiny), 100 if tiny else maximum(short)]


def check_pairs(rows):
    pairs = {(i, j) for i, f in enumerate(catalogue) for j, g in enumerate(catalogue)
             if i <= j and len(f) >= 7 and len(g) >= 9}
    seen = defaultdict(set)
    costs = defaultdict(list)
    for i, j, t, weight, cap in rows:
        assert (i, j) in pairs
        current = orbit(i, j, t)
        assert weight == len(current) and seen[i, j].isdisjoint(current)
        seen[i, j].update(current)
        g, h = decode(i, j, t)
        assert cap == recalc(g, h), (i, j, t, cap)
        costs[len(g), len(h)].append((tuple(cap), g, h))
    assert set(seen) == pairs
    for i, j in pairs:
        n, m = symmetry(i)[0], symmetry(j)[0]
        assert len(seen[i, j]) == sum(comb(m, k)*perm(n, k) for k in range(min(m, n)+1))
    print('Catalogue pairs', len(pairs), 'raw overlaps', sum(map(len, seen.values())),
          'orbits', len(rows))
    return costs


def exterior(q):
    m, s, p, _ = q
    h = m-1-sum(s)-sum(p)
    assert 0 <= h <= 4 and max(p) <= 3
    actual = {}
    number = 0
    for z in labels(h):
        for f in bases(s, p, z):
            number += 1
            actual.setdefault(sig([bits(row) for row in f]), f)
    return actual, number


def feasible(caps, key):
    outside, count, load, c = key
    u, b, a, r = caps
    return count <= a and load <= b and load+outside <= u and c <= r


def profiles(path, costs, order=73):
    from g74 import input_rows
    decoded, inputs = (ast.literal_eval(block.split(': list')[0].strip().replace(';', ','))
                       for block in path.read_text().split('=')[1:])
    assert decoded == [[sorted(a) for a in g] for g in catalogue]
    assert sorted(inputs) == sorted([*z, m, *p, *top, u]
                                    for z, m, p, top, u in input_rows(46))
    print('Coq catalogue', len(decoded), 'inputs through 46', len(inputs))

    @cache
    def possible(pair, params):
        return pair not in costs or any(feasible(t, params) for t, _, _ in costs[pair])

    result, tally = Counter(), Counter()
    for row in inputs:
        z, p, top, u = row[:4], row[5:11], row[11:15], row[15]
        assert 1+sum(map(bool, z))+sum(p)+sum(top) == u
        for loss in product(*(range(min(x, u-46)+1) for x in top)):
            m = u-sum(loss)
            if not 46 <= m <= 49:
                continue
            s = [x-d for x, d in zip(top, loss)]
            tally[m] += 1
            # Choose the complement first. Its root cell gives the two-label demand.
            for (c, d), count in zip(PAIRS, p):
                pair = tuple(sorted(s[i] for i in range(4) if i not in (c, d)))
                if not possible(pair, (order-m, count, count+s[c]+s[d], max(s[c], s[d]))):
                    break
            else:
                result[(m,)+canon(s, p, z)[:2]] += 1
    assert tally == {46: 350235, 47: 176100, 48: 80895, 49: 33088}
    for m in sorted(tally, reverse=True):
        values = [v for key, v in result.items() if key[0] == m]
        print('Score', m, 'records', tally[m], 'exterior records', sum(values), 'shapes', len(values))
    return result


def consistent(f, g, h, a, b):
    # A partial injection from the old exterior labels to the joint
    # support. A missed label stays distinct and cannot be used later.
    labels = set().union(*f)-set(range(4))
    order = sorted(labels, key=lambda x: (-sum(x in w for w in f), x))
    xy = [(i, t) for i, group in ((a, g), (b, h)) for t in group]
    support = set().union(*g, *h)
    fresh = max(labels)+1
    allowed = {}
    for i in (a, b):
        # Test distinct fresh points explicitly against all base pairs.
        for triple in combinations(order+[fresh, fresh+1, fresh+2], 3):
            r = frozenset(triple) | {i}
            if not any(x & y == x & r == y & r for x, y in combinations(f, 2)):
                for k in range(len(order)+1):
                    allowed[i, k, frozenset(order[:k]) & r] = True

    def search(k, remaining, names):
        if k == len(order):
            new = {x: names.get(x, fresh+x) for x in support}
            rows = f+[frozenset(new[x] for x in t) | {i} for i, t in xy]
            assert len(set(rows)) == len(rows) and all(len(r) == 4 for r in rows)
            return not any(x & y == x & z == y & z for x, y, z in combinations(rows, 3))
        for x in [None]+sorted(remaining):
            after = names if x is None else {**names, x: order[k]}
            if all((i, k+1, frozenset(after[u] for u in t if u in after)) in allowed
                   for i, t in xy):
                if search(k+1, remaining-{x}, after):
                    return True
        return False

    return search(0, support, {})


def joint(f, q, costs):
    m, s, p, _ = q
    a, b = 0, 3
    c, d = 1, 2
    t = p[PAIRS.index((c, d))]
    params = 73-m, t, t+s[c]+s[d], max(s[c], s[d])
    compatible = [(g, h) for cap, g, h in costs[s[a], s[b]] if feasible(cap, params)]
    assert m == 46 and (s[a], s[b]) == (7, 9) and compatible
    assert not any(consistent(f, g, h, a, b) for g, h in compatible)
    print('Shared labels', s, p, 'incompatible placements', len(compatible))
    return len(compatible)


def canonical(f):
    root = frozenset(range(4))
    points = set().union(*f)-root
    labels = sorted(points, key=lambda x: sorted(bits(row & root) for row in f if x in row))
    rename = {x: v for v, x in enumerate(labels, 4)}
    return [frozenset(rename.get(x, x) for x in row) for row in f]


def check_exterior(shapes, pending, costs, match=joint, expected=(64, 7234, 4, 17)):
    total = Counter()
    saved = None
    for q, attempts, data in shapes:
        m, s, p, count = q
        assert pending.pop((m, tuple(s), tuple(p))) == count
        actual, n = exterior(q)
        total['bases'] += n
        total['signatures'] += len(actual)
        total['reported insertions'] += attempts
        h = m-1-sum(s)-sum(p)
        for signature, i, cost, tickets in data:
            key = tuple(map(tuple, signature))
            f = canonical(actual.pop(key))
            if i == 4:
                assert not cost and not tickets
                total['shared placements'] += match(f, q, costs)
                total['shared cases'] += 1
                continue
            record = dict(rows=[sorted(r) for r in f], cut=dict(
                kind='cover', point=i, cost=cost, pairs=tickets))
            assert check_record(s, p, h, record) == key
            total['covers'] += 1
            if cost > 0:
                saved = s, p, h, record
        assert not actual
    assert not pending
    assert (len(shapes), total['covers'], total['shared cases'], total['shared placements']) == expected
    print('Exterior replay', sorted(total.items()))
    return saved


def controls(rows, costs, saved):
    s, p, h, record = saved
    first = rows[0]
    bad = first[:4]+[[first[4][0]+1]+first[4][1:]]
    empty = dict(record, cut=dict(record['cut'], cost=0, pairs=[]))
    def require_cost(row):
        i, j, t, _, bound = row
        assert recalc(*decode(i, j, t)) == bound

    require_cost(first)
    for f in (lambda: require_cost(bad), lambda: check_record(s, p, h, empty),
              lambda: orbit(first[0], first[1], [0]*6)):
        try:
            f()
        except AssertionError:
            continue
        raise AssertionError('accepted damaged data')
    # The last check must also accept a genuinely compatible base.
    _, g, t = costs[7, 9][0]
    assert consistent([frozenset(range(4)), frozenset({0, 3, 4, 5})], g, t, 0, 3)
    print('Accepted a compatible base and rejected three corruptions')


def run(path):
    data = json.loads(gzip.decompress(DATA.read_bytes()))
    rows = data['rows']
    costs = check_pairs(rows)
    pending = profiles(path, costs)
    saved = check_exterior(data['shapes'], pending, costs)
    controls(rows, costs, saved)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coq', required=True, type=Path)
    run(parser.parse_args().coq)
