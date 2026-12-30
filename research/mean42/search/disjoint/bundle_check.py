"""Rebuild four-row domains and verify integer prices, without an optimizer."""
from functools import cache
from itertools import combinations, permutations
from operator import or_
from functools import reduce
import gzip
import json
from verify_prices import BASE, generate, original, score, points, rejects, good

if not __debug__:
    raise RuntimeError('assertions required')


def mask(s):
    return sum(1 << i for i in s)


def earlier(name, path):
    return score(''.join(map(str, min(v[i:]+v[:i] for v in (path, path[::-1])
                                        for i in range(5))))) < score(name)


def universe(name):
    seeds, raw = generate(name)
    initial = set(raw) - set(original(name))
    n = len(set().union(*seeds))
    core = sorted(q for q in initial if any(not q & (a | b)
                  for a, b in zip(seeds[:3], seeds[1:4])))
    assert len(core) == 28 and all(len(t) in (3, 4) for t in core)
    # Brute force on FOUR named exterior points, permitting every equality.
    extras = [p | frozenset(v) for p in core for v in combinations(range(n, n+4), 4-len(p))]
    allrows = seeds + tuple(extras)
    width = [[len(a & b) for b in allrows] for a in allrows]

    @cache
    def bad(ids):
        if len(ids) == 2 and any(not good(s, *(allrows[i] for i in ids)) for s in seeds):
            return True
        if len(ids) == 3 and not good(*(allrows[i] for i in ids)):
            return True
        for old in combinations(range(5), 5-len(ids)):
            five = old + ids
            # A simple graph of order five with every degree two is a cycle.
            if any(sum(width[i][j] > 0 for j in five) != 3 for i in five):
                continue
            for p in permutations(five[1:]):
                q = five[:1] + p
                w = tuple(width[q[i]][q[i-1]] for i in range(5))
                if all(w):
                    if earlier(name, w):
                        return True
                    break
            else:
                raise AssertionError('invalid degree-two graph')
        return False

    def valid(ids):
        return not any(bad(part) for k in range(2, 5) for part in combinations(ids, k))

    assert all(good(s, t, q) for q in extras for s, t in combinations(seeds, 2))
    assert not any(bad((i,)) for i in range(5, len(allrows)))
    groups = {frozenset(mask(allrows[i]) for i in g)
              for g in combinations(range(5, len(allrows)), 4) if valid(g)}
    return tuple(map(mask, seeds)), set(map(mask, initial)), n, groups


def maps(f, live, n):
    # The two private pairs at B,C for 11122 are distinguished from
    # the two-point junctions. Check each substitution on the actual domain.
    rows = [points(a) for a in f]
    signatures = [tuple(i for i, a in enumerate(rows) if x in a) for x in range(n+4)]
    blocks = {k: [i for i, v in enumerate(signatures) if k == v] for k in set(signatures)}
    reverse = [3, 2, 1, 0, 4]
    reflection = [blocks[tuple(sorted(reverse[i] for i in sig))][blocks[sig].index(j)]
                  for j, sig in enumerate(signatures)]
    transforms = [reflection]
    for block in blocks.values():
        for j in block[1:]:
            change = list(range(n+4))
            change[block[0]], change[j] = j, block[0]
            transforms.append(change)
    for t in transforms:
        assert sorted(t) == list(range(n+4))
        conv = cache(lambda x, t=t: mask(t[i] for i in points(x)))
        assert set(map(conv, f)) == set(f)
        assert set(map(conv, live)) == live
        yield conv


def price(name, f, live, n, group, record, prior=lambda q: False):
    scale, total, fees, bonus = record
    b = f + tuple(group)
    support = reduce(or_, b)
    assert support == (1 << support.bit_length())-1
    assert set(bonus) <= set(b) and type(scale) is int and scale > 0
    through, meet, cell = [], [], []
    bound = -len(bonus)
    for k, *args, m in fees:
        assert type(m) is int and m > 0
        if k == 'T':
            p, = args
            assert p & support == p
            bound += m * {1: 20, 3: 2, 4: 1}[p.bit_count()]
            through.append((p, m))
        elif k == 'X':
            s, p = args
            assert s in b and p & s == p
            bound += m * {1: 10, 2: 3}[p.bit_count()]
            cell.append((s, p, m))
        else:
            s, = args
            assert k == 'M' and s in b
            bound += 50*m
            meet.append((s, m))
    assert total == bound < 69*scale
    paths = []
    for a, c, d, e in permutations(b, 4):
        if a > e or a & (d | e) or c & e or not (a & c and c & d and d & e):
            continue
        pre = ((a & c).bit_count(), (c & d).bit_count(), (d & e).bit_count())
        paths.append((a, c | d, e, pre))
    pairs = [(r, s, r & s) for r, s in combinations(b, 2)]
    tests = 0
    # A row outside the five seeds has a base preimage in live. Enumerate
    # ALL possible subsets of the newly exposed labels, including the empty set.
    for t in live | set(f):
        for j in range(1 << (support.bit_length()-n)):
            q = t | (j << n)
            if q.bit_count() > 4:
                continue
            tests += 1
            paid = sum(m for p, m in through if q & p == p)
            paid += sum(m for r, m in meet if q & r)
            paid += sum(m for r, p, m in cell if q & r == p)
            if paid >= scale + bonus.count(q):
                continue
            assert q not in b
            if prior(q):
                continue
            if any(q & r == q & s == core for r, s, core in pairs):
                continue
            assert any(not q & mid and a & q and e & q and
                       earlier(name, pre + ((q & e).bit_count(), (q & a).bit_count()))
                       for a, mid, e, pre in paths), (name, group, q)
    return tests


def cover(domain, transforms, groups):
    # Check one representative per orbit against an independently enumerated domain.
    unseen = domain.copy()
    orbits = []
    for group in groups:
        start = frozenset(group)
        assert start in unseen and len(group) == 4
        queue = [start]
        unseen.remove(start)
        for cur in queue:
            for g in transforms:
                key = frozenset(map(g, cur))
                if key in unseen:
                    queue.append(key)
                    unseen.remove(key)
                else:
                    assert key in domain
        orbits.append(set(queue))
    assert not unseen
    return orbits


def audit(name):
    f, live, n, unseen = universe(name)
    size = len(unseen)
    transforms = list(maps(f, live, n))
    data = json.loads(gzip.decompress((BASE/f'disjoint-bundles-{name}.json.gz').read_bytes()))
    reps = [g for g, _ in data]
    orbits = cover(unseen, transforms, reps)
    rejects(lambda: cover(unseen, transforms, reps[:-1]))
    rejects(lambda: cover(unseen, transforms, reps[:1] + reps))
    active = {}
    total = 0
    for idx, ((group, record), orbit) in enumerate(zip(data, orbits, strict=True)):
        if record is None:
            active[str(idx)] = orbit
        else:
            total += price(name, f, live, n, group, record)
    left = len(active)
    survivors = sum(map(len, active.values()))
    group, record = next((g, r) for g, r in data if r)
    rejects(lambda: price(name, f, live, n, group, [record[0], record[1]-1, *record[2:]]))
    rejects(lambda: price(name, f, live, n, group, [record[0], record[1], [], record[3]]))
    print(name, size, 'labelled,', len(data), 'representatives,', total,
          'projections checked, left', left, 'representatives,', survivors, 'labelled', flush=True)

    steps = json.loads(gzip.decompress((BASE/'disjoint-bundle-steps.json.gz').read_bytes()))

    def blocked(g, prior):
        # This test is only used with a four-row group on the initial n
        # labels and possibly some already numbered exterior points.
        support = reduce(or_, (*f, *g))
        groups = set().union(*active.values())

        def skip(q):
            v = q & support
            if v in prior:
                return True
            if not any(not v & (a | b) for a, b in zip(f[:3], f[1:4])):
                return False
            # For a fifth common extra, only one slot can remain unseen.
            assert v.bit_count() in (3, 4)
            x = v if v.bit_count() == 4 else v | (1 << support.bit_length())
            assert x.bit_length() <= n+4 and x not in g
            return any(frozenset(sub) not in groups for sub in combinations([*g, x], 4))
        return skip

    for batch in steps[name]:
        assert set(batch) <= set(active)
        checks = 0
        for i, entry in batch.items():
            g, _ = data[int(i)]
            checks += price(name, f, live, n, g, entry, blocked(g, set()))
        for i in batch:
            del active[i]
        print('Simultaneous round', len(batch), 'prices,', checks, 'projections, left',
              len(active), 'representatives,', sum(map(len, active.values())), 'labelled')
    if name == '11122':
        assert set(active) == set(steps['last'])
        for i, (cuts, final) in steps['last'].items():
            g, _ = data[int(i)]
            assert max(g) < 1 << n
            banned = set()
            checks = 0
            for t, entry in cuts:
                assert t in live and t not in banned
                assert sum(bool(t & r) for r in f[:4]) >= 3
                pivot = t | (((1 << (4-t.bit_count()))-1) << n)
                assert pivot not in g
                checks += price(name, f, live, n, g+[pivot], entry, blocked(g, banned))
                banned.add(t)
            checks += price(name, f, live, n, g, final, blocked(g, banned))
            print('Representative', i, 'additional cuts', len(cuts), 'projections', checks,
                  'last price', str(final[1]) + '/' + str(final[0]))
    else:
        assert not active
    print('PASS', name, 'all prices, orbits, branch dependencies and mutations')


if __name__ == '__main__':
    for name in ('11122', '12122'):
        audit(name)
