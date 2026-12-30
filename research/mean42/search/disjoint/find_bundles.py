"""Regenerate the four-extra-row prices in a separate output directory."""
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys
from bundle_check import maps
from offer_search import Search, charge, common, full, prepare, union

if not __debug__:
    raise RuntimeError('assertions required')


def orbit(g, transforms):
    queue = [frozenset(g)]
    done = set(queue)
    for group in queue:
        for transform in transforms:
            h = frozenset(map(transform, group))
            if h not in done:
                done.add(h)
                queue.append(h)
    return done


def strict(b, pool):
    result = prepare(b, pool)()
    if result[0] < 68.99999:
        return charge(b, pool, result)
    return None


def pivot(pr, b, pool):
    assert union(b) == union(pr.f)
    pool = pool.copy()
    tests = []
    for t in sorted(q for q in pool if not q & pr.f[2]):
        extended = b + (full(b, t),)
        allowed = {q for q in pr.pool(extended) if q & union(b) in pool}
        price = strict(extended, allowed)
        if not price:
            continue
        tests.append([t, price])
        pool.remove(t)
        answer = strict(b, pool)
        if answer:
            return [tests, answer]
    raise ValueError('no closing price', b)


def solve(name, path):
    pr = Search(name)
    transforms = list(maps(pr.f, set(pr.live), pr.n))
    seen, rows, alive = set(), [], {}
    for b in pr.groups():
        g = b[5:]
        if frozenset(g) in seen:
            continue
        equiv = orbit(g, transforms)
        seen |= equiv
        pool = pr.pool(b)
        answer = strict(b, pool)
        if not answer:
            alive[len(rows)] = (b, pool, equiv)
        rows.append([g, answer])
    print(name, 'representatives, labelled, remaining', len(rows), len(seen), len(alive), flush=True)
    save(path, 'bundles-' + name, rows)
    rounds = []
    while alive:
        current = set.union(*(e for _, _, e in alive.values()))
        found = {}
        for i, (b, domain, _) in alive.items():
            other = {q for q in domain if not common(pr.f, q)}
            for q in domain - other:
                u = full(b, q)
                assert u.bit_length() <= pr.n + 4
                if all(frozenset(g+(u,)) in current for g in combinations(b[5:], 3)):
                    other.add(q)
            answer = strict(b, other)
            if answer:
                found[i] = answer
            else:
                assert len(other) <= len(domain)
        if not found:
            break
        for i in found:
            del alive[i]
        rounds.append(found)
    last = {}
    if alive:
        assert name == '11122'
        for i, (b, pool, _) in alive.items():
            for q in pool:
                if common(pr.f, q):
                    assert any(frozenset(g+(full(b, q),)) not in current for g in combinations(b[5:], 3))
            last[i] = pivot(pr, b, {q for q in pool if not common(pr.f, q)})
    print(name, 'rounds', list(map(len, rounds)), 'last', {i: len(x[0]) for i, x in last.items()}, flush=True)
    return rounds, last


def save(path, name, table):
    raw = json.dumps(table, separators=(',', ':')).encode()
    (path / ('disjoint-' + name + '.json.gz')).write_bytes(gzip.compress(raw, mtime=0))


if __name__ == '__main__':
    target = Path(sys.argv[1])
    target.mkdir(exist_ok=True)
    first, final = solve('11122', target)
    second, none = solve('12122', target)
    assert not none
    save(target, 'bundle-steps', {'11122': first, '12122': second, 'last': final})
