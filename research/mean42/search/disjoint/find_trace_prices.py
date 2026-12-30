"""Optional discovery replay for the trace charges and 11113 proof tree."""
import json
from itertools import combinations
from pathlib import Path
import sys
from incidence import atoms, union, sunflower
from offer_search import Search, prepare, charge, full

if not __debug__:
    raise RuntimeError('assertions required')


def digits(q):
    return [x.bit_length()-1 for x in atoms(q)]


def close(problem, planted, excluded, pool, result):
    scale, total, fees, bonus = charge(planted, pool, result)
    paths = problem.paths(planted)
    used, holes = set(), set()
    for k in range(5):
        for v in combinations(atoms(union(planted)), k):
            q = sum(v)
            if q in pool or q in planted:
                continue
            amount = 0
            for tag, p, *tail in fees:
                yes = (q & p == p if tag == 'T' else bool(q & p) if tag == 'M' else q & p == tail[0])
                if yes:
                    amount += tail[-1]
            if amount >= scale + bonus.count(q):
                continue
            if any(sunflower(a, b, q) for a, b in combinations(planted, 2)):
                continue

            def blocked(path):
                a, b, c, d = path
                return not q & (b | c) and ((a & q).bit_count(), (d & q).bit_count()) in paths[path]

            if any(blocked(p) for p in used):
                continue
            path = next((p for p in paths if blocked(p)), None)
            if path:
                used.add(path)
            else:
                assert any(q & mask == t for mask, t in excluded)
                holes.add(q)
    return dict(blocks=sorted(holes), paths=[[planted.index(a) for a in p] for p in sorted(used)],
                fees=[[tag, *map(digits, args[:-1])] for tag, *args in fees for _ in range(args[-1])],
                bonus=list(map(digits, bonus)), scale=scale)


def initial(problem):
    base = problem.raw.copy()
    prior, tests = [], []
    f = problem.f
    for t in problem.cuts:
        b = f + (full(f, t),)
        pool = problem.pool(b, base)
        record = close(problem, b, prior, pool, prepare(b, pool)())
        needed = sorted({q & union(f) for q in record.pop('blocks')})
        tests.append(dict(pivot=digits(t), prior=list(map(digits, needed)), **record))
        base.remove(t)
        prior.append((union(f), t))
    return dict(seeds=list(map(digits, f)), avoid=problem.low, tests=tests)


def tree(problem, b, prior):
    pool = {q for q in problem.pool(b) if all(q & m != t for m, t in prior)}
    solve = prepare(b, pool)
    result = solve(set())
    blocked = set()
    if result[0] > 68.99999:
        a, second = problem.f[:2]
        blocked = {q for q in pool if not q & (a | second)}
        result = solve(blocked)
        assert result[0] < 68.99999

        def order(q):
            return (q & union(problem.f)).bit_count(), q

        # Add back each trace if we can still afford the closing price.
        for q in sorted(blocked, key=order, reverse=True):
            other = solve(blocked-{q})
            if other[0] < 68.99999:
                result = other
                blocked.remove(q)
    children = []
    prefix = prior.copy()
    if blocked:
        for q in sorted(blocked, key=order):
            children.append([digits(q), tree(problem, b+(full(b, q),), prefix)])
            prefix.append((union(b), q))
    record = close(problem, b, prefix, pool-blocked, result)
    return dict(children=children, blocks=list(map(digits, record.pop('blocks'))), **record)


if __name__ == '__main__':
    target = Path(sys.argv[1])
    target.mkdir(exist_ok=True)
    p = Search('11113')
    data = {'11113': initial(p), '12122': initial(Search('12122'))}
    (target/'disjoint-trace-prices.json').write_text(json.dumps(data, separators=(',', ':'))+'\n')
    proof = tree(p, p.f, [(union(p.f), t) for t in p.cuts])
    (target/'disjoint-branch11113.json').write_text(json.dumps(proof, separators=(',', ':'))+'\n')
