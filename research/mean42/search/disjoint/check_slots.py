"""Check global slot propagation against direct small completions."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from ortools.sat.python import cp_model
from global_slots import Slots, NAMES, pool, domains
from verify_prices import points, good, generate, original, records, shape, score
from triads import sample, check_example

if not __debug__:
    raise RuntimeError('assertions required')


def brute(f, traces):
    # Two slot occurrences per row suffice for every input in this test.
    pool = range(20, 20+sum(4-len(t) for t in traces))
    choices = [list(combinations(pool, 4-len(q))) for q in traces]
    for parts in product(*choices):
        rows = f+tuple(q | set(p) for q, p in zip(traces, parts))
        if len(set(rows)) == len(rows) and all(good(*t) for t in combinations(rows, 3)):
            return True
    return False


def solve(f, traces, relax=False):
    m = cp_model.CpModel()
    s = Slots(m, len(traces))
    ids = list(range(len(traces)))
    for i, t in enumerate(traces):
        take = m.new_bool_var('')
        m.add(take == 1)
        s.install(i, sum(1<<j for j in t), take)
    s.finish()
    for i, j in combinations(ids, 2):
        if any(not good(t, traces[i], traces[j]) for t in f):
            s.require(i, j, 1)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 69
    while True:
        status = solver.solve(m)
        if status == cp_model.INFEASIBLE:
            return False
        assert status in (cp_model.OPTIMAL, cp_model.FEASIBLE)
        extra = tuple(t | {20+solver.value(x) for x in s.cells[i]} for i, t in enumerate(traces))
        if relax:
            return True
        duplicate = next(((i, j) for i, j in combinations(ids, 2) if extra[i] == extra[j]), None)
        if duplicate:
            s.separate(duplicate, solver)
            continue
        rows = extra+f
        violation = next((p for p in combinations(range(len(rows)), 3)
                          if not good(*(rows[i] for i in p))), None)
        if violation is None:
            return True
        s.separate([i for i in violation if i < len(extra)], solver)


def capacity(size, common, demand):
    m = cp_model.CpModel()
    s = Slots(m, size)
    for i in range(size):
        active = m.new_bool_var('')
        m.add(active == 1)
        s.install(i, common | (((1 << (3-common.bit_count()))-1) << (3+3*i)), active)
        m.add(s.cells[i][0] == 0)
    s.finish()
    z = cp_model.CpSolver()
    z.parameters.num_search_workers = 1
    assert z.solve(m) == (cp_model.OPTIMAL if demand else cp_model.INFEASIBLE)


def short_pairs(name):
    # For every pair of traces with slots, is the minimum overlap test
    # exact even at larger overlaps? A priori it need not be.
    w, seeds, traces = pool(name)
    f, raw = generate(name)
    assert tuple(map(points, seeds)) == f
    assert set(map(points, traces)) == set(raw)-set(original(name))
    short = [t for t in traces if t.bit_count() < 4]
    bad, meet, need = domains(w, seeds, short)
    blocked = set(bad)
    need = {t: dict(v) for t, v in need.items()}
    tested = accepted = 0
    for t, u in combinations_with_replacement(short, 2):
        a = points(t) | frozenset(range(20, 24-t.bit_count()))
        for h in range(1 + min(4-t.bit_count(), 4-u.bit_count())):
            b = points(u) | frozenset(range(20, 20+h)) | frozenset(range(30, 34-u.bit_count()-h))
            assert len(a) == len(b) == 4 and len(a & b) == (t & u).bit_count()+h
            ok = a != b and all(good(s, a, b) for s in f) and all(
                not (c := shape(g+(a, b))) or score(c) >= score(name) for g in combinations(f, 3))
            assert ok == ((t, u) not in blocked and a != b and h >= need[t].get(u, 0))
            if ok:
                assert (u in meet[t]) == bool(t & u or need[t].get(u))
                assert need[t].get(u) == need[u].get(t)
            tested += 1
            accepted += ok
    print(name, 'overlap sizes checked', tested, 'pairwise admissible', accepted, flush=True)


def main():
    counts = Counter()
    for name in NAMES:
        short_pairs(name)
        f, _, triples, _, stats, examples = sample(name)
        assert stats['multiple_seeds'] > 0
        for group in examples.values():
            check_example(name, f, group)
            assert solve(f, group, relax=True)
            assert not brute(f, group) and not solve(f, group)
        t = [v for v in generate(name)[1] if len(v) == 2 and v not in original(name)]
        if t:
            # Every multiset of size three on a fixed mixed 4-trace domain.
            domain = [t[0], t[-1], triples[0], triples[-1]]
            for g in combinations_with_replacement(domain, 3):
                a = brute(f, g)
                counts[a] += 1
                assert solve(f, g) == a
        print(name, 'two distinct witness tests pass', len(t), 'width-two traces', flush=True)
    assert counts[True] and counts[False]
    print('Direct enumeration and CP-SAT agree', sorted(counts.items()))
    f, _ = generate('11111')
    for d in records('rotation7'):
        assert not solve(f, [points(t) for t in d['sample']], relax=True)
    for cap, core in [(20, 0), (6, 1), (2, 3)]:
        capacity(cap, core, True)
        capacity(cap+1, core, False)
    print('PASS both old 64-row lifts rejected and 20/6/2 boundary and one-past tests')


if __name__ == '__main__':
    main()
