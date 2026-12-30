"""Search all six pools with one global set of exterior labels.

Each trace occurrence has its own slots. All forced outside intersections
are enforced concurrently. Further sunflower violations are separated on
complete families, not on projected triples in isolation.
"""
from collections import defaultdict
from itertools import combinations
import json
import sys
import time
import ortools
from ortools.sat.python import cp_model
from joint7 import columns, domains, seed, limits, atoms, capacity
from incidence import union, sunflower
from verify_prices import DATA

NAMES = ('11111', '11112', '11113', '11122', '11212', '12122')


def pool(name):
    w = tuple(map(int, name))
    f = seed(w)
    cuts = {sum(1 << i for i in d['pivot']) for d in DATA.get(name, {}).get('tests', [])}
    return w, f, [t for t in columns(w, f) if t not in cuts]


class Slots:
    def __init__(self, model, total):
        self.m = model
        self.total = total
        self.rooms = defaultdict(list)
        self.cells = {}
        self.matches = {}
        self.attached = {}

    def install(self, key, t, use):
        slots = []
        for i in range(4 - t.bit_count()):
            x = self.m.new_int_var(0, 2 * self.total - 1, '')
            interval = self.m.new_optional_fixed_size_interval_var(x, 1, use, '')
            for k in range(3):
                for p in combinations(atoms(t), k):
                    self.rooms[p].append(interval)
            if slots:
                self.m.add(x > slots[-1]).only_enforce_if(use)
            self.m.add(x == 0).only_enforce_if(~use)
            slots.append(x)
        self.cells[key] = slots
        self.attached[key] = use

    def finish(self):
        for p, jobs in self.rooms.items():
            cap = (20, 6, 2)[len(p)]
            if len(jobs) > cap:
                self.m.add_cumulative(jobs, [1] * len(jobs), cap)

    def eq(self, x, y):
        key = tuple(sorted((x.index, y.index)))
        if key not in self.matches:
            v = self.m.new_bool_var('')
            self.m.add(x == y).only_enforce_if(v)
            self.m.add(x != y).only_enforce_if(~v)
            self.matches[key] = v
        return self.matches[key]

    def require(self, i, j, amount):
        left, right = self.cells[i], self.cells[j]
        use = [self.attached[i], self.attached[j]]
        if len(left) == len(right) == 1:
            self.m.add(left[0] == right[0]).only_enforce_if(use)
        else:
            self.m.add(sum(self.eq(x, y) for x in left for y in right) >= amount).only_enforce_if(use)

    def separate(self, keys, solver):
        # Any refinement must change at least one exterior equality
        # among these occurrences, or omit some occurrence.
        change = [~self.attached[i] for i in keys]
        for i, j in combinations(keys, 2):
            for x in self.cells[i]:
                for y in self.cells[j]:
                    equal = solver.value(x) == solver.value(y)
                    b = self.eq(x, y)
                    change.append(~b if equal else b)
        self.m.add_bool_or(change)


def forbidden_three(seed_rows, T, bad):
    # Test the same implication as triad_obstruction, including contacts
    # with two different seeds. Skip triples already cut by a bad pair.
    V = [t for t in T if t.bit_count() == 3]
    blocked = {frozenset((t, u)) for t, u in bad}
    edges = {a: set() for a in V}
    for a, b in combinations(V, 2):
        if frozenset((a, b)) not in blocked and any(sunflower(a, b, s) for s in seed_rows):
            edges[a].add(b)
            edges[b].add(a)
    seen = set()
    for a, nbrs in edges.items():
        for b, c in combinations(nbrs, 2):
            if not sunflower(a, b, c) or frozenset((b, c)) in blocked:
                continue
            key = tuple(sorted((a, b, c)))
            if key not in seen:
                seen.add(key)
                yield key


def run(name, limit, restricted=False, triads=False):
    start = time.monotonic()
    w, f, T = pool(name)
    if restricted:
        T = [t for t in T if t.bit_count() < 4]
    bad, meet, need = domains(w, f, T)
    m = cp_model.CpModel()
    x = {t: m.new_int_var(0, capacity(t), '') for t in T}
    on = {t: m.new_bool_var('') for t in T}
    ids = {}
    slots = Slots(m, 64)
    m.add(sum(x.values()) == 64)
    for t in T:
        m.add(x[t] >= 1).only_enforce_if(on[t])
        m.add(x[t] == 0).only_enforce_if(~on[t])
        ids[t] = []
        for i in range(capacity(t)):
            live = on[t]
            if i:
                live = m.new_bool_var('')
                m.add(x[t] > i).only_enforce_if(live)
                m.add(x[t] <= i).only_enforce_if(~live)
            u = (t, i)
            ids[t].append(u)
            slots.install(u, t, live)
            if i:
                p, q = slots.cells[t, i-1], slots.cells[u]
                m.add(sum((a-b) * (128 ** k) for k, (a, b) in enumerate(zip(p, q))) < 0).only_enforce_if(live)
    slots.finish()
    for group, cap in limits(f, T):
        m.add(sum(x[t] for t in group) <= cap)
    for r in f:
        m.add_linear_constraint(sum(x[t] for t in T if t & r), 32, 47)
        for k in (3, 4):
            for p in combinations(atoms(r), k):
                a = sum(p)
                m.add(sum((a & t).bit_count() * x[t] for t in T) <=
                      18*k+4-sum((a & g).bit_count() for g in f))
    for t, u in bad:
        if t == u:
            m.add(x[t] <= 1)
        else:
            m.add_at_most_one(on[t], on[u])
    for t in T:
        exp = sum(x[u] for u in meet[t]) + sum(bool(g & t) for g in f) + (t not in meet[t])
        m.add(exp <= 50).only_enforce_if(on[t])
        if need[t]:
            m.add(sum(z * (x[u] - (u == t)) for u, z in need[t]) <=
                  19 * (4 - t.bit_count())).only_enforce_if(on[t])
        for u, z in need[t]:
            if t > u:
                continue
            # One singleton slot on each side forces both multiplicities to be one.
            if t.bit_count() == u.bit_count() == 3:
                m.add(x[t] <= 1).only_enforce_if(on[u])
                m.add(x[u] <= 1).only_enforce_if(on[t])
                slots.require(ids[t][0], ids[u][0], z)
            else:
                for i in ids[t]:
                    for j in ids[u]:
                        if i < j:
                            slots.require(i, j, z)
    count = 0
    if triads:
        for a, b, c in forbidden_three(f, T, bad):
            m.add_bool_or([~on[a], ~on[b], ~on[c]])
            count += 1
        for i in range(5):
            four = (f+f)[i:i+4]
            m.add(sum(x[t] for t in T if any(not t & (a | b)
                      for a, b in zip(four, four[1:]))) >= 4)
    result = dict(name=name, version=ortools.__version__, restricted=restricted,
                  pool=len(T), conflicts=len(bad), slots=len(slots.rooms[()]),
                  equalities=len(slots.matches), limit=limit, rounds=[])
    if triads:
        result.update(triads=count, four_extras=5)
    s = cp_model.CpSolver()
    s.parameters.num_search_workers = 1
    s.parameters.random_seed = 69
    s.parameters.symmetry_level = 0
    s.parameters.cp_model_presolve = False
    s.parameters.linearization_level = 2
    used = 0
    while used < limit:
        s.parameters.max_deterministic_time = limit - used
        status = s.solve(m)
        if status == cp_model.MODEL_INVALID:
            raise RuntimeError(m.validate())
        used += s.response_proto.deterministic_time
        result['rounds'].append(dict(status=s.status_name(status), branches=s.num_branches))
        if status not in (cp_model.FEASIBLE, cp_model.OPTIMAL):
            break
        keys = [i for i in slots.cells if s.value(slots.attached[i])]
        base = union(f).bit_length()
        rows = list(f) + [i[0] + sum(1 << (base+s.value(x)) for x in slots.cells[i]) for i in keys]
        assert len(rows) == len(set(rows)) == 69 and all(t.bit_count() == 4 for t in rows)
        failures = [g for g in combinations(range(69), 3) if sunflower(*(rows[i] for i in g))]
        result['rounds'][-1]['flowers'] = len(failures)
        if not failures:
            result['candidate'] = rows
            break
        for g in failures:
            slots.separate([keys[i-5] for i in g if i >= 5], s)
    result.update(seconds=round(time.monotonic()-start, 3), used=round(used, 3))
    return result


if __name__ == '__main__':
    direct = '--triads' in sys.argv
    for name in [a for a in sys.argv[1:] if not a.startswith('--')] or NAMES:
        print(json.dumps(run(name, 1 if direct else 5, '--short' in sys.argv, direct),
                         separators=(',', ':')), flush=True)
