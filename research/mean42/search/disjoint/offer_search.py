"""Untrusted price discovery. Outputs are checked independently and, for
the two trace cuts and the 11113 tree, by Coq.
"""
from fractions import Fraction
from itertools import combinations, permutations
from functools import cache
import math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from joint7 import order, columns
from incidence import seed, choices, atoms, union, sunflower
from verify_prices import original


def prepare(b, pool):
    rows = []
    for k, cap in [(1, 20), (3, 2), (4, 1)]:
        for group in combinations(atoms(union(b)), k):
            core = sum(group)
            if k == 4:
                affected = [core] if core in pool else []
            else:
                affected = [q for q in pool if core & q == core]
            if affected:
                rows.append((('T', core), affected, cap - sum(core & p == core for p in b)))
    for p in b:
        rows.append((('M', p), [q for q in pool if q & p], 50 - sum(bool(r & p) for r in b)))
        for k, cap in [(1, 10), (2, 3)]:
            for group in combinations(atoms(p), k):
                t = sum(group)
                rows.append((('X', p, t), [q for q in pool if q & p == t],
                             cap - sum(r & p == t for r in b)))
    col = {q: j for j, q in enumerate(sorted(pool))}
    cells = [(i, col[q]) for i, (_, affected, _) in enumerate(rows) for q in affected]
    matrix = csr_matrix((np.ones(len(cells), dtype=np.int64), tuple(zip(*cells))),
                        shape=(len(rows), len(pool)))
    rhs = np.array([limit for _, _, limit in rows])

    def price(omit=None):
        bounds = (0, None) if omit is None else [(0, 0 if q in omit else 69) for q in col]
        sol = linprog(-np.ones(len(pool)), A_ub=matrix, b_ub=rhs, bounds=bounds, method='highs')
        assert sol.success
        dual = [Fraction(-v).limit_denominator(100000) for v in sol.ineqlin.marginals]
        scale = math.lcm(*(v.denominator for v in dual))
        return -sol.fun + len(b), scale, {r[0]: int(v*scale) for r, v in zip(rows, dual) if v}
    return price


def paid(weights, q):
    def applies(tag, p, *t):
        return p & q == p if tag == 'T' else bool(p & q) if tag == 'M' else p & q == t[0]
    return sum(v for k, v in weights.items() if applies(*k))


def charge(b, pool, result):
    _, scale, dual = result
    weights = dual.copy()
    bonus = []
    for r in b:
        surplus = paid(weights, r)-scale
        if surplus < 0:
            weights['T', r] = -surplus
        else:
            bonus.extend([r]*surplus)

    def bound(key):
        if key[0] == 'T':
            return {1: 20, 3: 2, 4: 1}[key[1].bit_count()]
        if key[0] == 'X':
            return {1: 10, 2: 3}[key[2].bit_count()]
        assert key[0] == 'M'
        return 50

    total = sum(bound(k)*v for k, v in weights.items()) - len(bonus)
    assert total < 69*scale
    assert all(paid(weights, t) >= scale + bonus.count(t) for t in list(pool) + list(b))
    return [scale, total, [[*k, v] for k, v in weights.items()], bonus]


def full(b, q):
    return q | (((1 << (4 - q.bit_count()))-1) << union(b).bit_length())


def common(f, q):
    return any(not q & (a | b) for a, b in zip(f[:3], f[1:4]))


class Search:
    def __init__(self, name):
        w = tuple(map(int, name))
        self.f = seed(w)
        self.n = union(self.f).bit_length()
        self.raw = columns(w, self.f)
        self.cuts = [sum(1 << i for i in q) for q in original(name)]
        self.live = [q for q in self.raw if q not in self.cuts]
        self.low = sorted(v for v in choices() if order(v) < order(w))
        self.before = {r[i:]+r[:i] for v in self.low for r in (v, v[::-1]) for i in range(5)}

    @cache
    def paths(self, b):
        out = {}
        for a, r, s, d in permutations(b, 4):
            if a > d or a & (s | d) or r & d or not (a & r and r & s and s & d):
                continue
            prefix = ((a & r).bit_count(), (r & s).bit_count(), (s & d).bit_count())
            endings = {(v[4], v[3]) for v in self.before if prefix == v[:3]}
            if endings:
                out[a, r, s, d] = endings
        return out

    def permitted(self, b):
        pairs = list(combinations(b, 2))
        table = [(a, r | s, d, ends) for (a, r, s, d), ends in self.paths(b).items()]

        def allowed(q):
            return q not in b and not any(sunflower(p, r, q) for p, r in pairs) and not any(
                not q & middle and ((q & a).bit_count(), (q & d).bit_count()) in ends
                for a, middle, d, ends in table)
        return allowed

    def pool(self, b, base=None):
        test = self.permitted(b)
        support = union(b) ^ union(self.f)
        return {t + sum(extra) for t in (self.live if base is None else base)
                for k in range(5-t.bit_count()) for extra in combinations(atoms(support), k)
                if test(t+sum(extra))}

    def groups(self):
        core = sorted(t for t in self.live if common(self.f, t))

        def extend(b, start, k):
            if not k:
                yield b
                return
            n = union(b).bit_length()
            test = self.permitted(b)
            for i in range(start, len(core)):
                t = core[i]
                for q in ([t] if t.bit_count() == 4 else [t+(1<<z) for z in range(self.n, n+1)]):
                    if i == start and len(b) > 5 and q <= b[-1]:
                        continue
                    if test(q):
                        yield from extend(b+(q,), i, k-1)
        yield from extend(self.f, 0, 4)
