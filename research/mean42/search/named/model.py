"""Labelled 0/1 formulation, with exact lazy separation. Optional OR-Tools."""
from itertools import combinations as subsets
from collections import Counter
from pathlib import Path
import hashlib
import json
import resource
import time

import ortools
from ortools.sat.python import cp_model as cp
from family import mask, members, snapshot, flowers, obstruction


class Problem:
    def __init__(self, n, size, degrees, exceptional=None, floor=0, full=None,
                 fixed=None, named=None, maximize=False):
        self.n = n
        self.fixture = (n, size, degrees, exceptional, floor, full, fixed, named, maximize)
        self.m = m = cp.CpModel()
        pts = range(n)
        self.row = {mask(s): m.new_bool_var(f'R{s}') for s in subsets(pts, 4)}
        self.bad = [m.new_bool_var(f'E{x}') for x in pts]
        m.add(sum(self.row.values()) == size)
        if exceptional is not None:
            m.add(sum(self.bad) == exceptional)
        if named is not None:
            for x, b in enumerate(self.bad):
                m.add(b == int(x in named))
        if fixed is not None:
            assert len(set(fixed)) == len(fixed) and set(fixed) <= self.row.keys()
            for a, v in self.row.items():
                m.add(v == int(a in fixed))
        if full is not None:
            # Existence of an all-exceptional selected row. At e=4 at most one.
            hits = []
            for a, v in self.row.items():
                h = [self.bad[x] for x in members(a)] + [v]
                if full:
                    hits.append(m.new_bool_var('all'+str(a)))
                    m.add_bool_and(h).only_enforce_if(hits[-1])
                else:
                    m.add(sum(h) <= 4)
            if full:
                m.add_bool_or(hits)

        index = {s: [] for k in (1, 2, 3) for s in subsets(pts, k)}
        for a in self.row:
            for k in (1, 2, 3):
                for s in subsets(members(a), k):
                    index[s].append(a)
        self.index = index
        self.val, self.one = {}, {}
        terms = []
        for s, containing in index.items():
            lo, hi = {1: degrees, 2: (0, 6), 3: (0, 2)}[len(s)]
            a = self.val[s] = m.new_int_var(lo, hi, str(s))
            m.add(a == sum(self.row[t] for t in containing))
            w = self.one[s] = {j: m.new_bool_var(f'{s}={j}') for j in range(lo, hi+1)}
            m.add_exactly_one(w.values())
            m.add(a == sum(j*b for j, b in w.items()))
            terms.append((-1 if len(s) == 2 else 1)*sum((j*j)*b for j, b in w.items()))
        self.hist = {}
        for x in pts:
            pairs = [tuple(sorted((x, y))) for y in pts if x != y]
            m.add(sum(self.val[s] for s in pairs) == 3*self.val[x,])
            for j in range(7):
                self.hist[x, j] = h = m.new_int_var(0, n-1, f'H{x},{j}')
                m.add(h == sum(self.one[s][j] for s in pairs))
            m.add(sum(self.hist[x, j] for j in range(7)) == n-1)
        for x, y in subsets(pts, 2):
            m.add(sum(self.val[tuple(sorted((x, y, z)))] for z in pts if z not in (x, y))
                  == 2*self.val[x, y])
        self.meet = m.new_int_var(size, size*size, 'M')
        m.add(self.meet == sum(terms)-size)
        m.add(self.meet >= floor)
        if maximize:
            m.maximize(self.meet)
        assert not m.validate()

    def separate(self, rows, proposed):
        """Exclude every observed sunflower, one obstruction per false negative,
        and the exact star assignment for each false positive. All cuts are valid
        even if the next solution changes the labels of its exceptional points.
        """
        cuts = Counter()
        for a, b, c in flowers(rows):
            self.m.add(self.row[a]+self.row[b]+self.row[c] <= 2)
            cuts['core'+str((a & b).bit_count())] += 1
        chosen = set(rows)
        for x, bit in enumerate(self.bad):
            star = [a for a in rows if a >> x & 1]
            triple = obstruction(star, x)
            if triple and x not in proposed:
                self.m.add(sum(self.row[a] for a in triple) <= 2+bit)
                cuts['obstruction'] += 1
            if not triple and x in proposed:
                self.m.add_bool_or([~bit] + [~self.row[a] if a in chosen else self.row[a]
                                             for a in self.index[x,]])
                cuts['split'] += 1
        return dict(cuts)

    def run(self, seconds, rounds, seed=4269, save=None):
        from audit import audit
        start = time.monotonic()
        digest = hashlib.sha256(str(self.m.proto).encode()).hexdigest()
        log = []
        status = 'ROUND_LIMIT'
        solution = None
        for iteration in range(rounds):
            remaining = seconds-(time.monotonic()-start)
            if remaining <= 0:
                status = 'WALL_LIMIT'
                break
            s = cp.CpSolver()
            s.parameters.num_workers = 1
            s.parameters.random_seed = seed
            s.parameters.max_time_in_seconds = remaining
            code = s.solve(self.m)
            assert code != cp.MODEL_INVALID
            info = dict(cp=s.status_name(code), branches=s.num_branches,
                        conflicts=s.num_conflicts, wall=round(s.wall_time, 4),
                        deterministic=s.response_proto.deterministic_time)
            log.append(info)
            if code not in (cp.OPTIMAL, cp.FEASIBLE):
                status = 'RELAXATION_' + s.status_name(code)
                break
            rows = tuple(a for a, v in self.row.items() if s.value(v))
            proposed = tuple(x for x, b in enumerate(self.bad) if s.value(b))
            rec = snapshot(rows, self.n)
            # Read back every selector and named endpoint, including zeros.
            for key, v in self.val.items():
                observed = rec['d'][key[0]] if len(key) == 1 else rec['q' if len(key) == 2 else 'r'][key]
                assert s.value(v) == observed and s.value(self.one[key][observed])
            assert all(s.value(h) == len(rec['hist'][x][j]) for (x, j), h in self.hist.items())
            assert rec['M'] == s.value(self.meet)
            cut = self.separate(rows, proposed)
            independent = audit(rows, self.n, rec, self.fixture[4], allow_flowers=True)
            assert independent == sum(v for k, v in cut.items() if k.startswith('core'))
            info.update(M=rec['M'], cuts=cut, proposed=proposed, actual=rec['exceptional'], rows=rows)
            if not cut:
                assert proposed == rec['exceptional']
                audit(rows, self.n, rec, self.fixture[4])
                solution = rows
                status = 'CHECKED_FAMILY'
                break
        output = dict(instance=self.fixture, model_sha256=digest, binary_rows=len(self.row),
                      ortools=ortools.__version__, seed=seed, workers=1, seconds=seconds,
                      round_limit=rounds, elapsed=round(time.monotonic()-start, 3),
                      maxrss_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                      status=status, iterations=log)
        if save:
            Path(save).write_text(json.dumps(output, indent=1)+'\n')
        return output, solution


if __name__ == '__main__':
    for tag, count, full in [('four', 4, None), ('absent', 4, False), ('present', 4, True),
                             ('five', 5, None), ('six', 6, None), ('free', None, None)]:
        p = Problem(18, 69, (13, 16), count, 2899, full)
        out, rows = p.run(25, 4, save=f'results/named-{tag}.json')
        print(tag, out['status'], out['elapsed'], [(i.get('M'), i.get('cuts'))
              for i in out['iterations']], flush=True)
        if rows is not None:
            print('SURVIVOR', tag, rows)
