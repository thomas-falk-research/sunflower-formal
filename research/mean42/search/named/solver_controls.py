"""Optional OR-Tools tests of the exact same formulation as the large runs."""
from itertools import combinations
from pathlib import Path
import hashlib
import json
import ortools
from controls import fixtures
from model import Problem, cp
from family import snapshot, mask, flowers


def fixed():
    def trial(f, n, named, floor, reason=None, full=None):
        p = Problem(n, len(f), (0,len(f)), floor=floor, fixed=f, named=named, full=full)
        result, answer = p.run(30, 3)
        if reason:
            assert result['status'] == 'RELAXATION_INFEASIBLE' and answer is None
            if reason != 'initial':
                assert result['iterations'][0]['cuts'][reason] > 0
        else:
            assert set(answer) == set(f)
    for name, f in fixtures().items():
        n = max(f).bit_length()
        rec = snapshot(f, n)
        named = rec['exceptional']
        present = any(all((a >> x & 1)==0 or x in named for x in range(n)) for a in f)
        trial(f, n, named, rec['M'], full=present)
        trial(f, n, named, rec['M']+1, 'initial')
        trial(f, n, named, rec['M'], 'initial', full=not present)
        if name == 'crossed':
            trial(f, n, (), 0, 'obstruction')
        if name == 'f16':
            trial(f, n, (0,), 0, 'split')
        print('PASS fixed', name, rec['M'], 'all-exceptional row', present)
    trial([15,240,3840], 12, (), 0, 'core0')
    print('PASS floor+1, opposite presence, false split, false exception, empty core')


def exhaustive():
    # On six points two triples of any one link meet. A sunflower core
    # has size >= 3 since its union has size 12-2*core. Thus r<=2 suffices.
    pool = tuple(mask(s) for s in combinations(range(6), 4))
    class Collect(cp.CpSolverSolutionCallback):
        def on_solution_callback(self):
            f = frozenset(a for a, v in p.row.items() if self.value(v))
            assert f not in found
            found[f] = self.value(p.meet)
    for k in range(16):
        reference = {frozenset(f): sum(bool(a & b) for a in f for b in f)
                     for f in combinations(pool,k) if not any(flowers(f))}
        found = {}
        p = Problem(6, k, (0,k), named=())
        s = cp.CpSolver()
        s.parameters.enumerate_all_solutions = True
        p.m.add_decision_strategy(list(p.row.values()), cp.CHOOSE_FIRST, cp.SELECT_MIN_VALUE)
        s.parameters.search_branching = cp.FIXED_SEARCH
        s.parameters.linearization_level = 0
        s.parameters.symmetry_level = 0
        s.parameters.num_workers = 1
        s.parameters.random_seed = 4269
        code = s.solve(p.m, Collect())
        assert code == (cp.OPTIMAL if reference else cp.INFEASIBLE)
        assert found == reference
        print('PASS exact labelled set equality n=6 size', k, 'families', len(found))


if __name__ == '__main__':
    print('OR-Tools', ortools.__version__)
    for tag in ('four','absent','present','five','six','free'):
        data = json.loads(Path('results/named-'+tag+'.json').read_text())
        model = Problem(*data['instance'])
        assert data['model_sha256'] == hashlib.sha256(str(model.m.proto).encode()).hexdigest()
    print('PASS six model hashes')
    fixed()
    exhaustive()
