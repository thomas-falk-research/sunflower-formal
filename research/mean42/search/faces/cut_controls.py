"""Optional solver and exhaustive graph controls for the lazy cut."""
from itertools import combinations
from model_cut import Strengthened, partition
from check_cuts import witness, audit, snapshot
from model import cp
from family import mask
from controls import fixtures


def compare():
    for n in range(5,9):
        total = legal = crossing = both = 0
        universe = list(combinations(range(n),2))
        for g in combinations(universe,5):
            edges = [set(e) for e in g]
            code = [mask(e) for e in g]
            side = partition(code)
            # Direct test over all 2-colourings, with no dependence on graph traversal.
            cuts = witness(edges)
            assert (side is not None)==cuts
            if cuts:
                assert all((a&side).bit_count()==1 for a in code)
            free = not any(a&b==b&c==a&c for a,b,c in combinations(edges,3))
            assert not (free and cuts)
            total += 1
            legal += free
            crossing += cuts
            both += not (free or cuts)
        print(n,'vertices, five edges',total,'regular',legal,'cut',crossing,
              'nonregular passing cut',both,flush=True)
    print('PASS exhaustive graph controls')


def fixed(g, pass_cut):
    rows = [mask((6,7)+edge) for edge in g]
    rec = snapshot(rows,8)
    failures = audit(rows,8,rec,allow_flowers=True)
    p = Strengthened(8,len(rows),(0,len(rows)),fixed=rows)
    engine = cp.CpSolver()
    engine.parameters.num_workers = 1
    engine.parameters.random_seed = 4269
    assert engine.solve(p.m)==cp.OPTIMAL
    assert bool(p.graph_cuts(rows))!=pass_cut
    assert engine.solve(p.m)==(cp.OPTIMAL if pass_cut else cp.INFEASIBLE)
    print('q',len(rows),'flowers',failures,'cut accepts',pass_cut)
    assert bool(failures)!=pass_cut
    return [rec['r'][v,6,7] for v in range(6)]


if __name__=='__main__':
    compare()
    fixed([(0,1),(1,2),(2,3),(0,3)],True)
    a = fixed([(0,1),(1,2),(0,2),(3,4),(3,5)],True)
    b = fixed([(0,4),(0,1),(1,2),(2,3),(3,5)],False)
    assert a==b==[2,2,2,2,1,1]
    print('PASS q=5 same six named triple multiplicities',a)
    for name,rows in fixtures().items():
        n = max(rows).bit_length()
        p = Strengthened(n,len(rows),(0,len(rows)),fixed=rows,named=snapshot(rows,n)['exceptional'])
        assert set(p.run(20,2)[1])==set(rows)
        print('PASS',name)
