"""Independent replay of the residual trials, with literal incidence counts."""
from pathlib import Path
from itertools import combinations
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'faces'))
from check_cuts import replay

cases = [('all16',7,True,150,4269),('mixed-allowed',7,False,150,4269),
         ('eight',8,False,150,4270),('free',None,False,180,4271)]


def check(doc,e,saturated,seconds,seed):
    assert doc['saturated_search']==saturated and doc['seed']==seed
    assert doc['seconds']==seconds and doc['workers']==1 and doc['round_limit']==5
    replay(doc,e,None,True)
    for step in doc['iterations']:
        if 'rows' not in step:
            continue
        E = set(step['proposed'])
        F = [{i for i in range(18) if (a//2**i)%2} for a in step['rows']]
        assert len(E)>=7
        high = all(sum(x in R for R in F)==16 for x in E)
        assert high or not saturated
        if high:
            assert 24000+496*sum(R<=E for R in F)<=3984*len(E)
        lows = 0
        for x in E:
            L = [R-{x} for R in F if x in R]
            for T in L:
                # Count meetings in the link, then use the union expansion.
                k = sum(bool(T&S) for S in L)
                assert k==sum(sum(v in S for S in L) for v in T)-sum(
                    sum({u,v}<=S for S in L) for u,v in combinations(T,2))+1
                lows += k < len(L)-8
        assert lows==step['cuts'].get('peak',0)
        print('saturated',high,'peak cuts',lows,flush=True)


if __name__=='__main__':
    for tag,*args in cases:
        print(tag)
        check(json.loads(Path('results/seven-'+tag+'.json').read_text()),*args)

    # The stored all16 run supplies a failing first-round assignment.
    # Each mutation touches one independently reconstructed quantity.
    from contextlib import redirect_stdout
    from io import StringIO
    from copy import deepcopy
    tag,*args = cases[0]
    trial = json.loads(Path('results/seven-'+tag+'.json').read_text())
    for name in ['missing peak cut','missing graph cut','wrong link','wrong M','missed sunflower']:
        bad = deepcopy(trial)
        step = next(it for it in bad['iterations'] if 'rows' in it)
        if name=='missing peak cut':
            step['cuts']['peak'] -= 1
        elif name=='missing graph cut':
            step['cuts']['bipartite'] -= 1
        elif name=='wrong link':
            step['actual'].pop()
        elif name=='wrong M':
            step['M'] += 2
        else:
            step['cuts']['core0'] -= 1
        try:
            with redirect_stdout(StringIO()):
                check(bad,*args)
        except AssertionError:
            print('REJECT',name)
        else:
            raise AssertionError(name)
