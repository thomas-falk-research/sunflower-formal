"""Solver-free verification of every saved row assignment and cut count."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'seven'))
from examine import check

if not __debug__:
    raise RuntimeError('enable assertions')

runs = [('seven',7,False,60,4280),('eight',8,False,150,4281),
        ('mixed',8,True,150,4282),('free',None,False,150,4283)]


def replay(doc,e,mixed,seconds,seed):
    assert doc['mixed']==mixed
    check(doc,e,False,seconds,seed)
    for it in doc['iterations']:
        if 'rows' not in it:
            continue
        F = [frozenset(x for x in range(18) if n//(2**x)%2) for n in it['rows']]
        exc = set(it['proposed'])
        deg = [sum(x in A for A in F) for x in range(18)]
        assert not mixed or any(deg[x]<16 for x in exc)
        cost = [422,303,200,110]
        assert 29760+440*sum(A<=exc for A in F)<=sum(
            1240*(deg[x]-14)+deg[x]*cost[deg[x]-13] for x in exc)
        seen = Counter()
        for R in F:
            labels = {y:set().union(*(A-R for A in F if R-A=={y})) for y in R}
            assert all(len(w)<=1 for w in labels.values())
            # Reconstruct all six pairs by inclusion-exclusion, then check the
            # actual identities in the exact intersection cells.
            p = {}
            for x,a in combinations(R,2):
                star = [A for A in F if {x,a}<=A]
                count = len(star)+1-sum(len((R-{x,a}) & A) for A in star)
                assert count==sum(A&R=={x,a} for A in F)
                p[x,a] = p[a,x] = count
            for a in R-exc:
                for x in R-{a}:
                    if p[x,a]>=2 and labels[x] and labels[a] and labels[x]!=labels[a]:
                        if deg[x]==16:
                            seen['extension16'] += 1
                        elif deg[x]==15:
                            seen['extension15'] += len(R-{a,x}-exc)
            for x in R:
                a = [y for y in R-{x} if labels[y]]
                if deg[x]==16 and len(a)==2 and sum(p[x,y] for y in a)>5:
                    seen['twins'] += 1
        for tag in ('extension16','extension15','twins'):
            assert seen[tag]==it['cuts'].get(tag,0)
        print('PASS independently recovered',dict(+seen),flush=True)


if __name__=='__main__':
    for tag,*spec in runs:
        print(tag)
        replay(json.loads(Path('results/eight-'+tag+'.json').read_text()),*spec)
