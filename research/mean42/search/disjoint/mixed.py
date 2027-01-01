"""Reconstruct the external review's mixed-threshold test on the coupled profiles."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

from coupled import RESULT as COUPLED
from ninepath import I, orbit, solve
from sparse import checks

if not __debug__:
    raise RuntimeError('assertions required')

RESULT=Path(__file__).resolve().parents[2]/'results/disjoint-mixed.csv'


def minimum(p,md,base,control=False):
    spare=[p[i-2]+p[(i+2)%5]-md for i in I]
    budget=(sum(p[i]*(md+spare[i]) for i in I)-2340)//2
    if control:
        budget=9999
        spare=[9999]*5
    paths=[(i,(i+1)%5,(i+2)%5,(i+3)%5) for i in I
           if min(p[(i+j)%5] for j in range(4))>=11]
    blocked=[p[i]+p[(i+2)%5]-21 for i in I]

    def fits(m):
        return sum(m)<=budget and all(m[j]+m[j-2]<=p[j]*spare[j] for j in I)

    def side(j,e,h):
        # h indexes the middle group, e the opposite end. Choose the
        # rows of e with smallest meeting counts with h.
        t=0
        for k in range(1+p[e]):
            n=11+3*k
            if n>p[e]:
                break
            if spare[h]<=k:
                return budget+1
            low=(k+1)*(p[h]-10)
            t=max(t,low+(p[e]-n)*((low+n-1)//n))
            if flag[j]:
                t=max(t,blocked[j]+k*(p[h]-11))
        return t

    values=set()
    for flag in product((0,1),repeat=5):
        if any(not (flag[a] or flag[b]) for a,b,c,q in paths):
            continue
        states={tuple(max(v[i],flag[i]*blocked[i]) for i in I) for v in base}
        states={m for m in states if fits(m)}
        for a,b,c,q in paths:
            if not states:
                break
            # For all k,l, X(k) or Y(l), iff (for all k, X(k)) or
            # (for all l, Y(l)). Keep a single threshold per alternative.
            raised=set()
            for j,t in ((a,side(a,a,c)),(b,side(b,q,b))):
                for v in states:
                    m=v[:j]+(max(v[j],t),)+v[j+1:]
                    if fits(m):
                        raised.add(m)
            states=raised
        values.update(states)
    best=min(map(sum,values),default=-1)
    return best,sorted(m for m in values if sum(m)==best)


def run():
    cost,witnesses=minimum((14,14,14,14,13),19,[(0,)*5],control=True)
    assert cost==26 and len(witnesses)==4
    print('69-row control',cost,witnesses)
    rows=['minimum_degree,sizes,orbit,coupled,mixed,example']
    total=Counter()
    for line in COUPLED.read_text().splitlines()[1:]:
        floor,word,n,_,prior,_=line.split(',')
        p=tuple(map(int,word.split()))
        md=int(floor)
        assert len(orbit(p))==int(n)
        base=checks(p,md,solve(p,2,md),2)
        value,options=minimum(p,md,base)
        if options:
            assert value>=int(prior)>=0
            total[md]+=int(n)
            total[md,'orbits']+=1
        rows.append(','.join([floor,word,n,prior,str(value),' '.join(map(str,options[0] if options else []))]))
    counts=[(total[d],total[d,'orbits']) for d in (28,29,30)]
    print('Degree floors 28, 29 and 30 (ordered, orbits)',counts)
    assert counts==[(285,32),(10,2),(0,0)]
    return '\n'.join(rows)+'\n'


if __name__=='__main__':
    data=run()
    if sys.argv[1:]==['--emit']:
        RESULT.write_text(data)
    else:
        assert not sys.argv[1:] and RESULT.read_text()==data
