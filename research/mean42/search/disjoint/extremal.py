"""Discover integer covering prices for an extremal five-cycle."""
from fractions import Fraction
from math import lcm
from itertools import combinations
from pathlib import Path
import json,sys
from incidence import atoms,choices,seed,extend,replacement,limits,union,capacity,sunflower
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

def allowed(w,f):
    return [t for t in extend(f)
            if not (z:=replacement(f,t)) or sum(z)>sum(w) or (sum(z)==sum(w) and z<=w)]

def solve(f,pool,cap,pivot=0,hand=False):
    offset=union(f).bit_length()
    if pivot:
        h=4-pivot.bit_count()
        u=pivot+(((1<<h)-1)<<offset)
        G=f+(u,)
        T=[v for t in pool for i in range(1<<h) if (v:=t+(i<<offset)).bit_count()<=4 and
           v!=u and all(not sunflower(r,u,v) for r in f)]
    else:
        G=f
        T=list(pool)
    n=union(G).bit_length()
    mat=[([t],capacity(t)) for t in T]
    mat.extend((a,b+cap-20 if i<n else b) for i,(a,b) in enumerate(limits(G,T)))
    if cap==20:
        for r in G:
            for size in (3,4):
                for sub in combinations(atoms(r),size):
                    m=sum(sub)
                    mat.append(([t for t in T for _ in range((t&m).bit_count())],
                                18*size+4-sum((g&m).bit_count() for g in G)))
    lim=hand if hand else min(2*cap+19,54)
    mat.extend(([t for t in T if r&t],lim-sum(bool(g&r) for g in G)) for r in G)
    col={t:i for i,t in enumerate(T)}
    ids=[(i,col[t]) for i,(a,b) in enumerate(mat) for t in a]
    A=csr_matrix(([1]*len(ids),tuple(zip(*ids))),shape=(len(mat),len(T)))
    B=[b for a,b in mat]
    assert min(B)>=0
    result=linprog(-np.ones(len(T)),A_ub=A,b_ub=B,method='highs')
    assert result.success
    dual={i:Fraction(float(-v)).limit_denominator(100000) for i,v in enumerate(result.ineqlin.marginals) if v<0}
    scale=lcm(*(v.denominator for v in dual.values()))
    y={i:int(v*scale) for i,v in dual.items() if v}
    prices=[0]*len(T)
    for i,v in y.items():
        for t in mat[i][0]:prices[col[t]]+=v
    for j,p in enumerate(prices):
        if p<scale:y[j]=y.get(j,0)+scale-p
    total=sum(B[i]*v for i,v in y.items())
    return dict(pivot=pivot,scale=scale,dual=y,total=total,size=len(T),upper=len(G)+total//scale)

def derive(w,cap,mode):
    f=seed(w)
    pool=allowed(w,f)
    hand={'conditional':51,'fifty':50}.get(mode,False)
    first=solve(f,pool,cap,hand=hand)
    final=first
    cuts=[]
    tested=0
    if mode=='deep' or (w==(1,1,1,1,3) and cap==16):
        for k in range(2 if mode=='deep' else 1):
            original=len(pool)
            for t in list(pool):
                tested+=1
                step=solve(f,pool,cap,t)
                if step['upper']<69:
                    pool.remove(t);cuts.append(step)
                    final=solve(f,pool,cap)
                    if final['upper']<69:break
            if final['upper']<69 or original==len(pool):break
    return dict(cap=cap,name=''.join(map(str,w)),initial=first,steps=cuts,final=final,attempts=tested)
if __name__=='__main__':
    mode=sys.argv[1] if len(sys.argv)>1 else 'basic'
    if mode=='deep':
        w=choices()[int(sys.argv[2])]
        print(json.dumps(derive(w,16,mode),separators=(',',':')))
    else:
        assert mode in ('basic','conditional','fifty')
        for cap in ((16,17,20) if mode=='basic' else (20,)):
            for w in choices():
                print(json.dumps(derive(w,cap,mode),separators=(',',':')),flush=True)
