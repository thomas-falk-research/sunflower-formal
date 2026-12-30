"""Follow-up on 11113. Plant each surviving trace and name its exterior points."""
from itertools import combinations
from joint7 import columns,compatible,limits,capacity,seed,atoms,union
from joint_check import records
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
from time import monotonic
import numpy as np
import json
import sys

if not __debug__:
    raise RuntimeError('assertions required')

def main():
    start=monotonic()
    w=(1,1,1,1,3)
    F=seed(w)
    D=next(r for r in records('cascade7') if r['name']=='11113')
    out={r['pivot'] for r in D['steps']}
    T=[t for t in columns(w,F) if t not in out]
    assert len(T)==687
    sig={t:tuple((r&t).bit_count() for r in F) for t in T}
    if len(sys.argv)>1:
        earlier=json.load(open(sys.argv[1]))
        gone={r['pivot'] for r in earlier['tests'] if r['total']<63*earlier['scale']}
        assert len(gone)==4 and gone<=set(T)
        T=[t for t in T if t not in gone]
    n=union(F).bit_length()
    results=[]
    for t in T:
        h=4-t.bit_count()
        a=t+(((1<<h)-1)<<n)
        B=F+(a,)
        P=[]
        for u in T:
            for i in range(1<<h):
                b=u+(i<<n)
                if b.bit_count()>4 or a==b or any(a&r==b&r==a&b for r in F):continue
                if compatible(w,sig[t],sig[u],(a&b).bit_count()):P.append(b)
        J={p:i for i,p in enumerate(P)}
        rows=list(limits(B,P))
        for r in B:
            rows.append(([p for p in P if p&r],50-sum(bool(r&g) for g in B)))
            for k in (3,4):
                for q in combinations(atoms(r),k):
                    Q=sum(q)
                    rows.append(([p for p in P for _ in range((p&Q).bit_count())],
                                 18*k+4-sum((g&Q).bit_count() for g in B)))
        V=[(i,J[p]) for i,(C,_) in enumerate(rows) for p in C]
        M=csr_matrix((np.ones(len(V),dtype=np.int64),tuple(zip(*V))),shape=(len(rows),len(P)))
        b=np.array([cap for _,cap in rows])
        ub=np.array([capacity(p) for p in P])
        ans=linprog(-np.ones(len(P)),A_ub=M,b_ub=b,bounds=np.column_stack((np.zeros(len(P)),ub)),method='highs')
        assert ans.success
        scale=10**7
        y=np.maximum(0,np.rint(-ans.ineqlin.marginals*scale).astype(np.int64))
        rem=np.maximum(0,scale-M.T@y)
        upper=int(y@b+rem@ub)
        results.append(dict(pivot=t,size=len(P),total=upper,dual={int(i):int(y[i]) for i in np.flatnonzero(y)}))
    print(json.dumps(dict(scale=scale,seconds=round(monotonic()-start,3),tests=results),separators=(',',':')))
if __name__=='__main__':
    main()
