"""Discovery only. Finish each LP step with a componentwise integer cover."""
from joint7 import columns, domains, seed, atoms, union, limits, capacity, combinations
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
import json,sys
import numpy as np
import time

def derive(name,passes=2,make_columns=columns,make_domains=domains):
    start=time.monotonic()
    w=tuple(map(int,name))
    f=seed(w)
    T=make_columns(w,f)
    conflicts,A,C=make_domains(w,f,T)
    bad={t:set() for t in T}
    for t,u in conflicts:
        bad[t].add(u)
        bad[u].add(t)
    n=len(T)
    cols={t:i for i,t in enumerate(T)}
    b=[]
    a=[]
    for r,k in limits(f,T):
        b.append(k)
        s=set(r)
        a.append([int(t in s) for t in T])
    for r in f:
        a.append([int(bool(r&t)) for t in T])
        b.append(47)
    for r in f:
        for k in (3,4):
            for P in combinations(atoms(r),k):
                p=sum(P)
                a.append([(t&p).bit_count() for t in T])
                b.append(18*k+4-sum((p&g).bit_count() for g in f))
    a=csr_matrix(a)
    b=np.array(b)
    live=set(T)
    cap=np.array([capacity(t) for t in T])
    def solve(t):
        offset=5+bool(t)
        d=cap.copy()
        if t:
            bm=b-a[:,[cols[t]]].toarray().ravel()
            d[cols[t]]-=1
            for u in bad[t]:d[cols[u]]=0
            mat=vstack([a,csr_matrix(([1]*len(A[t]),([0]*len(A[t]),[cols[u] for u in A[t]])),shape=(1,n)),
                          csr_matrix(([v for u,v in C[t]],([0]*len(C[t]),[cols[u] for u,v in C[t]])),shape=(1,n))],format='csr')
            bm=np.append(bm,[49-sum(bool(r&t) for r in f),19*(4-t.bit_count())])
        else:
            mat,bm=a,b
        I=np.where(d>0)[0]
        r=linprog(-np.ones(len(I)),A_ub=mat[:,I],b_ub=bm,bounds=np.column_stack((np.zeros(len(I)),d[I])),method='highs')
        assert r.success
        if t and -r.fun>63-1e-8:return None
        Y={i:Fraction(float(-v)).limit_denominator(10000) for i,v in enumerate(r.ineqlin.marginals) if v<0}
        scale=lcm(*(v.denominator for v in Y.values()))
        if scale>10**10:scale=10**8
        y={i:round(v*scale) for i,v in Y.items() if round(v*scale)>0}
        vec=np.zeros(len(bm),dtype=np.int64)
        for i,v in y.items():vec[i]=v
        residual=np.maximum(scale-mat.T@vec,0)
        total=int(bm@vec+d@residual)
        return dict(pivot=t,scale=scale,dual=y,total=total,upper=offset+total//scale)
    steps=[]
    trials=0
    bound=solve(0)
    first=bound
    for j in range(passes):
        count=len(steps)
        for t in sorted(live,key=lambda t:(-len(bad[t]&live),t)):
            trials+=1
            res=solve(t)
            if res and res['upper']<69:
                steps.append(res)
                live.remove(t)
                cap[cols[t]]=0
                bound=solve(0)
                if bound['upper']<69:break
        print(name,'pass',j+1,'steps',len(steps),'checked',trials,'bound',bound['upper'],file=sys.stderr,flush=True)
        if bound['upper']<69 or count==len(steps):break
    return dict(name=name,initial=first,steps=steps,final=bound,tests=trials,seconds=round(time.monotonic()-start,3))
if __name__=='__main__':
    for name in sys.argv[1:]:
        print(json.dumps(derive(name),separators=(',',':')),flush=True)
