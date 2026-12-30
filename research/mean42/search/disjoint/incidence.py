"""Necessary projections at a pentagon, with exact integer witness validation."""

from itertools import combinations, product
from pathlib import Path
from functools import reduce
import json, operator, sys
from ortools.sat.python import cp_model
HERE=Path(__file__).resolve().parent
union=lambda f: reduce(operator.or_,f,0)
def atoms(mask):
    while mask:
        x=mask&-mask
        yield x
        mask-=x

def canon(w):
    return min(v[i:]+v[:i] for v in (w,w[::-1]) for i in range(5))

def seed(w):
    f=[0]*5
    n=0
    for i,d in enumerate(w):
        for _ in range(d):
            f[i]|=1<<n
            f[(i+1)%5]|=1<<n
            n+=1
    for i in range(5):
        while f[i].bit_count()<4:
            f[i]|=1<<n
            n+=1
    return tuple(f)

def sunflower(a,b,c):
    return a&b==a&c==b&c

def extend(f):
    return [t for d in [2,3,4] for v in combinations(atoms(union(f)),d)
            if (t:=sum(v)) not in f and not any(sunflower(a,b,t) for a,b in combinations(f,2))]

def replacement(f,t):
    for i in range(5):
        if not t&f[(i+2)%5] and not t&f[(i+3)%5]:
            g=list(f)
            g[i]=t
            return canon(tuple((r&g[j-1]).bit_count() for j,r in enumerate(g)))
    return None

def choices():
    return sorted({canon(w) for w in product([1,2,3],repeat=5)
                   if all(w[i]+w[i-1]<=4 for i in range(5))},key=lambda w:(sum(w),w))

def capacity(t):
    return {2:6,3:2,4:1}[t.bit_count()]

def limits(f,T):
    # The bound 3 on an exact pair inside one row differs from codegree 6.
    for d,b in [(1,20),(2,6),(3,2)]:
        for X in combinations(atoms(union(f)),d):
            x=sum(X)
            yield [t for t in T if t&x==x], b-sum(r&x==x for r in f)
    for r in f:
        for d,b in [(1,10),(2,3),(3,1)]:
            for X in combinations(atoms(r),d):
                x=sum(X)
                yield [t for t in T if t&r==x], b-sum(a&r==x for a in f)

def projection(f,T):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    # Only as a discovery tool. Integer-rounded dual upper bounds replay below.
    mat=[([t],capacity(t)) for t in T]+list(limits(f,T))
    col={t:i for i,t in enumerate(T)}
    ids=[(i,col[t]) for i,(row,_) in enumerate(mat) for t in row]
    A=csr_matrix(([1]*len(ids),tuple(zip(*ids))),shape=(len(mat),len(T)))
    B=[b for _,b in mat]
    ans=linprog([-1]*len(T),A_ub=A,b_ub=B,method='highs')
    assert ans.success
    scale=10**7
    prices=[max(0,round(-a*scale)) for a in ans.ineqlin.marginals]
    deficits=scale-A.T@np.array(prices,dtype=np.int64)
    for i,z in enumerate(deficits):
        prices[i]+=max(0,int(z))
    dual={i:p for i,p in enumerate(prices) if p}
    upper=sum(p*B[i] for i,p in dual.items())//scale
    m=cp_model.CpModel()
    x={t:m.new_int_var(0,capacity(t),'') for t in T}
    for row,b in mat[len(T):]:
        m.add(sum(x[t] for t in row)<=b)
    m.maximize(sum(x.values()))
    s=cp_model.CpSolver()
    s.parameters.num_search_workers=1
    s.parameters.random_seed=69
    s.parameters.max_deterministic_time=1
    s.parameters.linearization_level=2
    s.parameters.symmetry_level=0
    status=s.solve(m)
    p=[t for t in T for _ in range(s.value(x[t]))] if status in (cp_model.OPTIMAL,cp_model.FEASIBLE) else []
    assert all(sum(p.count(t) for t in row)<=b for row,b in mat)
    return dict(scale=scale,dual=dual,upper=upper,primal=p,status=s.status_name(status))

def dump():
    import scipy,ortools
    print(sys.version.split()[0],scipy.__version__,ortools.__version__)
    for w in choices():
        f=seed(w)
        T=extend(f)
        name=''.join(map(str,w))
        info=projection(f,T)
        info.update(name=name,f=f,trace_hist=[sum(t.bit_count()==i for t in T) for i in [2,3,4]],
                    **{'raw':sum(map(capacity,T))})
        print(name,info['trace_hist'],info['raw'],len(info['primal']),info['upper'],info['status'],flush=True)
        yield info

if __name__=='__main__':
    Path(sys.argv[1]).write_text(json.dumps(list(dump()),separators=(',',':'))+'\n')
