"""Search symmetric count vectors, then drop one row and check the remaining 64."""
import json
from itertools import combinations
from ortools.sat.python import cp_model
from joint7 import seed, columns, domains, capacity, limits, atoms
from joint_check import witness,points
def go(k):
    w=(1,)*5
    f=seed(w)
    T=[t for t in columns(w,f) if t.bit_count()<=k]
    bad,A,C=domains(w,f,T)
    def shift(t):
        return ((t&15)<<1)+((t>>4)&1)+((t&((1<<13)-32))<<2)+((t>>13)<<5)
    assert list(map(shift,f))==list(f[1:]+f[:1])
    key={}
    for t in T:
        if t in key:continue
        m=t
        for i in range(5):
            assert m in T
            key[m]=t;m=shift(m)
        assert m==t
    model=cp_model.CpModel()
    X={t:model.new_int_var(0,capacity(t),'') for t in T if t==key[t]}
    x={t:X[key[t]] for t in T}
    p={t:model.new_bool_var('') for t in X}
    for t in X:
        model.add(x[t]<=capacity(t)*p[t]);model.add(x[t]>=p[t])
    for L,n in limits(f,T):model.add(sum(x[t] for t in L)<=n)
    r=f[0]
    model.add_linear_constraint(sum(x[t] for t in T if t&r),33,47)
    for l in (3,4):
        for q in combinations(atoms(r),l):
            a=sum(q);model.add(sum((a&t).bit_count()*x[t] for t in T)<=18*l+4-sum((a&g).bit_count() for g in f))
    P=set()
    for t,u in bad:
        i,j=sorted([key[t],key[u]])
        if t==u:model.add(x[t]<=1)
        elif i==j:model.add(x[t]==0)
        else:P.add((i,j))
    for i,j in P:model.add_at_most_one(p[i],p[j])
    for t in X:
        count=sum(bool(g&t) for g in f)
        meet=sum(x[u] for u in A[t])+count+(t not in A[t])
        model.add(meet<=50).only_enforce_if(p[t])
        if C[t]:model.add(sum(z*(x[u]-int(u==t)) for u,z in C[t])<=19*(4-t.bit_count())).only_enforce_if(p[t])
    model.add(sum(X.values())==13)
    s=cp_model.CpSolver()
    s.parameters.num_search_workers=1
    s.parameters.random_seed=69
    s.parameters.max_deterministic_time=4
    status=s.solve(model)
    if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        L=[t for t in T for _ in range(s.value(x[t]))]
        witness('11111',list(map(points,L[:-1])))
        print(json.dumps(dict(name="11111",max_width=k,pool=len(T),orbits=len(X),status=s.status_name(status),sample=L[:-1]),separators=(",",":")),flush=True)
    else:
        raise RuntimeError(s.status_name(status))

if __name__=='__main__':
    go(3)
    go(4)
