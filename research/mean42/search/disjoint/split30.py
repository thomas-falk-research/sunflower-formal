"""Necessary tests for a maximum point of a hypothetical intersecting 30."""
import ast, json
from incidence import *
CAT=ast.literal_eval(next(line for line in (HERE/'../../proof/TripleCensus.v').open()
                          if line.startswith('Definition catalogue')).split(':=')[1].split('%')[0].replace(';',','))
assert len(CAT)==72
def outside(i,j):
    left,right=CAT[i],CAT[j]
    n=union(left).bit_length()
    L=left+[a<<n for a in right]
    cov=lambda F:[sum(v) for r in range(1,4) for v in combinations(atoms(union(F)),r) if all(sum(v)&u for u in F)]
    A,B=cov(left),cov(right)
    return L,[a+(b<<n) for a in A for b in B if a.bit_count()+b.bit_count()<=4]

def screen(i,j):
    L,T=outside(i,j)
    d=len(L)
    rec=dict(i=i,j=j,d=d,need=30-d,raw=sum(map(capacity,T)))
    if rec['raw']<30-d:
        return dict(rec,reason='raw')
    for k in (1,2):
        for v in combinations(atoms(union(L)),k):
            x=sum(v)
            b=(d if k==1 else 6)-sum(x&a==x for a in L)
            if b+sum(capacity(t) for t in T if t&x!=x)<30-d:
                return dict(rec,reason='budget',mask=x)
    m=cp_model.CpModel()
    n={t:m.new_int_var(0,capacity(t),'') for t in T}
    yes={t:m.new_bool_var('') for t in T}
    for t in T:
        m.add(n[t]>=yes[t])
        m.add(n[t]<=capacity(t)*yes[t])
    m.add(sum(n.values())==30-d)
    for k in (1,2,3):
        for v in combinations(atoms(union(L)),k):
            x=sum(v)
            cap={1:d,2:6,3:2}[k]-sum(a&x==x for a in L)
            m.add(sum(n[t] for t in T if x&t==x)<=cap)
    for a,b in combinations(T,2):
        if (a&b and not any(sunflower(a,b,r) for r in L)):continue
        # All completions on one side must meet all on the other, outside.
        if max(a.bit_count(),b.bit_count())==4:
            m.add(yes[a]+yes[b]<=1)
        else:
            if a.bit_count()==3:
                m.add(n[b]<=1 if b.bit_count()==3 else n[b]<=2).only_enforce_if(yes[a])
            if b.bit_count()==3:
                m.add(n[a]<=1 if a.bit_count()==3 else n[a]<=2).only_enforce_if(yes[b])
    s=cp_model.CpSolver()
    s.parameters.num_search_workers=1
    s.parameters.random_seed=69
    s.parameters.max_deterministic_time=0.25
    status=s.solve(m)
    p=[t for t in T for _ in range(s.value(n[t]))] if status in (cp_model.FEASIBLE,cp_model.OPTIMAL) else []
    return dict(rec,reason=s.status_name(status),primal=p)

if __name__=='__main__':
    for i in range(1,72):
        for j in range(i,72):
            if 11<=len(CAT[i])+len(CAT[j])<=16:
                print(json.dumps(screen(i,j)),flush=True)
