"""Search the two-row projection of an extremal cycle with CP-SAT."""
from itertools import combinations
from functools import cache
from incidence import seed, extend, replacement, limits, capacity, atoms, union, canon
from ortools.sat.python import cp_model
import ortools
import json
import sys
import time

types = ('11111','11112','11113','11122','11212','11222','12122')

def order(w):
    return sum(w), tuple(-i for i in w)

def columns(w, f):
    return [t for t in extend(f) if not (v:=replacement(f,t)) or order(v)>=order(w)]

@cache
def compatible(w, a, b, width):
    # All five-cycles using both new rows and three old ones.
    for i,j,k in combinations(range(5),3):
        p = [i,j,k,5,6]
        def at(x,y):
            if y==6:
                return width if x==5 else b[x]
            if y==5:
                return a[x]
            return w[x] if y==x+1 else w[y] if x==0 and y==4 else 0
        g = {i:[] for i in p}
        for x,y in combinations(p,2):
            if v:=at(x,y):
                g[x].append((y,v))
                g[y].append((x,v))
        if all(len(m)==2 for m in g.values()):
            v=[]
            x,z=i,None
            for _ in range(5):
                y,h=next((j,d) for j,d in g[x] if j!=z)
                v.append(h)
                z,x=x,y
            if order(canon(tuple(v)))<order(w):
                return False
    return True

def domains(w,f,T):
    sig={t:tuple((t&r).bit_count() for r in f) for t in T}
    A={t:[] for t in T}
    bad=[]
    charged={t:[] for t in T}
    for i,t in enumerate(T):
        for u in T[i:]:
            c=t&u
            start=int(any(t&r==u&r==c for r in f))
            stop=min(4-t.bit_count(),4-u.bit_count(),3-c.bit_count())
            n=next((z for z in range(start,stop+1) if
                    compatible(w,sig[t],sig[u],c.bit_count()+z)),None)
            if n is None:
                bad.append((t,u))
            else:
                for x,y in [(t,u),(u,t)] if t!=u else [(t,u)]:
                    if c or n:A[x].append(y)
                    if n:charged[x].append((y,n))
    return bad,A,charged

def run(name,seconds=8,short=False):
    start=time.monotonic()
    w=tuple(map(int,name))
    f=seed(w)
    T=[t for t in columns(w,f) if not short or t.bit_count()<=3]
    bad,A,C=domains(w,f,T)
    model=cp_model.CpModel()
    x={t:model.new_int_var(0,capacity(t),'') for t in T}
    p={t:model.new_bool_var('') for t in T}
    model.add(sum(x.values())==64)
    for t in T:
        model.add(x[t]<=capacity(t)*p[t])
        model.add(x[t]>=p[t])
    for L,n in limits(f,T):
        model.add(sum(x[t] for t in L)<=n)
    for r in f:
        expr=sum(x[t] for t in T if t&r)
        model.add_linear_constraint(expr,32,47)
        for k in (3,4):
            for P in combinations(atoms(r),k):
                a=sum(P)
                model.add(sum((a&t).bit_count()*x[t] for t in T)<=18*k+4-sum((a&g).bit_count() for g in f))
    for t,u in bad:
        if t==u:model.add(x[t]<=1)
        else:model.add_at_most_one(p[t],p[u])
    for t in T:
        count=sum(bool(g&t) for g in f)
        meet=sum(x[u] for u in A[t])+count
        if t not in A[t]:meet+=1
        model.add(meet<=50).only_enforce_if(p[t])
        # Every private label can appear in at most 19 further rows.
        if C[t]:
            model.add(sum(z*(x[u]-int(u==t)) for u,z in C[t])<=19*(4-t.bit_count())).only_enforce_if(p[t])
    s=cp_model.CpSolver()
    s.parameters.num_search_workers=1
    s.parameters.random_seed=69
    s.parameters.max_deterministic_time=seconds
    s.parameters.linearization_level=2
    s.parameters.symmetry_level=0
    s.parameters.cp_model_presolve=short
    status=s.solve(model)
    m=[t for t in T for _ in range(s.value(x[t]))] if status in (cp_model.FEASIBLE,cp_model.OPTIMAL) else []
    return dict(name=name,version=ortools.__version__,pool=len(T),conflicts=len(bad),
                need_extra=sum(len(a) for a in C.values()),limit=seconds,status=s.status_name(status),
                branches=s.num_branches,seconds=round(time.monotonic()-start,3),sample=m)

if __name__=='__main__':
    short='--short' in sys.argv
    for name in [n for n in sys.argv[1:] if n!='--short'] or types:
        print(json.dumps(run(name,3 if short else 8,short),separators=(',',':')),flush=True)
