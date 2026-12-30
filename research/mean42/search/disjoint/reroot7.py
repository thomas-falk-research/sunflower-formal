"""Test additional disallowances by re-rooting at newly formed 11113 cycles."""
from functools import cache
from itertools import permutations,combinations
from joint_check import records
from incidence import atoms,seed,sunflower,union
from cascade7 import derive
from joint7 import columns
import json
W=(1,1,1,1,3)
f=seed(W)
excluded={r['pivot'] for r in next(d for d in records('cascade7') if d['name']=='11113')['steps']}
def proj(t,g):return tuple(sorted(sum(1<<i for i,r in enumerate(g) if x&r) for x in atoms(t&union(g))))
def norm(v):return min(v,tuple(sorted(int(format(a,'05b')[::-1],2) for a in v)))
excluded={norm(proj(t,f)) for t in excluded}
low={(1,1,1,1,1),(1,1,1,1,2),(1,1,1,2,2),(1,1,2,1,2)}
@cache
def order5(sig):
 for p in permutations(range(5)):
    if all(sig[p[i]][p[i-1]] and not sig[p[i]][p[i-2]] for i in range(5)):
        s=tuple(sig[p[i]][p[(i+1)%5]] for i in range(5))
        if s in low or s==W:return p,s
 return (),()
def test(g):
 for z in (tuple(g[i] for i in p)+(g[5],g[6]) for p in combinations(range(5),3)):
    m=tuple(tuple(0 if a==b else (a&b).bit_count() for a in z) for b in z)
    p,s=order5(m)
    if p:
        if s in low:return False
        h=tuple(z[i] for i in p)
        for r in g:
            if r not in h and norm(proj(r,h)) in excluded:return False
 return True
@cache
def views(u):
 a=u+(((1<<(4-u.bit_count()))-1)<<13)
 fam=f+(a,)
 V=[]
 for z in combinations(fam,5):
    m=tuple(tuple(0 if a==b else (a&b).bit_count() for a in z) for b in z)
    p,s=order5(m)
    if p and s==W:V.append(tuple(z[i] for i in p))
 return V
@cache
def poss(t,u):
 a=t+(((1<<(4-t.bit_count()))-1)<<13)
 for k in range(min(4-u.bit_count(),4-t.bit_count())+1):
    b=u+(((1<<k)-1)<<13)+(((1<<(4-u.bit_count()-k))-1)<<15)
    if a==b or any(sunflower(r,a,b) for r in f):continue
    if any(norm(proj(b,h)) in excluded for h in views(t)):continue
    # swap private roles
    d=t+(((1<<k)-1)<<13)+(((1<<(4-t.bit_count()-k))-1)<<15)
    if any(norm(proj(d,h)) in excluded for h in views(u)):continue
    if test(f+(a,b)):return k
 return None
def strict(w,g,T):
 bad=[];A={t:[] for t in T};C={t:[] for t in T}
 for i,t in enumerate(T):
    for u in T[i:]:
        k=poss(t,u)
        if k is None:bad.append((t,u));continue
        for a,b in ([(t,u),(u,t)] if t!=u else [(t,u)]):
            if k or t&u:A[a].append(b)
            if k:C[a].append((b,k))
 return bad,A,C
def remaining(w,g):
    return [t for t in columns(w,g) if norm(proj(t,f)) not in excluded]

if __name__=='__main__':
    print(len(excluded),len(remaining(W,f)),flush=True)
    print(json.dumps(derive('11113',5,remaining,strict)))
