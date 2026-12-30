"""Independent literal pricing with a fully named sixth row."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
from functools import cache
from mincheck import BASE, records, generate, points, good, rejects
import json

if not __debug__:
    raise RuntimeError('assertions required')
F,T=generate('11113')
record=next(d for d in records('cascade7') if d['name']=='11113')
live=set(T)-{points(r['pivot']) for r in record['steps']}

@cache
def low(a,b,k):
    # Given all overlaps with the old seeds and the overlap of the two
    # new rows, test every choice of three retained seeds. In the resulting
    # intersection graph all five vertices have to have degree two.
    for i,j,l in combinations(range(5),3):
        old=(i,j,l)
        if sum(a[u]>0 for u in old)+(k>0)!=2:continue
        if sum(b[u]>0 for u in old)+(k>0)!=2:continue
        widths=[a[u] for u in old]+[b[u] for u in old]+[k]
        if not all(sum(bool(F[u]&F[v]) for v in old if v!=u)+(a[u]>0)+(b[u]>0)==2 for u in old):
            continue
        widths.extend(len(F[x]&F[y]) for x,y in combinations(old,2))
        # At sum <= 7 the only extremal width pattern with sum 7
        # not earlier than 11113 has four ones and a three.
        if sum(widths)<7 or (sum(widths)==7 and 3 not in widths):return True
    return False

def offers(G):
    V=sorted(set().union(*G))
    for k,b in [(1,20),(2,6),(3,2)]:
        for p in combinations(V,k):
            q=frozenset(p)
            yield b-sum(q<=r for r in G),lambda t,q=q:int(q<=t)
    for r in G:
        for k,b in [(1,10),(2,3),(3,1)]:
            for p in combinations(sorted(r),k):
                q=frozenset(p)
                yield b-sum(q==r&s for s in G),lambda t,q=q,r=r:int(q==t&r)
    for r in G:
        yield 50-sum(bool(r&s) for s in G),lambda t,r=r:int(bool(t&r))
        for k in (3,4):
            for p in combinations(sorted(r),k):
                q=frozenset(p)
                yield 18*k+4-sum(len(q&s) for s in G),lambda t,q=q:len(t&q)

def check(r,scale,pool):
    p=points(r['pivot'])
    assert p in live
    X=range(13,17-len(p))
    a=p|frozenset(X)
    assert len(a)==4
    B=F+(a,)
    A=tuple(len(a&g) for g in F)
    L=list(offers(B))
    prices=[]
    spent=0
    for i,v in r['dual'].items():
        assert type(v)==int and v>0 and 0<=int(i)<len(L)
        limit,charge=L[int(i)]
        assert limit>=0
        spent+=limit*v
        prices.append((v,charge))
    n=0
    for t in pool:
        sig=tuple(len(t&g) for g in F)
        for k in range(1+min(4-len(t),len(X))):
            for q in combinations(X,k):
                u=t|frozenset(q)
                if u==a or any(not good(g,a,u) for g in F):continue
                if low(A,sig,len(a&u)):continue
                n+=1
                deficit=scale-sum(v*charge(u) for v,charge in prices)
                spent+=max(0,deficit)*{2:6,3:2,4:1}[len(u)]
    assert n==r['size'] and spent==r['total']
    return 6+Fraction(spent,scale)

def batch(path,pool):
    d=json.loads((BASE/path).read_text())
    tests=d['tests']
    scale=d['scale']
    assert type(scale)==int and scale>0 and len(tests)==len(pool)
    assert {points(r['pivot']) for r in tests}==pool
    ct=Counter()
    cuts=[]
    for r in tests:
        z=check(r,scale,pool)
        ct[int(z)]+=1
        if z<69:
            rejects(lambda:check(dict(r,total=r['total']-1),scale,pool))
            rejects(lambda:check(dict(r,dual={}),scale,pool))
            cuts.append((sorted(points(r['pivot'])),str(z)))
    print('Fully named probes',len(tests),'integer floors',sorted(ct.items()))
    print('Checked integer prices below 69',cuts)
    if cuts:print('PASS modified totals and empty prices rejected on every cut')
    return {frozenset(t) for t,_ in cuts}

if __name__=='__main__':
    assert len(live)==687
    gone=batch('disjoint-lift13.json',live)
    assert gone=={frozenset(p) for p in [(0,1,9),(0,1,10),(2,3,9),(2,3,10)]}
    assert not batch('disjoint-lift13-next.json',live-gone)
