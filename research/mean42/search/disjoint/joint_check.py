"""Exact replay over ordinary sets, independent of the search and LP engines."""
from collections import Counter
from itertools import combinations
from functools import cache
from fractions import Fraction
from mincheck import generate, shape, score, points, good, rejects, records

if not __debug__:
    raise RuntimeError("assertions required")

cases = {'11111','11112','11113','11122','11212','11222','12122'}

@cache
def possible(name,t,u):
    F,_=generate(name)
    # Two exterior sets have a single isomorphism invariant once their
    # sizes are fixed. Try every intersection size using fresh labels.
    a=t | frozenset(range(20,24-len(t)))
    for k in range(1+min(4-len(t),4-len(u))):
        b=u | frozenset(range(20,20+k)) | frozenset(range(30,34-len(u)-k))
        assert len(a)==len(b)==4 and len((a&b)-(t&u))==k
        if a==b or not all(good(r,a,b) for r in F):continue
        if any((s:=shape(triple+(a,b))) and score(s)<score(name) for triple in combinations(F,3)):continue
        return k
    return None

def capacities(G,U):
    V=sorted(set().union(*G))
    for k,b in [(1,20),(2,6),(3,2)]:
        for P in combinations(V,k):
            Q=frozenset(P)
            yield b-sum(Q<=r for r in G),lambda t,Q=Q:int(Q<=t)
    for r in G:
        for k,b in [(1,10),(2,3),(3,1)]:
            for P in combinations(sorted(r),k):
                Q=frozenset(P)
                yield b-sum(Q==r&s for s in G),lambda t,Q=Q,r=r:int(Q==r&t)
    for r in G:
        yield 50-sum(bool(r&s) for s in G),lambda t,r=r:int(bool(r&t))
    for r in G:
        for k in (3,4):
            for P in combinations(sorted(r),k):
                Q=frozenset(P)
                yield 18*k+4-sum(len(Q&s) for s in G),lambda t,Q=Q:len(Q&t)
    if U:
        yield 49-sum(bool(r&U) for r in G),None
        yield 19*(4-len(U)),None

def check_price(name,live,d,pivot=frozenset()):
    G,_=generate(name)
    assert points(d['pivot'])==pivot and (not pivot or pivot in live)
    scale=d['scale']
    assert type(scale)==int and scale>0
    C=list(capacities(G,pivot))
    Y={int(i):v for i,v in d['dual'].items()}
    assert len(Y)==len(d['dual']) and all(0<=i<len(C) and type(v)==int and v>0 for i,v in Y.items())
    used=0
    for i,v in Y.items():
        limit,func=C[i]
        if pivot and func:limit-=func(pivot)
        assert limit>=0
        used+=v*limit
    for t in live:
        h=possible(name,pivot,t) if pivot else 0
        if h is None:continue
        coeff=[int(bool(t&pivot) or h>0),h]
        cost=sum(v*(C[i][1](t) if C[i][1] else coeff[i-len(C)]) for i,v in Y.items())
        cap={2:6,3:2,4:1}[len(t)]-int(t==pivot)
        used+=max(0,scale-cost)*cap
    assert used==d['total'] and d['upper']==5+bool(pivot)+used//scale
    return 5+bool(pivot)+Fraction(used,scale)

def prices(book):
    assert len(book)==7 and {d['name'] for d in book}==cases
    for d in book:
        name=d['name']
        G,L=generate(name)
        live=set(L)
        first=check_price(name,live,d['initial'])
        for r in d['steps']:
            t=points(r['pivot'])
            assert check_price(name,live,r,t)<69
            rejects(lambda:check_price(name,live,dict(r,total=r['total']+1),t))
            live.remove(t)
        if name=='11113':
            A,B,C,D,E=G
            assert {q for q in live|set(G) if q.isdisjoint(B|C)}=={E}
            assert {q for q in live|set(G) if q.isdisjoint(C|D)}=={A}
            assert all(q&A=={0} for q in live|set(G) if q.isdisjoint(D|E))
            assert all(q&E=={3} for q in live|set(G) if q.isdisjoint(A|B))
            print('PASS adjacent-pair restrictions on 11113 after',len(d['steps']),'cuts')
        end=check_price(name,live,d['final'])
        rejects(lambda:check_price(name,live,dict(d['final'],dual={})))
        if end<69:
            rejects(lambda:check_price(name,set(L),d['final']))
        print(name,len(L),str(first),len(d['steps']),str(end),'below' if end<69 else 'open',flush=True)

def witness(name,L):
    G,T=generate(name)
    assert len(L)==64 and set(L)<=set(T)
    for t,c in Counter(L).items():
        assert c<={2:6,3:2,4:1}[len(t)]
    for b,q in capacities(G,None):
        assert sum(q(u) for u in L)<=b
    for r in G:assert sum(not (r&t) for t in L+list(G))<=34
    for i,t in enumerate(L):
        hits=1+sum(bool(t&r) for r in G)
        extra=0
        for j,u in enumerate(L):
            if i==j:continue
            h=possible(name,t,u)
            assert h is not None
            hits+=int(bool(t&u) or h>0)
            extra+=h
        assert hits<=50 and extra<=19*(4-len(t))

def samples(book):
    assert len(book)==7 and {d['name'] for d in book}==cases
    for d in book:
        name=d['name']
        assert len(generate(name)[1])==d['pool']
        if d['sample']:
            L=[points(x) for x in d['sample']]
            witness(name,L)
            rejects(lambda:witness(name,[L[0]]*64))
            print(name,'relaxed witness checked and repeated-row mutation rejected')
        else:
            print(name,'no witness supplied, no deduction from solver status')

if __name__=='__main__':
    prices(records('cascade7'))
    samples(records('joint7'))
