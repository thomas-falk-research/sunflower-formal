"""Verify extremal-cycle bounds using literal sets and integer arithmetic."""
from audit import BASE,points,good,records,rejects
from functools import cache
from itertools import combinations,permutations,product
from fractions import Fraction
import json
if not __debug__:raise RuntimeError('assertions required')

def shape(rows):
    W=[[len(a&b) if a!=b else 0 for b in rows] for a in rows]
    if any(sum(bool(u) for u in v)!=2 for v in W):return None
    # Try all labelled cycles instead of detecting a specific replaced position.
    p=min(v for P in permutations(range(5))
          if all(v:=tuple(W[P[i-1]][P[i]] for i in range(5))))
    return ''.join(map(str,p))

def score(name):
    return sum(map(int,name)),-int(name)

@cache
def generate(name):
    G=tuple(points(v) for v in seeds[name])
    assert shape(G)==name and len(set(G))==5
    V=sorted(set.union(set(),*G))
    assert V==list(range(20-sum(map(int,name))))
    T=[]
    for k in range(2,5):
        for p in combinations(V,k):
            t=frozenset(p)
            if t in G or any(not good(a,b,t) for a,b in combinations(G,2)):continue
            if any((q:=shape(four+(t,))) and score(q)<score(name) for four in combinations(G,4)):continue
            T.append(t)
    return G,tuple(T)

def verify(G,C,b,e,pivot=None,hand=False):
    assert type(e['scale'])==int and e['scale']>0
    assert e['pivot']==(0 if pivot is None else sum(1<<x for x in pivot))
    if pivot is None:
        T=C
    else:
        assert pivot in C
        n=len(set.union(set(),*G))
        X=set(range(n,n+4-len(pivot)))
        u=pivot|X
        assert len(u)==4 and u not in G
        T=[]
        for a in C:
            for bits in product((0,1),repeat=len(X)):
                v=a|frozenset(x for x,h in zip(sorted(X,reverse=True),bits) if h)
                if v!=u and len(v)<=4 and all(good(r,u,v) for r in G): T.append(v)
        G=G+(u,)
    assert e['size']==len(T)==len(set(T))
    V=sorted(set.union(set(),*G))
    Y={int(i):v for i,v in e['dual'].items()}
    assert all(type(v)==int and v>0 for v in Y.values())
    used=0
    pay=[0]*len(T)
    idx=0
    def offer(limit,f):
        nonlocal used,idx
        v=Y.pop(idx,0)
        idx+=1
        if not v:return
        assert limit>=0
        used+=v*limit
        for i,t in enumerate(T):
            pay[i]+=v*f(t)
    for t in T:offer({2:6,3:2,4:1}[len(t)],lambda x:x==t)
    for k,m in enumerate((b,6,2),1):
        for p in combinations(V,k):
            P=frozenset(p)
            offer(m-sum(P<=r for r in G),lambda x:P<=x)
    for r in G:
        for k,m in enumerate((10,3,1),1):
            for p in combinations(sorted(r),k):
                P=frozenset(p)
                offer(m-sum(P==r&g for g in G),lambda x:P==r&x)
    if b==20:
        for r in G:
            for k in (3,4):
                for p in combinations(sorted(r),k):
                    P=frozenset(p)
                    offer(18*k+4-sum(len(P&g) for g in G),lambda x:len(P&x))
    for r in G:offer((hand if hand else {16:51,17:53,20:54}[b])-sum(bool(r&g) for g in G),lambda x:bool(r&x))
    assert not Y and min(pay)>=e['scale'] and used==e['total']
    assert e['upper']==len(G)+used//e['scale']
    return len(G)+Fraction(used,e['scale'])

seeds={d['name']:d['f'] for d in json.loads((BASE/'disjoint-prices.json').read_text())}

def batch(key,domain,hand=False):
    A=records(key)
    assert len(A)==len(domain) and {(x['cap'],x['name']) for x in A}==set(domain)
    print('cap  seed   pool   initial     cuts   final     bound for target-69 test')
    for r in A:
        b,name=r['cap'],r['name']
        G,L=generate(name)
        C=list(L)
        assert len(r['steps'])<=r['attempts']<=2*len(L)
        first=verify(G,C,b,r['initial'],hand=hand)
        rejects(lambda:verify(G,C,b,dict(r['initial'],dual={}),hand=hand))
        for e in r['steps']:
            t=points(e['pivot'])
            assert verify(G,C,b,e,t)<69
            rejects(lambda:verify(G,C,b,dict(e,total=e['total']-1),t))
            C.remove(t)
        z=verify(G,C,b,r['final'],hand=hand)
        if r['steps']:
            assert not hand
            rejects(lambda:verify(G,list(L),b,r['final']))
        print(f'{b:2}   {name}  {len(L):4}  {str(first):>9}    {len(r["steps"]):3} {str(z):>9}      {int(z):2}  '+('below' if z<69 else 'open'))
    print('PASS all integer prices, order of deletion, zero dual, altered total and omitted deletion controls')
def main():
    print('First price tests and 11113 with additional rows')
    batch('extremal',list(product((16,17,20),seeds)))
    print('Extra passes for the remaining cap-16 seeds')
    batch('pivots',[(16,x) for x in ('11111','11112','11212')])
    print('Separate conditional test using the hand ceiling of 51')
    batch('hand51',[(20,x) for x in seeds],51)
    print('Separate conditional test using the hand ceiling of 50')
    batch('hand50',[(20,x) for x in seeds],50)
if __name__=='__main__':main()
