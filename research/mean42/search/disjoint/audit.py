"""Independent set-based checks. No solver or floating point arithmetic."""
import json, sys
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from tickets import points

BASE=Path(__file__).resolve().parents[2]/'results'
if not __debug__:raise RuntimeError('assertions required')

def records(s):
    return [json.loads(x) for x in (BASE/('disjoint-'+s+'.jsonl')).read_text().splitlines()]

def good(A,B,C):
    return A&B!=A&C or A&B!=B&C

def check(rows,k,stable):
    F=list(map(points,rows))
    assert len(set(F))==len(rows) and all(len(r)==k for r in F)
    if stable:assert all(a&b for a,b in combinations(F,2))
    assert all(good(a,b,c) for a,b,c in combinations(F,3))
    # Transpose to point columns and accumulate witnesses for every pair.
    # Given i,j,k the point in two of them may be on any of three pairs.
    cols=[{i for i,a in enumerate(F) if z in a} for z in set.union(set(),*F)]
    assert all(sum(i in t for t in cols)==k for i in range(len(F)))
    W=[set() for _ in F]
    for z,C in enumerate(cols):
        for i in C:W[i].add(z)
    assert len({frozenset(t) for t in W})==len(F)
    assert all((a&b)-c or (b&c)-a or (a&c)-b for a,b,c in combinations(W,3))

def matrix(d):
    S=list(map(points,d['f']))
    v=sorted(set.union(set(),*S))
    assert len(v)==20-sum(map(int,d['name']))
    assert all(len(a&S[i-1])==int(d['name'][i-1]) and not a&S[i-2] for i,a in enumerate(S))
    T=[frozenset(t) for k in range(2,5) for t in combinations(v,k) if set(t) not in S and
       all(good(a,b,set(t)) for a,b in combinations(S,2))]
    assert d['trace_hist']==[sum(len(t)==k for t in T) for k in [2,3,4]]
    assert all(sum(bool(t&s) for s in S)>=3 for t in T)
    caps={2:6,3:2,4:1}
    assert d['raw']==sum(caps[len(t)] for t in T)
    A=[([t],caps[len(t)]) for t in T]
    for k,b in [(1,20),(2,6),(3,2)]:
        for u in combinations(v,k):
            U=set(u)
            A.append(([t for t in T if U<=t],b-sum(U<=r for r in S)))
    for r in S:
        for k,b in [(1,10),(2,3),(3,1)]:
            for u in combinations(sorted(r),k):
                U=set(u)
                A.append(([t for t in T if t&r==U],b-sum(r&a==U for a in S)))
    return S,v,T,A

def dual(d,T,A):
    c=Counter()
    total=0
    for s,a in d['dual'].items():
        assert 0<=int(s)<len(A) and type(a)==int and a>=0
        terms,b=A[int(s)]
        for t in terms:c[t]+=a
        total+=b*a
    assert d['scale']>0 and min(c[t] for t in T)>=d['scale']
    assert total//d['scale']==d['upper']

def primal(rows,T,A):
    C=Counter(map(points,rows))
    assert set(C)<=set(T)
    assert all(sum(C[t] for t in terms)<=b for terms,b in A)

def load_test(S,V,trial):
    B=list(map(points,trial))
    worst=0
    for a in set(B):
        z=Counter()
        for b in B:
            if a!=b and any(a!=s and b!=s and not good(a,b,s) for s in S):
                z.update(b)
        worst=max(worst,max(z.values(),default=0)-6*(4-len(a)))
    return worst

def rejects(f):
    try:f()
    except AssertionError:return
    raise ValueError('corruption accepted')

def main():
    data=json.loads((BASE/'disjoint-prices.json').read_text())
    assert len(data)==len({d['name'] for d in data})==12
    C=records('columns')
    R=records('retry')
    assert len(C)==180
    assert {r['name'] for r in C}=={r['name'] for r in R}=={d['name'] for d in data}
    F=records('walks')
    assert len(F)==36
    for rec in F:
        n,k,stable,fixed,seed,steps=rec['args']
        assert max(rec['rows'])<1<<n and rec['size']==len(rec['rows'])
        check(rec['rows'],k,stable)
    print('All 36 walks pass direct intersections and independent incidence tests')
    print('name  support raw  primal dual  sample excess  best walk   retry counts')
    for d in data:
        S,V,T,A=matrix(d)
        name=d['name']
        check(d['f'],4,False)
        dual(d,T,A)
        primal(d['primal'],T,A)
        assert 64<=len(d['primal'])<=d['upper']
        rejects(lambda:dual(dict(d,dual={}),T,A))
        rejects(lambda:primal(d['primal']+[d['f'][0]],T,A))
        rejects(lambda:check(d['f']+[d['f'][0]],4,False))
        M=load_test(S,V,d['primal'][:64])
        assert M>0
        B=[r for r in F if r['tag']==name]
        assert len(B)==2 and all(r['rows'][:5]==d['f'] for r in B)
        L=[r for r in R if r['name']==name]
        assert [z['step'] for z in L]==list(range(len(L))) and 1<=len(L)<=8
        for z in L:
            if 'extra' in z:
                assert len(z['extra'])==64
                primal(z['extra'],T,A)
                if z['loads']:assert load_test(S,V,z['extra'])>0
                if 'rows' in z.get('columns',{}):check(z['columns']['rows'],4,False)
        print(name,len(V),d['raw'],len(d['primal']),d['upper'],M,max(r['size']for r in B),
              dict(Counter(z['status'] for z in L)))
        col=[r for r in C if r['name']==name]
        assert Counter(r['mode']for r in col)==dict(seed=1,walk=1,capacity=1,plus=12)
        for r in col:
            if r['mode']=='capacity':assert r['T']==d['f']+d['primal'][:64]
            if r['mode'] in ('seed','walk'):assert 'rows' in r
            if 'rows' in r:
                check(r['rows'],4,False)
                assert [points(t)&set(V) for t in r['rows']]==list(map(points,r['T']))
            if r['status']=='literal':
                t=[points(r['T'][i]) for i in r['triple']]
                assert not good(*t) and sum(len(a)==4 for a in t)>=2
    print('Column statuses',sorted(Counter((r['mode'],r['status']) for r in C).items()))
    print('Replay statuses',sorted(Counter(z['status'] for z in R).items()))
    print('Rejections counted per candidate may overlap')
    for key in ['loads','types','triples']:
        print(key,sum(z.get(key,0)>0 for z in R))
    print('Pointed low-peak probes',sorted(Counter((z['d'],z['status']) for z in records('pointed')).items()))
    print('PASS positive and negative controls. No infeasibility inference from solver statuses.')
if __name__=='__main__':main()
