"""Explore overlaps after the Coq row ceiling. This is a standalone finite check."""
from ceiling import profiles,build
from itertools import combinations,permutations,product
from collections import Counter
from tickets import catalogue
from functools import cache

pairs=list(combinations(range(4),2))
@cache
def ok_complements(s,present):
    for group in combinations([i for i,t in enumerate(s) if t==10],3):
        if sum(v for v,(i,j) in zip(present,pairs) if i not in group or j not in group)>=2:
            return False
    for group in combinations([i for i,t in enumerate(s) if t>=9],3):
        if sum(s[i]==10 for i in group)<2:continue
        if all(v for v,(i,j) in zip(present,pairs) if i not in group or j not in group):
            return False
    return True
def remaining():
    T=Counter()
    examples={}
    sharp=Counter()
    for z,m,p in profiles(build()):
        h=sum(bool(x) for x in z)
        start=1+h+sum(p)
        if start+28+3*m<51:continue
        K=tuple(1+h-bool(z[i])+sum(t for t,P in zip(p,pairs) if i in P) for i in range(4))
        cap=tuple(10 if i<m else (6 if K[i]>=10 else 7) for i in range(4))
        if start+sum(cap)<51:continue
        q=start+sum(cap)-51
        for loss in product(range(q+1),repeat=4):
            if sum(loss)>q:continue
            s=tuple(a-b for a,b in zip(cap,loss))
            value=start+sum(s)
            hit=ok_complements(s,tuple(t>0 for t in p))
            T[value,m,hit]+=1
            if hit:
                examples[value,m]=z,p,s,K
                sharp[tuple(sorted(s))]+=1
    print('Scores after unmarked size restriction and overlap tests')
    for (a,m,b),count in sorted(T.items()):
        print(a,m,b,count,*([examples[a,m]] if b else []))
    assert max(a for a,m,b in T if b)==51
    print('Remaining singleton sizes at 51',sorted(sharp.items()))
    assert sharp=={(9,9,9,10):40,(9,9,10,10):24}

@cache
def copies(k,start):
    return {tuple(sorted(sum(1<<s[i] for i in b) for b in T)) for T in catalogue if len(T)==k for s in permutations(start)}
def check_pair(X,Y,D):
    return all(x&y!=x&D or x&y!=y&D for x in X for y in Y)
def overlaps():
    for k,l in [(10,10),(10,9)]:
        for j in range(7):
            X=set(range(6))
            Y=set(range(j))|set(range(6,12-j))
            U=copies(k,tuple(sorted(X)))
            V=copies(l,tuple(sorted(Y)))
            assert len(U)==12 and len(V)==(12 if l==10 else 120)
            types={}
            for D in combinations(range(14-j),2):
                g=set(D)
                tag=(len(g&X&Y),len(g&X),len(g&Y))
                if tag in types:continue
                z=sum(1<<i for i in D)
                types[tag]=any(check_pair(a,b,z) for a in U for b in V)
            valid=[x for x in types if types[x]]
            print(k,l,j,len(types),valid)
            if j<=3:assert valid==([(0,0,2)] if j==3 and l==9 else [])
def designs():
    A=[T for T in catalogue if len(T)>=9]
    assert sorted(map(len,A))==[9,10]
    T,U=sorted(A,key=len)
    assert all(set.union(set(),*G)==set(range(6)) for G in (T,U))
    assert any(all(frozenset(p[x] for x in t) in U for t in T) for p in permutations(range(6)))
    assert all(sum(x in t for t in U)==5 for x in range(6))
    assert all(sum(set(p)<=t for t in U)==2 for p in combinations(range(6),2))
    assert all(sum(bool(set(p)&t) for t in T)<=8 for p in combinations(range(6),2))
    print('Verified the two large designs and their pair counts')
if __name__=='__main__':
    designs()
    overlaps()
    remaining()
