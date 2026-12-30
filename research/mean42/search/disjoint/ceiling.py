"""Rebuild admissible local profiles from ordinary triple sets."""
from collections import Counter,defaultdict
from itertools import permutations,combinations,product
from tickets import catalogue
def pattern(z):
    first={}
    return tuple(first.setdefault(x,len(first)+1) if x is not None else 0 for x in z)
def build():
    views=defaultdict(set)
    for G in catalogue:
        for a in G:
            for P in permutations(sorted(a)):
                v=[]
                r=[]
                for x in P:
                    L=[t-a for t in G if t&a==a-{x}]
                    assert len(L)<=1
                    v.append(L[0] if L else None)
                    r.append(sum(t&a=={x} for t in G))
                views[pattern(v)].add(tuple(r))
    return views
def profiles(views):
    pairs=list(combinations(range(4),2))
    incident=[[j for j,p in enumerate(pairs) if i in p] for i in range(4)]
    labels=sorted({pattern(z) for z in product((None,1,2,3,4),repeat=4)})
    assert len(labels)==52
    for z in labels:
        for m in range(5):
            tables=[views[pattern([z[j] or None for j in range(4) if j!=i])] for i in range(m)]
            limits=[]
            for i,j in pairs:
                ext={z[v] for u,v in [(i,j),(j,i)] if u<m and z[v]}
                cap=3
                for a in ext:
                    cap=min(cap,2-sum(z[t]==a for t in range(4) if t not in (i,j)))
                if len(ext)==2:cap=min(1,cap)
                limits.append(cap)
            for p in product(*(range(c+1) for c in limits)):
                if all(tuple(p[j] for j in incident[i]) in V for i,V in enumerate(tables)):
                    yield z,m,p
def run():
    views=build()
    T=Counter()
    witness={}
    for z,m,p in profiles(views):
        h=sum(bool(x) for x in z)
        bound=1+sum(p)+h+28+3*m
        T[m,bound]+=1
        witness[m,bound]=z,p
    print('52 label patterns and 5 mark counts over 4096 candidate pair vectors')
    print('Projected signatures',sum(map(len,views.values())))
    maxima=[]
    for m in range(5):
        L=max(b for i,b in T if i==m)
        maxima.append(L)
        print('marks',m,'accepted',sum(T[i,b] for i,b in T if i==m),
              'maximum',L,'ties',T[m,L],'sample',witness[m,L])
    assert maxima==[51,51,52,52,54] and T[4,54]>0
    print('PASS ceiling 54. Ceiling 53 fails in the local relaxation.')
if __name__=='__main__':run()
