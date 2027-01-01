"""Exploratory integer tests only. No unrestricted graph classification.

First replay the external frame bound. Then consider the special case in
which every row hits three frame positions. Between classes joined in the
template, non-representative rows may meet, consuming a missing edge.
"""
from collections import Counter
from functools import lru_cache
from w77 import I, N, orbit, slopes, paths, parts
from five77 import both


def frame_bound():
    total=survive=peak=0
    for level in range(16):
        for s in slopes(level,8):
            if s!=min(orbit(s)):
                continue
            count=len(orbit(s))
            total+=count
            loss=sum(s[i]*(level-s[i-1]-s[i]-s[(i+1)%8]) for i in I)
            bound=105+12*level-loss
            peak=max(bound,peak)
            if bound>=155:
                survive+=count
    assert (total,survive,peak)==(438834,362547,273)
    print('Frame expression at threshold 155, total, surviving, maximum',total,survive,peak)


@lru_cache(None)
def price(pp,bb):
    # pp and bb contain (class size, spare degree) pairs. Keep a
    # representative even when omitting the other rows in its class.
    b=sum(w for w,s in bb)
    best=0
    for l in {s for w,s in pp}:
        p=sum(w if s<=l else 1 for w,s in pp)
        if p<11:
            continue
        value=p-10
        for k in range(8):
            if 11+3*k<=p:
                cap=10
            elif 11+2*k<=p and 4*k<p:
                cap=max(10,3*l)
            elif 11+k<=p and 3*k<p:
                cap=max(10,10+2*l,4*l)
            else:
                break
            if sum(w if s<=k else 1 for w,s in bb)>cap:
                return 999
            value+=max(0,b-max(11,cap))
        best=max(best,value)
    assert best>=both(sum(w for w,s in pp),b,max(s for w,s in pp),max(s for w,s in bb))
    return best


def packed(demands,budget):
    # A set of edge-disjoint requirements costs the sum of their prices.
    if not demands:
        return budget>=0
    edges,amount=demands[0]
    if amount>budget:
        return False
    rest=[(e,a) for e,a in demands[1:] if not edges & e]
    return packed(rest,budget-amount) and packed(demands[1:],budget)


def classify(w,s,budget):
    size={t:sum(w[i] for i in t) for t in parts}
    assert max(size.values())<=34
    def option(p,b):
        def profile(t):
            return tuple(sorted((w[i],s[i]) for i in t))
        c=price(profile(p),profile(b))
        if c>budget or any(sum((w[i]-1)*s[i] for i in group)<c for group in (p,b)):
            return None
        return frozenset(tuple(sorted((i,j))) for i in p for j in b),c
    demands={}
    for p,a,b,q in paths:
        if min(size[p],size[a],size[b],size[q])<11:
            continue
        left,right=option(p,b),option(q,a)
        if left is None and right is None:
            return 'path'
        if left is None or right is None:
            e,c=left or right
        else:
            e,c=left[0]|right[0],min(left[1],right[1])
        demands[e]=max(demands.get(e,0),c)
    if not packed(sorted(demands.items(),key=lambda x:-x[1]),budget):
        return 'packing'
    return 'unresolved'


def missing_edges():
    counts=Counter()
    for s in slopes(15,8):
        if s!=min(orbit(s)):
            continue
        w=tuple(4+s[i-1]+s[i]+s[(i+1)%8] for i in I)
        assert all(sum(w[j] for j in N[i])==27+s[i] for i in I)
        extra=sum(x*y for x,y in zip(w,s))
        assert extra%2==1
        if extra>=155:
            counts[classify(w,s,(extra-155)//2)]+=1
    print('Three hits per row, templates allowing missing edges',counts)
    assert counts==dict(path=4622,packing=317,unresolved=1015)


if __name__=='__main__':
    frame_bound()
    missing_edges()
