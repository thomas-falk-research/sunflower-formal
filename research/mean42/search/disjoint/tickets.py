"""Independent ordinary-set replay of both the projection and the price checks."""
from collections import Counter
from itertools import combinations,product
from functools import cache
from pathlib import Path
import re, json

HERE=Path(__file__).resolve().parent
RAW=(HERE/'../../proof/TripleCensus.v').read_text().split('Definition catalogue :')[1].split('%N')[0]
def points(v):
    return frozenset(i for i in range(v.bit_length()) if v>>i&1)
catalogue=[[points(int(x)) for x in s.split(';') if x] for s in re.findall(r'\[([0-9;]*)\]',RAW)]
assert len(catalogue)==72
def cov(G,r):
    return [set(v) for v in combinations(sorted(set().union(*G)),r) if all(set(v)&a for a in G)]
@cache
def candidates(i,allow_pair=True):
    G=catalogue[i]
    r=1+(len(G)>=3)+(len(G)>=9)
    out=[]
    for p in [set(),{0},{1},{0,1}][:4 if allow_pair else 3]:
        if any(not p&t for d in range(r) for t in cov(G,d)):continue
        out.append((p,sum(len(a&p) for a in G),r,sum(not t&p for t in cov(G,r))))
    return out
def price(i,j,allow_pair=True):
    d=len(catalogue[i])+len(catalogue[j])
    best=999
    for (p,x,r,a),(q,y,s,b) in product(candidates(i,allow_pair),candidates(j,allow_pair)):
        if r+s<4:continue
        best=min(best,d+d*(len(p)+len(q))-x-y+(a*b if r+s==4 else 0))
    return best

def run():
    book=[json.loads(l) for l in (HERE/'../../results/disjoint-split.jsonl').read_text().splitlines()]
    known={(v['i'],v['j']):v for v in book}
    assert len(book)==len(known)==1304
    allpairs=Counter()
    over=Counter()
    for i,G in enumerate(catalogue):
        for j,H in enumerate(catalogue):
            d=len(G)+len(H)
            if d<11:continue
            allpairs[d]+=1
            value=price(i,j)
            over[d]=max(value,over[d])
            assert value<30
            if i<=j and d<=16:
                r=known.pop((i,j))
                shift=1+max(set.union(set(),*G))
                T=[a|{z+shift for z in b} for t in range(1,4) for u in range(1,5-t)
                   for a in cov(G,t) for b in cov(H,u)]
                s=lambda t:{2:6,3:2,4:1}[len(t)]
                assert r['d']==d and r['raw']==sum(map(s,T)) and r['need']==30-d
                if r['reason']=='raw':assert r['raw']<30-d
                elif r['reason']=='budget':
                    x=points(r['mask'])
                    assert len(x)==1
                    avail=d-sum(x<=a for a in G)-sum(x<={z+shift for z in b} for b in H)
                    assert avail+sum(s(t) for t in T if not x<=t)<30-d
                else:assert (i,j)==(1,71) and r['reason']=='INFEASIBLE'
    assert not known and price(1,71)==29 and price(1,71,False)>=30
    print('Orders',sum(allpairs.values()),'by degree',sorted(allpairs.items()))
    print('Worst certified ceiling available',sorted(over.items()))
    print('Initial tests',Counter(r['reason']for r in book))
    print('PASS ordinary sets, including rejection of the missing two-point price')
if __name__=='__main__':run()
