"""Check the integer weights on literal blocks and all pointed row positions.
Independent of the LP builder, numerical root census and Coq ordering."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys
from render import tables
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'named'))
from certificate import key, cat

if not __debug__:
    raise RuntimeError('enable assertions')

def blocks(weights,unit=208,shift=4,offset=0,extra=0):
    count=tight=free=0
    corrupted=None
    for n,h in enumerate(cat()):
        rows=[{j+1 for j in range(a.bit_length()) if (a>>j)&1} for a in h]
        points=sorted(set().union(*rows))
        data=[]
        for s in rows:
            z=[]
            for x in sorted(s):
                outside=[next(iter(t-s)) for t in rows if t&s==s-{x}]
                assert len(outside)<=1
                z.append(outside[0] if outside else 0)
            p=tuple(sum(s&t=={x} for t in rows) for x in sorted(s))
            variants={}
            for q in product(range(3),repeat=3):
                split={x for x,b in zip(sorted(s),q) if not b}
                cells=[t-s for t in rows if len(t&s)==1 and t&s&split]
                fresh=not cells or bool(set.intersection(*cells)-set(z))
                k=key(p,tuple(z),q)
                variants[q]=(min(weights[0][k],weights[1][k]) if fresh else weights[0][k],
                             min(weights[0][k],weights[1][k]),k,fresh)
            data.append(([points.index(x) for x in sorted(s)],variants))
        target=unit*(len(h)-7)-offset+(shift if len(h)<7 else -shift if len(h)>=10 else 0)
        if len(h)<=6:target+=extra
        for labels in product(range(3),repeat=len(points)):
            slots=[v[labels[a],labels[b],labels[c]] for (a,b,c),v in data]
            slack=sum(t[0] for t in slots)-target
            assert slack>=0
            count+=1
            tight+=slack==0
            free+=sum(t[1] for t in slots)<target
            if not slack and corrupted is None:
                corrupted=[b.copy() for b in weights]
                _,_,k,f=slots[0]
                pos=int(f and weights[1][k]<weights[0][k])
                corrupted[pos][k]-=1
                assert sum(min(b[j] for b in corrupted[:1+ok]) for _,_,j,ok in slots)<target
                print('REJECT unit decrement at block',n,labels,k)
    assert corrupted and free
    print('PASS',count,'block markings, tight',tight,'fail without exterior test',free)

@cache
def five(z,p):
    def normal(order):
        names={0:0}
        return (tuple(names.setdefault(z[j],len(names)) for j in order),tuple(p[j] for j in order))
    patterns={((1,0,0),(0,3,3)),((1,0,0),(1,3,3)),((1,1,2),(1,1,2)),
              ((1,1,2),(1,1,3)),((1,1,1),(3,3,3))}
    return any(normal(t) in patterns for t in permutations(range(3)))

def rows(weights,fee=None,*,fees=(142,96,20),minimum=16,slot=None):
    low,mid,high=fees
    points=range(4)
    edges=list(combinations(points,2))
    count=Counter()
    tight=Counter()
    fail=Counter()
    worst=-100000
    words=0
    for z in product(range(5),repeat=4):
        if any(v>1+max(z[:i],default=0) for i,v in enumerate(z)):
            continue
        words+=1
        others=[z[:i]+z[i+1:] for i in points]
        base=[1+sum(map(bool,u)) for u in others]
        prices={}
        for m in range(1,5):
            for t in product((1,2),repeat=4-m):
                q=(0,)*m+t
                for i in range(m):
                    book=weights[int(z[i]!=0 and z[i] not in others[i])]
                    flags=q[:i]+q[i+1:]
                    prices[q,i]={u:book.get(key(u,others[i],flags),-12400)
                                 for u in product(range(4),repeat=3)}
        for p in product(range(4),repeat=6):
            cells=[tuple(x for e,x in zip(edges,p) if i in e) for i in points]
            k=[a+sum(b) for a,b in zip(base,cells)]
            if min(k)<3:
                continue
            bad=[(a,b) for (a,b),v in zip(edges,p) if z[a] and z[b] and z[a]!=z[b] and v>=2]
            for m in range(1,5):
                if any(b<m for a,b in bad) or min(k[m:],default=5)<5:
                    continue
                bonus=12400 if m==3 and z[3] and sum(cells[3])>4 else 0
                caps=[]
                for i in range(m,4):
                    failed=any(a<m and b==i for a,b in bad)
                    d=min(k[i]+8-int(failed),16 if not failed else 14 if m>=2 else 15)
                    w,v=slot(others[i],cells[i],m) if slot else (fee(others[i],cells[i]) if fee else 0,high)
                    caps.append((max(13,d),five(others[i],cells[i]),w,v))
                for t in product((1,2),repeat=4-m):
                    q=(0,)*m+t
                    def charge(test):
                        if fee or slot:
                            cost=0
                            for l,(d,ok,w,v) in zip(t,caps):
                                if l==2:
                                    cost+=low if d<14 else mid if d<15 else min(mid,w)
                                elif d<16 or (test and not ok):
                                    cost+=12400
                                else:
                                    # When ablating the five-pattern cut, give
                                    # an unseen high pattern the floor price.
                                    cost+=v if ok else high
                            return cost
                        return sum((63,43,27)[min(d,15)-13] if l==2 else
                                   12 if d==16 and (ok or not test) else 12400
                                   for l,(d,ok,w,v) in zip(t,caps))
                    def offer(q):
                        return sum(prices[q,i][cells[i]] for i in range(m))
                    value=offer(q)
                    cost=charge(True)
                    gap=value-cost-bonus
                    assert gap<=0,(m,z,p,q,gap)
                    worst=max(worst,gap)
                    label=m,t.count(2)
                    count[label]+=1
                    tight[label]+=gap==0
                    fail['five']+=value>charge(False)+bonus
                    fail['shared']+=value>cost
                    fail['forgotten marks']+=offer((0,)*m+(1,)*(4-m))>cost+bonus
    assert words==52 and worst==0 and fail['five']>0 and fail['forgotten marks']>0
    print('PASS',words,'words x 4096 cell tuples, all low subsets, max excess',worst)
    for t in sorted(count):
        print('split',t[0],'low',t[1],'checks',count[t],'tight',tight[t])
    print('ABLATE failures',sorted(fail.items()))
    floor=minimum if fee or slot else min(63,43,27,12)
    print('PASS all-exceptional row charge at least',4*floor)

if __name__=='__main__':
    weights=tables()
    blocks(weights)
    rows(weights)
