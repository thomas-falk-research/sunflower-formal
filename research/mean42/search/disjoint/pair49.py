"""External extension test after the formal rest_load49 reduction.
Use bit masks, explicit charges, and one fixed order for new labels.
"""
import argparse
import ast
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import json

from tickets import catalogue
from ceiling import profiles,build

if not __debug__:
    raise RuntimeError('assertions required')

HERE=Path(__file__).resolve().parent
DATA=HERE.parents[1]/'results/disjoint-pair49.json'
NEED={(9,9):18,(9,10):15,(10,10):14}
CAP={1:20,2:6,3:2,4:1}


def projection(file):
    inputs=[]
    edges=list(combinations(range(4),2))
    counts=Counter()
    minima={}
    for z,m,p in profiles(build()):
        occupied=sum(map(bool,z))
        score=1+occupied+sum(p)
        if score+28+3*m<49:
            continue
        k=[1+occupied-bool(z[i])+sum(x for e,x in zip(edges,p) if i in e) for i in range(4)]
        top=[10 if i<m else (6 if k[i]>=10 else 7) for i in range(4)]
        gap=score+sum(top)-49
        if gap>=0:
            inputs.append([*z,m,*p,*top,gap+49])
        for loss in product(range(gap+1),repeat=4):
            if sum(loss)>gap:
                continue
            s=[x-y for x,y in zip(top,loss)]
            d,c,a,b=sorted(range(4),key=s.__getitem__)
            key=s[a],s[b]
            y=s[c]+s[d]+p[edges.index(tuple(sorted((c,d))))]
            assert s[c]>=6 and y>=NEED[key]
            counts[score+sum(s),key]+=1
            minima[key]=tuple(map(min,minima.get(key,(10,23)),(s[c],y)))
    assert sum(n for (score,key),n in counts.items() if score==49)==33088
    assert minima=={(9,9):(9,18),(9,10):(6,15),(10,10):(6,14)}
    if file:
        decoded,records=(ast.literal_eval(block.split(': list')[0].strip().replace(';',','))
                         for block in file.read_text().split('=')[1:])
        assert decoded==[[sorted(a) for a in g] for g in catalogue]
        assert sorted(records)==sorted(inputs)
        print('Exact matches for all',len(decoded),'decoded catalogue entries and',
              len(inputs),'profiles before losses')
    print('Scores before overlap exclusions',sorted(counts.items()))


def mask(S):
    return sum(1<<i for i in S)


def placements(h):
    # Every placement has an overlap subset of the first six points,
    # followed by consecutive fresh labels. Try all bijections to these.
    for k in range(7):
        out=set()
        for overlap in combinations(range(6),k):
            support=overlap+tuple(range(6,12-k))
            for m in permutations(support):
                out.add(tuple(sorted(mask(m[i] for i in t) for t in h)))
        assert len(out)==comb(6,k)*factorial(6)//(60 if len(h)==10 else 6)
        for b in sorted(out):
            yield k,b


@cache
def traces(size):
    return tuple(mask(v) for n in range(5) for v in combinations(range(size),n))


def price(t,known):
    q=CAP[t.bit_count()]-sum(t&a==t for a in known)
    assert q>=0
    return q


def classify(g,h,k):
    known=g+h
    # One attached row from each group and any row avoiding both
    # attachment points. Fresh labels are invisible to this test.
    pairs=[(a,b,a&b) for a in g for b in h]
    valid=[w for w in traces(12-k) if not any(w&a==z==w&b for a,b,z in pairs)]
    if 0 in valid:
        assert k==6 and all(t.bit_count()==3 for t in valid[1:])
        n=sum(price(t,known) for t in valid[1:])
        assert n<=2
        return 'empty',n,valid
    cover=[]
    for w in valid:
        if not any(w&t==t for t in cover):
            cover.append(w)
    full=sum(price(t,known) for t in cover)
    if full<40:
        return 'all',full,cover
    # Other meetings avoiding the two points already use a root
    # label, hence have at most three places left on the union.
    short=[t for t in cover if t.bit_count()<=3]
    small=sum(price(t,known) for t in short)
    assert small<NEED[len(g),len(h)]
    return 'short',small,short


def transversals():
    costs=[]
    for i,G in enumerate(catalogue):
        if len(G)<6:
            continue
        L=set().union(*G)
        assert L==set(range(len(L)))
        g=tuple(map(mask,G))
        minimal=[]
        for t in traces(len(L)):
            if all(t&a for a in g) and not any(t&b==b for b in minimal):
                minimal.append(t)
        cost=sum(price(t,g) for t in minimal)
        assert cost<=23
        costs.append([i,cost,minimal])
    assert len(costs)==33 and max(t[1] for t in costs)==23
    return costs


def run(file):
    projection(file)
    groups={len(t):t for t in catalogue if len(t)>=9}
    assert sum(len(t)>=9 for t in catalogue)==len(groups)==2
    assert all(set().union(*g)==set(range(6)) for g in groups.values())
    costs=transversals()
    print('Transversal costs for 33 types',sorted(Counter(x[1] for x in costs).items()))
    rows=[]
    for i,j in NEED:
        g=tuple(sorted(map(mask,groups[i])))
        counts=Counter()
        peak={}
        for k,h in placements(groups[j]):
            kind,cost,ts=classify(g,h,k)
            counts[kind]+=1
            peak[k,kind]=max(peak.get((k,kind),0),cost)
            rows.append([i,j,k,list(h),kind,cost,ts])
        print(i,j,sorted(counts.items()),'peaks',sorted(peak.items()))
    assert len(rows)==9216
    return dict(rows=rows,transversals=costs)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',action='store_true')
    parser.add_argument('--coq',type=Path)
    args=parser.parse_args()
    data=run(args.coq)
    if args.emit:
        DATA.write_text('{"transversals":'+json.dumps(data['transversals'])+',"rows":[\n'+
                        ',\n'.join(json.dumps(x,separators=(',',':')) for x in data['rows'])+']}\n')
    else:
        assert json.loads(DATA.read_text())==data
