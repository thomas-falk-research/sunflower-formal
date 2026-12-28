"""Independent bitset checks and integer boundary controls. No external packages."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import csv
import random
import sys
import certificates
from optimize import (INC,N,PLAIN,PAID,OBS,by_support,cat,odd_bound,solve,
                      tokens,valuation,main)
from profiles import profiles

if not __debug__:
    sys.exit("Tests require Python assertions. Remove -O.")

def valid(F,k):
    return (len(F)==len(set(F)) and all(a.bit_count()==k for a in F)
            and not any(a&b==b&c==a&c for a,b,c in combinations(F,3)))

def atoms(F):
    u=0
    for a in F:
        u|=a
    while u:
        yield u&-u
        u &= u-1

def link(F,x):
    return [a^x for a in F if a&x]

def local_record(F,x):
    L=link(F,x)
    rich=0
    ok=True
    for a in L:
        view=[b for b in L if b&a]
        outside=[b & ~a for b in view if (b&a).bit_count()==2]
        ok &= (all(b&c for b,c in combinations(view,2))
               and len(set(outside))==len(outside))
        rich += len(view)>=8 and len(outside)==3
    return len(L),tokens(L),rich,ok

def check_family(F):
    assert valid(F,4)
    n=len(F)
    counts=Counter((a&b).bit_count() for a in F for b in F)
    M=n*n-counts[0]
    assert M<=48*n and (n-M)%2==0
    V=E=0
    for x in atoms(F):
        L=link(F,x)
        d=len(L)
        degrees=[sum(not a&b for b in L) for a in L]
        m=max(degrees)
        assert d<=20 and m<=10 and sum(degrees)%2==0
        assert sum(degrees)<=min(2*m*(d-m),2*(d*m//2))
        tv=tokens(L)
        assert tv<=certificates.cap(d)
        assert tv<=valuation(d,2)
        V+=tv
        E+=min(2*d*(d+m),3*d*d-(d-2*m)**2)
    assert V==18*M+2*n
    assert 4*M+4*n+2*counts[3]<=E
    return M,V

def check_tables():
    assert Path('proof/Tables.v').read_text()==certificates.render()
    assert [solve(15,s)[0] for s in range(4)]==[53118,53028,52362,52284]
    assert [odd_bound(solve(15,s)[0]) for s in range(4)]==[2943,2937,2901,2897]
    for b,v,s in zip(range(16,21),[56036,59456,62838,66134,70104],[36,48,60,69,80]):
        a=by_support(b)
        assert max(a)==solve(b,2)[0]==v
        assert a[s]>=18*2899+138 and max(a[s+1:])<18*2899+138
    assert 69*42==2898 and 69*69-2*931==2899
    assert 12*15+6*16==INC and 12*2883+6*3284==18*3009+138
    assert 12*3+6*6>N
    assert 3*2895*18+3*138<=1087*276-7540*19<3*2896*18+3*138
    print("PASS table regeneration, target parity, all five support boundaries and band chord")

def check_links():
    K=cat()
    assert len(K)==72
    for H in K:
        assert valid(H,3) and all(a&b for a,b in combinations(H,2))
    assert PLAIN[7:]==PAID[7:]==[377,490,621,770]
    def bad(c):
        return sorted({i for p,u,n,i in OBS if n in (7,8) and p+c*u*(3-u)>PLAIN[n]})
    assert not bad(3) and bad(4)==[59,61,64,67]
    for a,record in [(63,(15,2883,3,True)),(68,(16,3284,6,True))]:
        F=[1|x<<1 for x in K[a]]+[1|x<<9 for x in K[68]]
        check_family(F)
        assert local_record(F,1)==record
        assert local_record(list(reversed(F)),1)==record
        print("PASS actual center record",record)
    assert not valid(F+[F[0]],4)
    assert not valid([7|(1<<i) for i in range(3,72)],4)
    assert not valid([15,240,3840],4)
    print("PASS 72 triple blocks, bad coefficients, duplicate and sunflower controls")

def check_witness():
    rows=list(csv.DictReader(Path('results/Family50.csv').read_text().splitlines()))
    F=[int(r['mask']) for r in rows]
    assert len(F)==50 and check_family(F)==(1640,29620)
    assert [sum(bool(a&b) for b in F) for a in F]==[int(r['meeting_count']) for r in rows]
    assert sum(bool(F[0]&b) for b in F)==44
    rng=random.Random(4269)
    for _ in range(128):
        G=rng.sample(F,rng.randrange(51))
        perm=rng.sample(range(16),16)
        H=[sum(1<<perm[i] for i in range(16) if a>>i&1) for a in reversed(G)]
        assert check_family(G)==check_family(H)
    print("PASS W50, 128 induced families and 128 relabelings with seed 4269")

def check_extreme_budget():
    # Count 19- and 20-points separately and fill the remaining slots
    # with degrees at most 18. Reserve a single incidence per point.
    low=[0]
    for n in range(1,INC+1):
        low.append(max([low[-1]]+[low[n-d+1]+certificates.cap(d)-5*d
                    for d in range(2,min(n+1,18)+1)]))
    for limit,want in [(19,67),(20,72)]:
        best={}
        for a in range(8):
            for b in range(8-a if limit==20 else 1):
                if 19*a+20*b>138:continue
                for size in range(15,INC+1):
                    n=INC-size-18*a-19*b
                    if n<0:break
                    v=5*INC+4536*a+5040*b+low[n]
                    best[size]=max(best.get(size,0),v)
        assert max(i for i,t in best.items() if t>=52320)==want
        print("PASS at degree limit",limit,"support upper",want,
              "boundary scores",best[want],best[want+1])
    assert 7*19<=138<8*19 and 6*20<=138<7*20

def check_profiles():
    counts=Counter()
    high=Counter()
    for y,z,p,m,k,s in profiles():
        if y==48:counts[m]+=1
        high[sum(d>=9 for d in k[:m])]+=1
    assert high==Counter({0:349973,1:3925,2:110})
    print("PASS checked high-incidence multiplicities",dict(sorted(high.items())))
    assert counts==Counter({1:4,2:13,3:6,4:6})
    print("PASS 29 old numerical profiles scoring 48")

if __name__=='__main__':
    main()
    check_tables()
    check_links()
    check_witness()
    check_profiles()
    check_extreme_budget()
    print("All independent checks passed.")
