"""Literal Johnson-scheme calculation for all 18-choose-4 subsets.
Uses the five orbits of ordered pairs under simultaneous relabelling."""
from collections import Counter
from itertools import combinations,product
from fractions import Fraction
from math import comb
from pathlib import Path
import csv,json

if not __debug__:
    raise RuntimeError('enable Python assertions')

N=18
K=4
R=range(K+1)
scale=1113840
# Inclusion matrix B_s(A,B) = binomial(|A intersect B|,s).
B=[[comb(t,s) for t in R] for s in R]
eig=[[comb(K-j,s-j)*comb(N-s-j,K-s) if j<=s else 0 for j in R] for s in R]

def projectors():
    E=[]
    for i in R:
        numerator=[scale*B[i][t]-sum(eig[i][j]*E[j][t] for j in range(i)) for t in R]
        assert all(v%eig[i][i]==0 for v in numerator)
        E.append([v//eig[i][i] for v in numerator])
    return E

def orbit_counts(n,k):
    # Any two ordered pairs with equal intersection size have a bijection
    # between each of their four corresponding Venn regions.
    ground=range(n)
    universe=[set(a) for a in combinations(ground,k)]
    A=set(range(k))
    counts=[]
    for t in range(k+1):
        D=set(range(t))|set(range(k,2*k-t))
        assert len(A&D)==t and len(D)==k
        counts.append(Counter((len(A&Y),len(D&Y)) for Y in universe))
    return counts

def controls():
    for n,k in [(4,2),(5,2),(6,3),(7,3)]:
        rows=list(map(set,combinations(range(n),k)))
        table=orbit_counts(n,k)
        for A,D in product(rows,repeat=2):
            direct=Counter((len(A&Y),len(D&Y)) for Y in rows)
            assert direct==table[len(A&D)]
    print('PASS orbit grouping against every ordered pair at (4,2), (5,2), (6,3), (7,3)')

def verify(E,counts):
    def multiply(v,w):
        return [sum(m*v[i]*w[j] for (i,j),m in c.items()) for c in counts]
    assert all(sum(row.values())==3060 for row in counts)
    for t in R:
        assert sum(row[t] for row in E)==scale*int(t==4)
    for i in R:
        assert E[i][4]>0
        for j in R:
            assert multiply(E[i],E[j])==[scale*int(i==j)*v for v in E[i]]
            assert multiply(B[i],E[j])==[eig[i][j]*v for v in E[j]]
    assert all(sum(eig[s][j]*E[j][t] for j in R)==scale*B[s][t] for s,t in product(R,repeat=2))

def histogram(S,M,C):
    # C counts ordered pairs meeting in exactly three points.
    two=S-M-207-2*C
    one=M-69-two-C
    return [69**2-M,one,two,C,69]

def main():
    controls()
    E=projectors()
    counts=orbit_counts(18,4)
    verify(E,counts)
    print('PASS projections and eigenvalues on all 3060 four-sets')
    print('ranks',[3060*e[4]//scale for e in E])
    for i in R:
        damaged=[e.copy() for e in E]
        damaged[i][i]+=1
        try:verify(damaged,counts)
        except AssertionError:pass
        else:raise AssertionError('accepted a mutated projector')
    print('REJECT five single-entry perturbations')
    def scores(S,M,C):
        h=histogram(S,M,C)
        assert sum(h)==4761 and sum(h[1:])==M
        assert [sum(u*v for u,v in zip(row,h)) for row in B]==[4761,S,S-M+207+C,276+C,69]
        return [sum(u*v for u,v in zip(row,h)) for row in E]
    # The scores are affine, so a coordinate minimum occurs at a corner.
    cases=list(product((4236,4260),(2899,3105),(0,276)))
    corners=[scores(*v) for v in cases]
    minima=list(map(min,zip(*corners)))
    assert min(minima)>0
    print('minimum scaled scores on the box',minima)
    print('minimum unscaled scores',[str(Fraction(a,scale)) for a in minima])
    ledger=json.loads(Path('results/eleven-coverage.json').read_text())
    with open('results/eleven-remaining.csv') as f:
        eleven=[tuple(map(int,r)) for r in list(csv.reader(f))[1:]]
    all_left=[tuple(h+s) for c in ledger['cases'] for h,s,_,_,_,ok in c['profiles'] if ok]
    assert len(all_left)==1411 and len(eleven)==139
    assert set(eleven)=={r for r in all_left if sum(r[:4])==11}
    for test in [eleven,all_left]:
        moments=Counter(sum(v*(13+i%4)**2 for i,v in enumerate(r)) for r in test)
        assert min(moments)>=4236 and max(moments)<=4260
        for S in moments:
            for M,C in product((2899,3105),(0,276)):
                assert min(scores(S,M,C))>0
        print(len(test),'profiles, second moments',sorted(moments.items()),'excluded by these signs',0)
if __name__=='__main__':main()
