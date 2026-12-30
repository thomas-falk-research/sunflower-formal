"""Independent cardinality checks for the hand continuation from 51 to 50."""
from tickets import catalogue
from cells import pairs,ok_complements,profiles,build,copies,check_pair
from itertools import combinations,permutations,product
from collections import Counter

# Compare all label choices on a common pair of support points.  A is a
# full design. The two other lists each have either one or two entries.
def pair_test():
    q=[set(p) for r in (1,2) for p in combinations(range(6),r)]
    k=0
    for A,B,C in product(q,repeat=3):
        if len(A)!=2 or A&B&C:continue
        if any(len(set(z))==3 for z in product(A,B,C)):continue
        assert len(B)==len(C)==1 and ((B==C and not A&B) or (B|C==A))
        k+=1
    print('Surviving label-list patterns',k)
    assert k>0

def deficient():
    # The three pairs of multiplicity one are the pairs of one triple.
    # Their three residual points are distinct, outside this triple.
    G,=[G for G in catalogue if len(G)==9]
    Q=[(set(p),[v-set(p) for v in G if set(p)<=v]) for p in combinations(range(6),2)]
    D=[(a,L[0]) for a,L in Q if len(L)==1]
    X=set.union(*(a for a,b in D))
    Y=set.union(set(),*(b for a,b in D))
    assert len(D)==len(X)==len(Y)==3 and not X&Y
    print('Pairs of multiplicity one form a triple with three distinct outside completions')

def two_nines():
    for j in range(3):
        X=tuple(range(6))
        Y=tuple(range(j))+tuple(range(6,12-j))
        U=copies(9,X);V=copies(9,Y)
        assert len(U)==len(V)==120
        # Only the regions of D matter after saturating both design orbits.
        reps={}
        for p in combinations(range(14-j),2):
            D=set(p)
            reps[len(D&set(X)&set(Y)),len(D&set(X)),len(D&set(Y))]=sum(1<<i for i in D)
        for d in reps.values():
            assert not any(check_pair(a,b,d) for a in U for b in V)
        print('9 and 9, overlap',j,'incompatible assignments checked',len(reps)*len(U)*len(V))

def test_10_9_9():
    # a=|X∩Y|, b=|X∩Z|, c=|Y∩Z|, h=|X∩Y∩Z|.
    # X is full and joins Y and Z with at least two rows each.
    trials=0
    for a,b,c,h in product(range(3,7),range(3,7),range(3,7),range(4)):
        X=6-a-b+h
        Y=6-a-c+h
        Z=6-b-c+h
        if min(X,Y,Z)<0:continue
        if h==3 and c==h:continue
        trials+=1
        def ok(A,x,y):
            if A==3:return y>=3
            if A==4:return x+y>=3
            if A==5:return x+y>0
            return True
        assert not (ok(a,X,Y) and ok(b,X,Z))
    print('10-9-9 cardinality tests',trials)
def test_10_10_9_9():
    # X and X' both joined to Y is impossible even without a join XX'.
    for a,b,h in product(range(3,7),range(3,7),range(2)):
        if a+b-h>6:continue
        if a==3 and 6-a-b+h<2:continue
        if b==3 and 6-a-b+h<2:continue
        raise AssertionError((a,b,h))
    # If XX' is joined, X-Y' and X'-Y are joined with three rows each
    # and YY' is joined.  The two mixed joins have intersection three.
    assert max(b for a,b in product(range(4,7),range(3,7)) if a+b-1<=6)==3
    print('10-10-9-9 overlap inequalities checked')

def cases():
    E=Counter()
    for z,m,p in profiles(build()):
        if m!=4:continue
        target=50-sum(p)-sum(map(bool,z))
        for s in product((9,10),repeat=4):
            if sum(s)!=target or not ok_complements(s,tuple(x>0 for x in p)):continue
            order=sorted(range(4),key=lambda i:-s[i])
            joins=tuple(p[pairs.index(tuple(sorted(set(range(4))-{order[i],order[j]})))] for i,j in pairs)
            if s.count(10)==1:
                assert min(joins)>0 and sum(t>=2 for t in joins[:3])>=2
                E['one full']+=1
            else:
                assert s.count(10)==2 and joins in [(0,3,3,3,3,0),(0,2,2,2,2,2),(3,0,3,3,0,3),(3,3,0,0,3,3)]
                E[joins]+=1
    print('Signatures at 51',E)
    assert E['one full']==40 and sum(E.values())==64

if __name__=='__main__':
    pair_test();deficient();two_nines();test_10_9_9();test_10_10_9_9();cases()
