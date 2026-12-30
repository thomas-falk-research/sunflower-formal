"""Deletion neighbourhoods of three pinned examples. No bound on fresh labels."""
from itertools import combinations
from collections import Counter
from walks import starts
from incidence import atoms,union,sunflower

def feasible(P,r):
    if not P:return True
    if r<=0:return False
    return any(feasible([p for p in P if x not in p],r-1) for x in P[0])

def check(f,k,stable):
    # Pack constraints with disjoint sets of old rows. Such a packing
    # gives a second lower bound independent of the branching recurrence.
    tally=Counter()
    possible=[]
    bound=Counter()
    for h in range(k+1):
        for m in combinations(atoms(union(f)),h):
            t=sum(m)
            if t in f:continue
            good=[x for x in f if not stable or t&x]
            bad=len(f)-len(good)
            if bad>5:
                tally[6]+=1
                bound[5]+=1
                continue
            P=[(a,b) for a,b in combinations(good,2) if sunflower(a,b,t)]
            covered=6
            for r in range(bad,6):
                if feasible(P,r-bad):
                    covered=r
                    break
            tally[covered]+=1
            if covered<5:possible.append(t)
            vertices=set()
            for a,b in P:
                if a not in vertices and b not in vertices:
                    vertices.update([a,b])
                    if bad+len(vertices)//2>=5:break
            bound[min(5,bad+len(vertices)//2)]+=1
    print(len(f),'old rows, deletion costs capped at 6',sorted(tally.items()),'packing capped at 5',sorted(bound.items()))
    return possible
def run():
    i4,i5=starts()
    assert not check(i4,4,True)
    assert not check(i4+[x<<9 for x in i4],4,False)
    choices=check(i5,5,True)
    cores=[t for t in choices if t.bit_count()==4]
    active=[x for x in i5 if any(x&t==t for t in cores)]
    assert len(cores)==9 and len(active)==18
    assert all(sum(x&t==t for x in i5)==2 for t in cores)
    assert all(any(x&t==t for t in cores) for x in choices)
    print(len(choices),'allowed traces after <=4 deletions, all hit a saturated four-core')
    print('Nine cores',sorted(cores))
    # At most 60 original rows avoid the cores and at most 2*9 rows
    # (original or new) can contain one. No restriction on new points.
    assert len(i5)-len(active)+2*len(cores)==78
if __name__=='__main__':run()
