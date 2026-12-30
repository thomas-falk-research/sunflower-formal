"""Finite cross-checks for the research assessment. No search for 69-row extensions.

Run with Python 3.10+ from any directory. The optional argument is the path
to a checkout of thomas-falk-research/sunflower-formal at ff80e0c4.
"""
import csv
import hashlib
import sys
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
root = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[4]
base = root / "research/mean42/results"
ledger = base / "graph-remaining.csv"
assert hashlib.sha256(ledger.read_bytes()).hexdigest() == "b54c4259ed7fd5d13f7fa5e91153bd5e1535bbd85aafdbc2d3bd43b78a287a98"
with ledger.open() as f:
    rows = csv.reader(f)
    assert next(rows) == 'e13 e14 e15 e16 s13 s14 s15 s16'.split()
    entries = [tuple(map(int, line)) for line in rows]
assert len(set(entries)) == len(entries) == 1129
# Generate all degree distributions from the incidence deficit 16*18-276=12.
admissible = set()
for a,b,c in product(range(5),range(7),range(13)):
    if 3*a+2*b+c != 12:
        continue
    p = (a,b,c,18-a-b-c)
    for h in product(*(range(n+1) for n in p)):
        admissible.add(h+tuple(n-j for n,j in zip(p,h)))
assert len(admissible)==4529 and set(entries) <= admissible
blind = [p for p in entries if p[6]+2*p[7]<=p[4]]
assert len(blind) == 163
assert all(sum((d-14)*n for d,n in zip(range(13,17),p[4:]))<=0 for p in blind)
print("Degree profiles, initial and remaining",len(admissible),len(entries))
print("Automatic passes by number of exceptions",sorted(Counter(sum(p[:4]) for p in blind).items()))
# Check integer corners of the proof for general support.
assert 69*69-48*69 == 1449
assert (1449+1)//2 == 725
for d in range(22,30):
    k = 29-d
    if d <= 23:
        e2 = max(2*d*y+k*(69-d-y) for y in range(30))
        assert e2 < 1450
        print("Maximum edge bound at degree",d,e2//2)
    else:
        for t in range(k+1):
            if t <= 2:
                assert 3*k < 11+k
            else:
                assert 11-t >= 6 and k-t <= 2
# Check the band estimate with all feasible singleton/pair/triple counts.
for b in range(5):
    for s,p,t in product(range(33+2*b),range(31),range(5)):
        if s+2*p+3*t<=60:
            assert 68-s-p-t >= 22-b
for length,delta,minimum,required in [(7,18,136,1656),(11,12,132,1450)]:
    m=(length-1)//2
    # The only allowed two neighbours on a shortest odd cycle are at distance two.
    allowed=set()
    for i,j in combinations(range(length),2):
        odd = next(q for q in (j-i,length-j+i) if q%2)
        if odd+2 >= length:
            allowed.add(frozenset([i,j]))
    classes={i:frozenset([(i-1)%length,(i+1)%length]) for i in range(length)}
    assert allowed==set(classes.values())
    assert not any(all(frozenset(p) in allowed for p in combinations(T,2))
                   for T in combinations(range(length),3))
    for i,neighbors in classes.items():
        # In the step-two cycle on positions, delete i and take alternate nodes
        # of the remaining path. Use the positions between the paired nodes.
        order=[(i+2*j)%length for j in range(1,length)]
        chosen=[(order[j]+1)%length for j in range(0,len(order),2)]
        assert len(set(chosen))==m and not (set(chosen)&neighbors)
        assert all(frozenset(p) not in allowed for p in combinations(chosen,2))
    bound=69*delta+(69-m*delta)*(138-length*delta)+(138-minimum)*(68-delta)
    print("Odd cycle length, upper and required degree sums",length,bound,required)
    assert bound < required
# Five seeds. The construction is in the cyclic order of INTERSECTIONS.
def normalize(w):
    return min(t[i:]+t[:i] for t in (w,w[::-1]) for i in range(5))
def signature(family):
    return min(tuple(len(a & b) for a,b in combinations(o,2))
               for o in permutations(family))
types = {}
seen = Counter()
for w in product(range(1,4),repeat=5):
    if any(w[i-1]+w[i]>4 for i in range(5)):
        continue
    A = [set() for _ in range(5)]
    for i,n in enumerate(w):
        for j in [i,(i+1)%5]:
            A[j].update((i,l) for l in range(n))
    for i,a in enumerate(A):
        a.update((5+i,l) for l in range(4-len(a)))
    assert all(len(a)==4 for a in A)
    assert len(set(map(frozenset,A))) == 5
    assert all(not (a&b == a&c == b&c) for a,b,c in combinations(A,3))
    assert all(sum(not (a&b) for b in A)==2 for a in A)
    assert len(set.union(*A))==20-sum(w)
    sig=signature(A)
    assert types.setdefault(sig,normalize(w))==normalize(w)
    seen[normalize(w)]+=1
assert len(types)==len(seen)==12 and sum(seen.values())==57
print("Ordered weight vectors",sum(seen.values()))
print("Types verified by all 120 permutations",len(types))
for w in sorted(seen):
    print(''.join(map(str,w)),"support",20-sum(w),"orbit",seen[w])
print("PASS finite checks only")
# Audit the stronger arithmetic that does not use exceptional links.
for mask in product(range(2),repeat=7):
    if all(mask[i]+mask[i-d]<=1 for i in range(7) for d in [1,3]):
        assert sum(mask)<=2
        if sum(mask)==2:
            assert sum(mask[i]*mask[i-2] for i in range(7))==1
def parts(n,k):
    if not k:
        yield ()
    else:
        for x in range(n+1):
            for r in parts(n-x,k-1):
                yield (x,)+r
best=cases=0
for e in parts(12,7):
    cases+=1
    E=sum(e)
    cost=69*18+12*(12-E)+sum(n*(18+e[i-1]) for i,n in enumerate(e))
    best=max(best,cost)
    assert cost<=1506
assert (cases,best)==(50388,1494)
print('PASS charge check',cases,'vectors, maximum',best)
