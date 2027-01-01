"""Independent finite checks for the external review and the order-78 proof."""
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError('assertions required')

# Cyclic order a,x,c,z,b,t,d,y. Include the opposite chords.
I = range(8)
N = [{(i+j)%8 for j in (-1,1,4)} for i in I]
T = [{i,(i-1)%8,(i+1)%8} for i in I]
w = (6,6,6,6,12,16,16,10)
d = tuple(sum(w[j] for j in N[i]) for i in I)
assert sum(w)==78 and d==(28,28,28,28,28,34,32,28)
assert all(not N[i]&N[j] for i in I for j in N[i])
assert sum(x*y for x,y in zip(d,w))==2344
assert all(not N[i]&N[j] for i,j in ((0,4),(2,6)))
assert all(N[i]&N[j] for i,j in product((0,4),(2,6)))
masks = [{i for i in I if b[i]} for b in product(range(2),repeat=8)]
independent = [s for s in masks if all(not s&N[i] for i in s)]
assert max(sum(w[i] for i in s) for s in independent)==34
assert max(map(len,independent))==3 and [s for s in independent if len(s)==3] and len({frozenset(s) for s in N})==8
assert sorted(tuple(sorted(s)) for s in independent if len(s)==3)==sorted(tuple(sorted(s)) for s in N)
assert all(len(s&T[i])+2>=len(s) for s in independent for i in I)
assert all(len(N[i]&T[j])==1+(i==j) for i,j in product(I,repeat=2))
edges = [(i,j) for i in I for j in N[i] if i<j]
assert not any(all((c[i]-c[j])%5 in (1,4) for i,j in edges) for c in product(range(5),repeat=8))
print('Wagner example: order 78, degree range 28..34, directed sum 2344, alpha 34, no map to C5')
print('All 256 masks checked, including the eight allowed triples and the inverse identity')


def vectors(prefix=(),left=10):
    if len(prefix)==8:
        yield prefix
    else:
        for v in range(min(6,left)+1):
            yield from vectors(prefix+(v,),left-v)


# Scale the inverse-based quadratic calculation by 3. For the deficit
# rates, keep all comparisons exact by multiplying the result by six.
n = 0
survivors = set()
best = 0
for s in vectors():
    n += 1
    S = sum(s)
    coeff = [3*sum(s[j] for j in t)-S for t in T]
    x,y = sorted(coeff)[:2]
    rate6 = max(12,18-x,36-2*(x+y))
    scaled = 2*(28*S+sum(a*b for a,b in zip(s,coeff)))+(10-S)*rate6
    best = max(best,scaled)
    loss = sum(s[i]*sum(s[j] for j in I if j not in T[i]) for i in I)
    bound = 60+10*S-loss
    assert scaled<=6*bound
    if bound>=156:
        assert scaled>=6*156 and S==10
        survivors.add(s)
assert n==comb(18,8)-8*comb(11,8)==42438 and best==6*160
assert survivors=={tuple(a if j==i else 10-a if j==(i+1)%8 else 0 for j in I)
                   for i in I for a in (4,5,6)}
print(n,'capped surplus vectors, maximum 160,',len(survivors),'ordered survivors of the surplus test')
