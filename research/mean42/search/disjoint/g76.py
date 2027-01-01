"""Independent arithmetic at 77 and a diagnostic one order lower."""
from collections import Counter
from itertools import product
from g78 import orbit,ordered
from five77 import standard,both,possible

if not __debug__:
    raise RuntimeError('assertions required')

I=range(5)


def price(p,b,l,h):
    r=2 if l<=3 else 3
    depth=sum(p>=11+j*r for j in range(1,4))
    if h<=depth or (2*h+11<=p and 4*h<p and 3*l<b):
        return None
    return p-10+(b-11)*(1+depth)


def largest(v,delta):
    d=[v[i-2]+v[(i+2)%5] for i in I]
    spare=[x-delta for x in d]
    # For each path, generate the allowed individual lower bounds
    # on missing edges. Aggregate by the unordered diagonal they use.
    diagonals={frozenset([i,i-2 if i>=2 else i+3]) for i in I}
    options=[]
    for i in I:
        path=tuple((i+k)%5 for k in range(4))
        if min(v[x] for x in path)<11:
            continue
        sides=[]
        for x,y in ((path[0],path[2]),(path[3],path[1])):
            value=price(v[x],v[y],spare[x],spare[y])
            if value is not None:
                sides.append((frozenset([x,y]),value))
        options.append(sides)
    best=None
    for choices in product(*options):
        costs={e:0 for e in diagonals}
        for e,c in choices:
            costs[e]=max(c,costs[e])
        deg=[v[i]*d[i]-sum(c for e,c in costs.items() if i in e) for i in I]
        if all(deg[i]>=v[i]*delta for i in I):
            assert sum(deg)%2==0
            if best is None or sum(deg)>best:
                best=sum(deg)
    return best


def vectors(total,k,budget):
    if k==0:
        if total==0:
            yield ()
        return
    for x in range(min(total,budget)+1):
        for tail in vectors(total-x,k-1,budget):
            yield (x,)+tail


def frames(n):
    delta=n-49
    cap=34-delta
    room=3*n-8*delta
    threshold=n*(n-47-delta)
    gains=Counter()
    for S in range(room+1):
        for g in vectors(S,8,cap):
            # Total credit of position i from its two cyclic
            # neighbors, itself, and the unused incidence budget.
            value=cap*(room-S)+sum(g[i]*(3*delta+g[i]+g[i-1]+g[(i+1)%8]-n+room-S)
                                   for i in range(8))
            loss=sum(g[i]*g[j] for i in range(8) for j in range(8) if (i-j)%8 not in (0,1,7))
            assert value==cap*room+(2*n-5*delta-cap)*S-loss
            gains[value]+=1
    surviving=sum(c for x,c in gains.items() if x>=threshold)
    print(n,'full frame vectors',sum(gains.values()),'max',max(gains),
          'needed',threshold,'survive',surviving)
    if n==77:
        assert max(gains)==98 and not surviving


def groups(n):
    delta=n-49
    threshold=n*(n-47)
    sizes={v for v in ordered(n) if min(v[i-1]+v[i] for i in I)>=delta}
    results={v:largest(v,delta) for v in sizes}
    orbits={min(orbit(v)) for v in sizes}
    assert set().union(*(orbit(v) for v in orbits))==sizes
    assert all(results[v]==results[min(orbit(v))] for v in sizes)
    directed={v:z for v,z in results.items() if z is not None}
    best=max(directed.values())
    keep={v for v,z in directed.items() if z>=threshold}
    print(n,'ordered profiles',len(sizes),'orbits',len(orbits),'pass capacity',len(directed),
          'max',best,'needed',threshold,'survive',len(keep),'classes',len({min(orbit(v)) for v in keep}))
    print('maximizers up to symmetry',sorted({min(orbit(v)) for v in directed if directed[v]==best}))
    if n==77:
        assert len(sizes)==1420 and len(orbits)==154 and not keep
        for v in sizes:
            for mean in (47,48):
                assert possible(v,delta,mean,standard)==(v in directed and directed[v]>=n*(n-mean))
        assert not any(possible(v,delta,47,both) for v in sizes)


if __name__=='__main__':
    for n in (77,76):
        frames(n)
        groups(n)
    # Sensitivity restricted to order 76. A 49-meeting example at
    # smaller order does not decide the maximum in a 76-row family.
    sizes=ordered(76)
    strict={v for v in sizes if min(v[i-1]+v[i] for i in I)>=28}
    assert len(strict)==1190 and all(largest(v,28) is None for v in strict)
    print('76 with degree floor 28, five groups',len(strict),'pass capacity 0')
    high={v for v in sizes if min(v[i-1]+v[i] for i in I)>=27
          and (largest(v,27) or 0)>=76*30}
    assert len(high)==105 and len({min(orbit(v)) for v in high})==11
    print('76 with floor 27 and average meetings 46, surviving profiles 105, classes 11')
