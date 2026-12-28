"""Diagnostic only. A fixed price template and two proposed local patterns.
No search cut or Coq exclusion depends on this file.
"""
from collections import Counter
from itertools import combinations, product
from certificate import cat, components, key
from family import members, mask, flowers

if not __debug__:
    raise RuntimeError("enable assertions")


def price_test():
    # The two row types below are accepted by the coarse row rules.
    a = ((2,0,1),(2,1,2),(2,1,3))
    b = ((2,1,1),(2,1,2),(2,1,3))
    block = [{v+1 for v in members(s)} for s in cat()[71]]
    assert Counter(components(block,{2,3,4,5,6})) == {(a,False):5,(b,True):5}
    for m, z, p, expect in [(2,(1,1,2,3),(2,2,2,2,2,3),[10,10,11,11]),
                             (1,(1,2,3,4),(2,2,2,2,2,2),[10]*4)]:
        values = dict(zip(combinations(range(4),2),p))
        for i in range(4):
            u = z[:i]+z[i+1:]
            counts = tuple(v for xy,v in values.items() if i in xy)
            assert 1+sum(counts)+sum(map(bool,u))==expect[i]
            if i<m:
                flags = tuple(j>=m for j in range(4) if i!=j)
                assert (key(counts,u,flags),z[i] not in u)==((a,False) if m==2 else (b,True))
        for (i,j),v in values.items():
            if j<m and z[i]!=z[j]:
                assert v<=1
    # Coefficient order (scale, a, b, flat debit from k=8, loss).
    # Each expression is required to be nonnegative by this particular
    # template. We check a linear combination without a numerical solver.
    constraints = [(-3,5,5,0,0), (0,-2,0,2,0), (0,0,-1,3,0), (-2,0,0,-16,1)]
    combination = [sum(u*v for u,v in zip(col,[4,10,20,5])) for col in zip(*constraints)]
    assert combination == [-22,0,0,0,5]
    print('PASS catalogue 71 and two row tests imply 5 loss >= 22 scale for this template')


def legal(triples):
    return not any(a & b == a & c == b & c for a,b,c in combinations(triples,3))


def experiment(m):
    # Work in the exceptional link. Rename its distinguished triple Y to
    # 0,1,2. The replacements at these positions are z. The replacement
    # at the deleted centre is a different exterior vertex w. At split
    # positions i the exact singleton cell must contain w in every row.
    z,w,numbers = ((3,3,4),5,(2,2,3)) if m==2 else ((3,4,5),6,(2,2,2))
    Y = frozenset(range(3))
    initial = (Y,) + tuple((Y-{i})|{label} for i,label in enumerate(z))
    # A row in a forced cell uses at most one fresh vertex, any other
    # singleton trace uses at most two. Include the entire union at once.
    limit = w+1+sum((1 if i<m else 2)*count for i,count in enumerate(numbers))
    options = []
    for i,count in enumerate(numbers):
        possible = [frozenset((i,j,k)) for j,k in combinations(range(3,limit),2)
                    if i>=m or w in (j,k)]
        options.append([cells for cells in combinations(possible,count) if legal(initial+cells)])
    accepted = Counter()
    control = None
    for parts in product(*options):
        T = initial+sum(parts,())
        if not legal(T):
            continue
        assert len(T)==(11 if m==2 else 10)
        # Only triples missing Y can still be added. One new triple can
        # have zero, one, two or three entirely new vertices. If any open
        # trace uses an outside vertex the finite-extension test must stop.
        support = frozenset().union(*T)
        ambient = (support-Y) | set(range(limit,limit+3))
        extra = [frozenset(t) for t in combinations(sorted(ambient),3)
                 if legal(T+(frozenset(t),))]
        assert all(t<=support for t in extra), 'unbounded trace'
        best = ()
        for n in reversed(range(len(extra)+1)):
            add = next((g for g in combinations(extra,n) if legal(T+g)),None)
            if add is not None:
                best = add
                break
        # Recheck all single additions independently with the mask separator.
        codes = tuple(map(mask,T))
        assert not any(flowers(codes))
        for t in combinations(sorted(ambient),3):
            assert (frozenset(t) in extra) == (not any(flowers(codes+(mask(t),))))
        assert not any(flowers(codes+tuple(map(mask,best))))
        reached = len(T)+len(best)
        accepted[reached] += 1
        if control is None or len(control)<reached:
            control = codes+tuple(map(mask,best))
    assert control is not None and max(accepted)<16
    print('m',m,'ambient labels',limit,'cell choices',list(map(len,options)),
          'valid neighbourhoods by maximum size',dict(accepted))
    print('attained triple masks',control)


if __name__ == '__main__':
    price_test()
    experiment(2)
    experiment(1)
