"""Finite relaxation for dual search. All coefficients and checks are integers."""
from collections import Counter
from itertools import product
from ledger import key, catalogue, labels, E, R

blocks = catalogue()
keys = sorted(set(sum(blocks, ())))
position = {v:i for i,v in enumerate(keys)}
sides = [tuple(position[v] for v in block) for block in blocks]

def rows():
    """Yield only the constraints involving three or four priced signatures.

    Even three known signatures and a missing one cost <= 360-720.
    With two or fewer priced entries the per-entry cap suffices.
    """
    for z in labels():
        occupied = sum(bool(y) for y in z)
        caps = [1 if z[a] and z[b] and z[a]!=z[b] else 3 for a,b in E]
        codes = []
        for i in R:
            u = tuple(z[j] for j in R if i!=j)
            codes.append({p: position.get(key(p,u),-1)
                          for p in product(range(4),repeat=3)})
        for a,b,c,d,e,f in product(*(range(1+(cap if j<3 else 3))
                                     for (_,j),cap in zip(E,caps))):
            ps = ((a,b,c),(a,d,e),(b,d,f),(c,e,f))
            if any(1+sum(p)+occupied-bool(t)<3 for p,t in zip(ps,z)):
                continue
            ids = tuple(book[p] for book,p in zip(codes,ps))
            if -1 in ids[:3]:
                continue
            yield tuple(sorted(ids[:3]))
            if ids[3]!=-1 and c<=caps[2] and e<=caps[4] and f<=caps[5]:
                yield tuple(sorted(ids))

def constraints():
    """Each (sparse vector, b) requires vector * [rates, penalty] <= b.
    The unit here is one full point of degree surplus."""
    for q in sorted(set(rows())):
        v = Counter(q)
        v[len(keys)] = len(q)-4
        yield dict(v),0
    for p in sides:
        yield {j:-m for j,m in Counter(p).items()}, 7-len(p)
    for j in range(len(keys)):
        yield {j:2},1
        yield {j:-1},3
