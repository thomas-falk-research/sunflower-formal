"""Finite local diagnostic on 17 labels, with optional independent CP-SAT replay.

The root Y={0,1,2}, replacements z, split positions and forced exterior w
have already been specified. This is not the global 69-row search.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
import sys

from family import flowers, members, mask
from barrier import legal, cat

if not __debug__:
    raise RuntimeError("enable assertions")

OUTSIDE = tuple(mask(t) for t in combinations(range(3,17),3))


def starts(m):
    z,w = ((3,3,4),5) if m==2 else ((3,4,5),6)
    initial = (7,)+tuple(7^(1<<i)^(1<<q) for i,q in enumerate(z))

    @cache
    def cells(i,n):
        options = [mask((i,a,b)) for a,b in combinations(range(3,17),2)
                   if i>=m or w in (a,b)]
        return [s for s in combinations(options,n) if not any(flowers(initial+s))]

    # No permutation of the three positions is needed. Each exterior
    # label above w is anonymous, so place used ones consecutively.
    for u,v in product(range(4),repeat=2):
        if u+v<2:
            continue  # k<8 cannot reach degree 16 in an exceptional star
        tested = 0
        for parts in product(cells(0,2), cells(1,u), cells(2,v)):
            T = initial+sum(parts,())
            support = 0
            for row in T:
                support |= row
            if support & (support+1):
                continue
            if any(flowers(T)):
                continue
            tested += 1
            yield (m,2,u,v),T
        if not tested:
            yield (m,2,u,v),None


def find_extension(T,need,triples=True):
    # First separate triples with two old rows, then with one. A disjoint
    # pair of new rows is forbidden by the original Y. Keep live triples
    # mutually compatible using the selected prefix during the recursion.
    edges = [e for e in OUTSIDE if not any(a&b == (a|b)&e for a,b in combinations(T,2))]
    adj = {e:{r for r in edges if e!=r and e&r and not any(r&e == (r|e)&a for a in T)}
           for e in edges}
    def search(pool, chosen, left):
        if left==0:
            return chosen
        while len(pool)>=left:
            x = pool.pop()
            available = pool & adj[x]
            if triples:
                available = {r for r in available if not any(r&x==(r|x)&a for a in chosen)}
            out = search(available, chosen+(x,), left-1)
            if out is not None:
                return out
    return search(set(edges),(),need)


def reference(T,need):
    # Literal sets, simultaneous forbidden triples and no clique search.
    from ortools.sat.python import cp_model as cp
    t = tuple(frozenset(members(a)) for a in T)
    assert legal(t)
    model = cp.CpModel()
    var = {e:model.new_bool_var(str(e)) for e in map(frozenset,combinations(range(3,17),3))
           if legal(t+(e,))}
    model.add(sum(var.values())==need)
    for a,b in combinations(var,2):
        if any(a&b==a&c==b&c for c in t):
            model.add(var[a]+var[b]<=1)
    for a,b,c in combinations(var,3):
        if a&b==a&c==b&c:
            model.add(var[a]+var[b]+var[c]<=2)
    s = cp.CpSolver()
    s.parameters.num_workers = 1
    s.parameters.random_seed = 4269
    status = s.solve(model)
    assert status in (cp.INFEASIBLE,cp.OPTIMAL)
    return status == cp.OPTIMAL


def replay(compare):
    if compare:
        import ortools
        print('OR-Tools',ortools.__version__,'workers 1 seed 4269, no wall cutoff')
    # Unforced ten-row control. Every row meets Y. A disjoint six-row
    # block fits on fresh labels in the same ambient set.
    control = tuple(cat()[71])
    assert 7 in control and all(7&a for a in control)
    witness = tuple(a<<6 for a in cat()[39])
    assert len(witness)==6 and not any(flowers(control+witness))
    added = find_extension(control,6)
    assert added is not None and legal(tuple(frozenset(members(a)) for a in control+added))
    if compare:
        assert reference(control,6)
    print('PASS unrestricted exterior at catalogue 71, size 16 attained')
    total, solutions, wrong = Counter(), Counter(), Counter()
    for m in (1,2):
        for tag,T in starts(m):
            total[tag] += int(T is not None)
            if T is None:
                continue
            need = 16-len(T)
            h = find_extension(T,need)
            if compare:
                assert reference(T,need)==(h is not None)
            if h is not None:
                assert legal(tuple(frozenset(members(a)) for a in T+h))
                if not solutions[tag]:
                    print('local survivor',tag,T+h)
                solutions[tag] += 1
            else:
                relaxed = find_extension(T,need,False)
                if relaxed is not None:
                    assert any(flowers(relaxed))
                    wrong[tag] += 1
    print('split positions, p at Y | starts | extensions to 16 | false positives omitting new triples')
    for tag,n in sorted(total.items()):
        print(tag,n,solutions[tag],wrong[tag])
    print('totals',sum(total.values()),sum(solutions.values()),sum(wrong.values()))
    assert (sum(total.values()),sum(solutions.values()),sum(wrong.values()))==(129,0,71)
    assert total[1,2,2,2] and total[2,2,2,3]
    assert solutions[1,2,2,2]==solutions[2,2,2,3]==0


if __name__=='__main__':
    replay('--compare' in sys.argv)
