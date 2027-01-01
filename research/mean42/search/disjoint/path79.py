"""Independent finite checks for the hand argument in Path79.md."""
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise RuntimeError('assertions required')


def independent(edges, k, n):
    return [set(s) for s in combinations(range(n), k)
            if all(not {x, y}.issubset(s) for x, y in edges)]


def graph():
    # 0,1 and 2,3 are the induced edges. Vertices 4..7 are the four corners.
    base = [(0, 1), (2, 3)]
    for i, (x, y) in enumerate(product(range(2), range(2, 4)), 4):
        base += [(x, i), (y, i)]
    assert independent(base, 4, 8) == [set(range(4, 8))]
    one = base + [(4, 7)]
    assert not independent(one, 4, 8)
    full = one + [(5, 6)]
    neighborhoods = [{y for y in range(8) if (x, y) in full or (y, x) in full}
                     for x in range(8)]
    assert all(len(s) == 3 for s in neighborhoods)
    assert all(s in neighborhoods for s in independent(full, 3, 8))
    # Relabel the cycle in intersection order.
    I = range(5)
    edges = [(i, (i+2)%5) for i in I]
    masks = [s for n in range(3) for s in independent(edges, n, 5)]
    assert len(masks) == 11
    for s in masks:
        for t in masks:
            if not s:
                assert any(not set(e) & t for e in edges)
            if len(s)==1:
                i,=s
                near = s | {j for j in I if (j-i)%5 in (2,3)}
                assert any(not set(e) & near for e in edges)
    print('Eight-vertex and cycle tests passed, including the missing-edge control')


def sizes():
    I = range(5)
    histogram = Counter()
    for e in product(range(-2, 3), repeat=5):
        q = -sum(e[i]*e[i-1] for i in I)
        assert q <= 12
        if sum(e) or q < 0:
            continue
        p = [16-e[i-1]-e[(i+1)%5] for i in I]
        assert sum(p) == 80 and min(p) >= 12 and max(p) <= 20
        assert all(p[i-2]+p[(i+2)%5] == 32+e[i] for i in I)
        assert sum(p[i]*p[i-2] for i in I) == 1280+q
        histogram[q] += 1
    # Independently count all possible class sizes before requiring enough edges.
    direct = Counter()
    for p in product(range(12, 21), repeat=5):
        if sum(p) != 80:
            continue
        if all(30 <= p[i]+p[i-1] <= 34 for i in I):
            q = sum(p[i]*p[i-2] for i in I)-1280
            if q >= 0:
                direct[q] += 1
    assert direct == histogram and max(direct)==12
    # For every diagonal pair of groups try all admissible edge deletion budgets.
    for x, y in product(range(12,21),repeat=2):
        for m in range(13):
            if x+y-m < 23:
                continue
            n = max(0, m-(y-12))
            assert 0<=n<=m and x-n>=11 and y-(m-n)>=12
    for good in product(range(2),repeat=5):
        if not any(good[i] and good[i-1] for i in I):
            assert sum(40 if g else 22 for g in good) < 160-12
    print('All 3125 degree deviations checked. Ordered size profiles by edge budget',
          sorted(histogram.items()), 'total', sum(histogram.values()))


def cross():
    # x,y count the two complementary pairs on one side, z,t on the other.
    def possible(x,y,z,t,cap):
        if x+z>6 or y+t>6 or x*t or y*z:
            return False
        return not ((x+z)*(y+t) and max(x+z,y+t)>cap)
    def options(cap):
        return {(x+y,z+t) for x,y,z,t in product(range(7),repeat=4)
                if possible(x,y,z,t,cap)}
    def reaches(states):
        return any(sum(a)>=12 and sum(b)>=12 for choice in product(states,repeat=3)
                   for a,b in [zip(*choice)])
    S=options(4)
    assert all(a+b<=8 for a,b in S)
    assert {(a,b) for a,b in S if a+b==8} == {(0,8),(8,0)}
    assert not reaches(S)
    assert reaches(options(5))  # the bound of four matters
    print('All 2401 square counts checked. Weakening four to five admits 12 + 12')


def test69():
    # A graph test of circuit_cut, never a candidate set family.
    I=range(5)
    p=(14,14,14,14,13)
    groups=[[(i,k) for k in range(n)] for i,n in enumerate(p)]
    vertices=sum(groups,[])
    need=[p[i]+p[(i+2)%5]-22 for i in I]
    # For the designated cycle each group is its full class. The successful
    # diagonals must cover the edges of the index cycle.
    cover = [bits for bits in product(range(2),repeat=5)
             if all(bits[i] or bits[i-1] for i in I)]
    cost,chosen=min((sum(x*y for x,y in zip(bits,need)), bits) for bits in cover)
    assert cost==16
    def graph(bits):
        g={u:{v for v in vertices if (u[0]-v[0])%5 in (2,3)} for u in vertices}
        for i in I:
            if bits[i]:
                for k in range(1,need[i]+1):
                    u,v=(i,k),((i+2)%5,k)
                    g[u].remove(v)
                    g[v].remove(u)
        assert all(19<=len(g[u])<=34 for u in vertices)
        assert sum(map(len,g.values()))>=1450
        assert all(u in g[v] and not g[u]&g[v] for u in vertices for v in g[u])
        # Each missing bipartite graph is a matching. A stable set with two
        # vertices in one group cannot contain a vertex at distance two.
        # The two neighboring groups are themselves joined except a matching.
        assert max(p)*2<=34
        for i in I:
            for u in groups[i]:
                for j in ((i+2)%5,(i-2)%5):
                    assert len(set(groups[j])-g[u])<=1
        # Representatives with index zero remain adjacent to all allowed groups.
        for i in I:
            assert set(groups[i])==g[(i-2)%5,0]&g[(i+2)%5,0]
        return g

    def test_cycles(g):
        # Any 5-cycle in the graph projects to a 5-step closed walk on C5.
        # Each step has the same sign. Its common-neighbor groups are subsets
        # of the five original groups. Enumerate all possible such subsets for
        # each position independently, a superset of the true joint domain.
        assert all(len(set(w))==1 for w in product((-2,2),repeat=5) if sum(w)%5==0)
        subsets=[{frozenset(g[x]&g[y]) for x in groups[i-2] for y in groups[(i+2)%5]}
                 for i in I]
        fixed=[]
        for i in I:
            j=(i+2)%5
            assert all(s<=set(groups[i]) for s in subsets[i])
            fixed.append(all(len(s)+len(t)-sum(len(t-g[v]) for v in s)<=22
                             for s in subsets[i] for t in subsets[j]))
        # Checks both orientations. On failure the five representatives
        # with index zero give an actual violating cycle in these two tests.
        return all(fixed[i] or fixed[i-1] for i in I)
    complete=graph((0,)*5)
    reduced=graph(chosen)
    assert not test_cycles(complete) and test_cycles(reduced)
    assert sum(len(complete[u]-reduced[u]) for u in vertices)==2*cost
    print('Order 69 graph controls: complete rejected, 16 missing edges pass all cycle cuts')
    print('Class sizes',p,'missing edge counts',tuple(x*y for x,y in zip(chosen,need)))


if __name__=='__main__':
    graph()
    sizes()
    cross()
    test69()
