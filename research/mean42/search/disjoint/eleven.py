"""Small exact checks on the new cross-intersection bound and order-69 example."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError('assertions required')


def tails():
    # An edge of H covers G. With four edges of G and max degree two
    # there are at most six vertices used, including the covering pair.
    # A different two-cover cannot use a vertex off this support, since
    # one vertex alone hits at most two edges.
    edges = list(map(frozenset, combinations(range(6), 2)))
    def legal(g):
        return not any(a & b == a & c == b & c for a, b, c in combinations(g, 3))
    def covers(g):
        return [e for e in edges if all(e & f for f in g)]
    counts = {}
    for g in combinations(edges, 4):
        if not legal(g):
            continue
        n = len(covers(g))
        counts[n] = counts.get(n, 0) + 1
        assert n <= 2
    assert 2 in counts
    # Dropping degree two would invalidate the bound.
    star = edges[:4]
    assert not legal(star) and len(covers(star)) > 2
    print('Legal four-edge graphs on six labelled points by number of covers', sorted(counts.items()))


def missing():
    sizes = (14, 14, 14, 14, 13)
    indices = range(5)
    need = [sizes[i]+sizes[(i+2)%5]-21 for i in indices]
    def passes(m, a, b):
        return all(m[i-1]>=need[i-1]-a or m[i]>=need[i]-b for i in indices)
    # The cost can be clipped at need[i] without losing a feasible point.
    minima = [sum(need)]*3
    for m in product(*(range(n+1) for n in need)):
        rules = (passes(m, 1, 1), passes(m, 0, 1) and passes(m, 1, 0), passes(m, 0, 0))
        for j, works in enumerate(rules):
            if works:
                minima[j] = min(minima[j], sum(m))
    assert minima == [16, 19, 19], minima
    old = (0, 6, 5, 0, 5)
    new = (0, 7, 6, 0, 6)
    assert passes(old, 1, 1) and not passes(old, 0, 0)
    assert not (passes(old, 1, 0) and passes(old, 0, 1))
    assert passes(new, 0, 0) and sum(new)==minima[-1]
    print('Minimum missing edges for', sizes, 'old / two asymmetric / symmetric cuts', minima)
    # Turn the new example into an actual graph, deleting matchings.
    groups = [{(i, k) for k in range(n)} for i, n in enumerate(sizes)]
    vertices = set.union(*groups)
    graph = {x: {y for y in vertices if (x[0]-y[0])%5 in (2, 3)} for x in vertices}
    for i, n in enumerate(new):
        for k in range(1, n+1):
            x, y = (i, k), ((i+2)%5, k)
            graph[x].remove(y)
            graph[y].remove(x)
    assert all(19<=len(s)<=34 for s in graph.values())
    assert sum(map(len,graph.values()))>=1450
    assert all(x in graph[y] and not graph[x]&graph[y] for x in vertices for y in graph[x])
    # Every projected closed walk of length five travels in one direction.
    assert all(len(set(w))==1 for w in product((-2,2),repeat=5) if sum(w)%5==0)
    # Test even independent choices of the common-neighbor subsets.
    subsets = [{frozenset(graph[x]&graph[y]) for x in groups[i-2] for y in groups[(i+2)%5]}
               for i in indices]
    fixed = []
    for i in indices:
        assert groups[i] in subsets[i] and all(s<=groups[i] for s in subsets[i])
        fixed.append(all(len(s)+len(t)-sum(len(t-graph[v]) for v in s)<=21
                         for s in subsets[i] for t in subsets[(i+2)%5]))
    assert all(fixed[i-1] or fixed[i] for i in indices)
    print('Graph only', new, 'passes every cycle cut. Directed degree sum', sum(map(len,graph.values())))


if __name__=='__main__':
    tails()
    missing()
