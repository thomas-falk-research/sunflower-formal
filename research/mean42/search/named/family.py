"""Mask-based separation and named incidence records. No optimizer required."""
from itertools import combinations as subsets


def mask(row):
    return sum(1 << x for x in row)


def members(s):
    return tuple(x for x in range(s.bit_length()) if s >> x & 1)


def flowers(rows):
    # a, b and c are distinct masks. Their common core may be empty.
    for i, a in enumerate(rows):
        for j in range(i + 1, len(rows)):
            b = rows[j]
            core = a & b
            for c in rows[j+1:]:
                if (a | b) & c == core:
                    yield a, b, c


def obstruction(star, x):
    bit = 1 << x
    for a, b in subsets(star, 2):
        if a & b == bit:
            for c in star:
                if (a & c) != bit and (b & c) != bit:
                    return a, b, c
    return None


def snapshot(rows, n):
    """Full named system indexed by all labels in range(n), unused ones allowed."""
    rows = tuple(rows)
    points = range(n)
    stars = {x: tuple(a for a in rows if a >> x & 1) for x in points}
    e = {x: obstruction(h, x) for x, h in stars.items()}
    links = {x: tuple(sorted(a ^ (1 << x) for a in h)) for x, h in stars.items()}
    d = {x: len(h) for x, h in stars.items()}
    # Recover each directed pair through its first endpoint's own link.
    graph = {(x, y): tuple(t ^ (1 << y) for t in h if t >> y & 1)
             for x, h in links.items() for y in points if y != x}
    q = {p: len(g) for p, g in graph.items()}
    hist = {x: tuple(tuple(y for y in points if y != x and q[x, y] == j)
                     for j in range(7)) for x in points}
    repl = {(x, y, z): tuple(t ^ (1 << z) for t in graph[x, y] if t >> z & 1)
            for x, y, z in subsets(points, 3)}
    r = {t: len(g) for t, g in repl.items()}
    value = sum(j*j for j in d.values()) - sum(j*j for j in q.values())//2
    value += sum(j*j for j in r.values()) - len(rows)
    return dict(d=d, links=links, graph=graph, q=q, hist=hist, repl=repl, r=r,
                exceptional=tuple(x for x in points if e[x]), M=value)
