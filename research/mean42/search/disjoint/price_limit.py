"""An exact obstruction to direct pricing in a single 11212 cell."""
from itertools import combinations
from verify_prices import generate, good, points, shape, score
from triangle_check import eligible
from bundle_check import mask

if not __debug__:
    raise RuntimeError('assertions required')

# A feasible integer vector in the relaxation at a fixed planting.
# The masks are projections onto 0 through 18, not proposed members.
VECTOR = [
    22,259,282,328,337,450,515,538,664,848,1105,1155,1408,1545,2272,2322,2328,
    2570,2818,2824,4417,4512,4625,4688,4865,4928,5132,6156,6240,7172,8840,
    9236,9536,12321,16412,16433,17537,17728,32865,33096,34368,34822,65550,
    65712,66120,67136,81923,131248,132116,132226,132609,135201,262256,262786,
    263552,263808,264195,264198,
]


def check():
    seeds, traces = generate('11212')
    t = frozenset([2,5])
    assert t in traces and not any(t <= s for s in seeds)
    two_triangles = [t | set(edge) for start in (13,16)
                     for edge in combinations(range(start,start+3),2)]
    assert eligible('11212',tuple(map(mask,seeds)),list(map(mask,two_triangles)))
    planted = seeds + tuple(two_triangles)
    W = set().union(*planted)
    assert W==set(range(19))
    extras = tuple(map(points,VECTOR))
    rows = planted+extras
    assert len(rows)==len(set(rows))==69
    # Test each single extension against every planted pair and quartet.
    for q in extras:
        assert q <= W and len(q)<=4 and q & set(range(13)) in traces
        r = q | set(range(19,23-len(q)))
        assert all(good(a,b,r) for a,b in combinations(planted,2))
        assert all(not (w:=shape(four+(r,))) or score(w)>=score('11212')
                   for four in combinations(planted,4))

    # Every generator available to an unconditioned QuadPrice bid.
    for k,cap in [(1,20),(3,2),(4,1)]:
        for p in combinations(W,k):
            assert sum(set(p)<=q for q in rows)<=cap
    for s in planted:
        assert sum(bool(s&q) for q in rows)<=50
        for k,cap in [(1,10),(2,3)]:
            for p in combinations(s,k):
                assert sum(s&q==set(p) for q in rows)<=cap

    # A concrete collision, wholly within W, preventing joint realization.
    collision = next(triple for triple in combinations(rows,3)
                     if all(len(q)==4 for q in triple) and not good(*triple))
    print('11212 six occurrences of trace 36, direct prices admit 69,',
          'fully visible forbidden triple',list(map(mask,collision)))


if __name__=='__main__':
    check()
