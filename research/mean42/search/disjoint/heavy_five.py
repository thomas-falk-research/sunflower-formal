"""Exhaust heavy-edge local plantings using labelled exterior points.

Every pair of common neighbors must intersect. Thus an earlier induced
five-cycle can involve at most two of these neighbors. Sunflowers need
tests on at most three of them. No sample or global feasibility claim.
"""
from itertools import combinations, combinations_with_replacement
from math import comb
import sys
import csv
from mincheck import generate, shape, score, good

if not __debug__:
    raise RuntimeError('assertions required')

TYPES = ['11212', '11112', '11111']


def mask(xs):
    return sum(1 << i for i in xs)


def run(name, edge, slots=10, tiny=False):
    f, raw = generate(name)
    n = len(set().union(*f))
    core = sorted((t for t in raw if not t & (f[edge] | f[(edge+1)%5])), key=mask)
    if tiny:
        core = sorted(core,key=lambda t:(len(t),mask(t)))[:4] + core[-4:]
    ext = range(n, n+slots)
    rows = [t | set(extra) for t in core for extra in combinations(ext, 4-len(t))]
    ids = {q:i for i,q in enumerate(rows)}
    assert len(ids) == len(rows)
    full = (1 << len(rows))-1
    through = [sum(1 << i for i,q in enumerate(rows) if p in q) for p in range(n+slots)]
    adjacent = [0]*len(rows)
    third = [[0]*len(rows) for _ in rows]
    sig = [tuple(len(t & r) for r in f) for t in rows]
    ok = {}
    for i, j in combinations(range(len(rows)),2):
        a, b = rows[i],rows[j]
        k = a & b
        if not k or any(not good(a,b,s) for s in f):
            continue
        key = (sig[i],sig[j],len(k))
        if key not in ok:
            ok[key] = all(not (u := shape(g+(a,b))) or score(u)>=score(name)
                          for g in combinations(f,3))
        if not ok[key]:
            continue
        adjacent[i] |= 1 << j
        adjacent[j] |= 1 << i
        # C completes the sunflower exactly when it contains k and
        # misses the symmetric difference of A and B.
        bad = full
        for p in k:
            bad &= through[p]
        for p in a ^ b:
            bad &= ~through[p]
        third[i][j] = third[j][i] = full ^ bad

    def lifts(traces, used, picked):
        if not traces:
            yield picked, 1
            return
        t = traces[0]
        for old in range(5-len(t)):
            fresh = 4-len(t)-old
            ways = comb(slots-used, fresh)
            if not ways:
                continue
            for subset in combinations(range(n,n+used),old):
                i = ids[t | set(subset) | set(range(n+used,n+used+fresh))]
                if any(not (adjacent[i] >> j & 1) for j in picked):
                    continue
                if len(picked) == 2 and not (third[picked[0]][picked[1]] >> i & 1):
                    continue
                for group, count in lifts(traces[1:],used+fresh,picked+(i,)):
                    yield group, ways*count

    # Mark three of the five. The first three traces are sorted.
    # Count their row orders and divide out every marking at the end.
    triples = stranded = total = 0
    for traces in combinations_with_replacement(core,3):
        factor = {1:1,2:3,3:6}[len(set(traces))]
        for (i,j,k), multiplicity in lifts(traces, 0, ()):
            mult = factor*multiplicity
            triples += mult
            remaining = (adjacent[i] & adjacent[j] & adjacent[k] &
                         third[i][j] & third[i][k] & third[j][k])
            count = 0
            while remaining:
                x = remaining.bit_length()-1
                remaining ^= 1 << x
                count += (remaining & adjacent[x] & third[i][x] & third[j][x] & third[k][x]).bit_count()
            if not count:
                stranded += mult
            total += mult * count
    assert triples % 6 == stranded % 6 == total % 60 == 0
    if tiny:
        def allowed(g):
            h = f+tuple(rows[i] for i in g)
            if not all(good(*v) for v in combinations(h, 3)):
                return False
            return all(not (u := shape(v)) or score(u)>=score(name) for v in combinations(h,5))
        valid = {g for g in combinations(range(len(rows)),3) if allowed(g)}
        covered = set()
        count = 0
        for g in combinations(range(len(rows)),5):
            if all(h in valid for h in combinations(g,3)):
                assert allowed(g)
                covered.update(combinations(g,3))
                count += 1
        assert (len(valid),len(valid-covered),count)==(triples//6,stranded//6,total//60)
    return name,edge,len(core),len(rows),triples//6,stranded//6,total//60


def orbits(name):
    # Explicit dihedral symmetries of the cyclic edge weights.
    left = set(range(5))
    while left:
        i = min(left)
        orbit = {((a*i+b)%5) for a in (1,-1) for b in range(5)
                 if all(name[(a*j+b)%5]==name[j] for j in range(5))}
        assert orbit <= left
        yield i, ''.join(map(str,sorted(orbit)))
        left -= orbit


def main():
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['type','edge','traces','full_rows','triples','stranded_triples','five_groups','edge_orbit'])
    for name in TYPES:
        for i, orbit in orbits(name):
            run(name,i,slots=2,tiny=True)
            out.writerow([*run(name,i),orbit])
            sys.stdout.flush()


if __name__ == '__main__':
    main()
