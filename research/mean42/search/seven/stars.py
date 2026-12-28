"""Explore the local inequalities from limit.py. No global pruning uses these results.

For each row whose active split offers are UU, UW, V or X, choose an
exceptional centre. Seek its degree-16 link on the 17 other labels.
The optional comparison uses a literal-set CP-SAT formulation.
"""
from collections import Counter
from itertools import combinations, permutations, product
import sys
import time
import resource
from limit import block, key, cat
from extensions import flowers, mask, members, legal, reference, find_extension

R = range(4)
E = list(combinations(R,2))


def all_rows():
    names = block()
    for m in (1,2):
        for z in product(range(5),repeat=4):
            if any(v>1+max(z[:i],default=0) for i,v in enumerate(z)):
                continue
            data = []
            for i in range(m):
                other = z[:i]+z[i+1:]
                flags = tuple(j>=m for j in R if j!=i)
                fresh = bool(z[i]) and z[i] not in other
                matches = {}
                if any(other):  # all visible signals must be on
                    for Q in product(range(4),repeat=3):
                        name = names.get((key(Q,other,flags),fresh))
                        if name:
                            matches[Q] = name
                data.append(matches)
            if not all(data):
                continue
            for p in product(range(4),repeat=6):
                a,b,c,d,e,f = p
                Q = ((a,b,c),(a,d,e),(b,d,f),(c,e,f))
                group = ''.join(sorted(data[i].get(Q[i],'-') for i in range(m)))
                if group not in ('UU','UW','V','X'):
                    continue
                k = [1+sum(q)+sum(map(bool,z))-bool(z[i]) for i,q in enumerate(Q)]
                if min(k[m:])<8:
                    continue
                if any(i<m and z[i] and z[j] and z[i]!=z[j] and x>=2 and
                       (j<m or k[j]==8) for (i,j),x in zip(E,p)):
                    continue
                yield group,z,p


def select(group,z,p):
    # The first m points are split. Preserve this order of classes,
    # allowing permutations within each. We need only one test per row.
    m = len(group)
    cells = dict(zip(E,p))
    options = []
    for i in range(m,4):
        if not z[i]:
            continue
        for Y in permutations([j for j in R if j!=i]):
            if any((a<m)!=(v<m) for a,v in enumerate(Y)):
                continue
            P = tuple(cells[tuple(sorted((i,j)))] for j in Y)
            if P[0]!=2:
                continue
            names = {0:None}
            Z = tuple(names.setdefault(z[j],len(names)+2) for j in Y)
            w = names.setdefault(z[i],len(names)+2)
            if group in ('X','UW') and Z[1 if group=='X' else 0] is not None:
                continue
            options.append((m,Z,w,P))
    assert options
    return min(options,key=lambda t:t[3])


def starts(m,z,w,numbers,reverse=False):
    assert w>max(q for q in z if q is not None)
    fixed = (7,)+tuple(7^(1<<i)^(1<<q) for i,q in enumerate(z) if q is not None)
    cells = []
    for i,n in enumerate(numbers):
        options = [mask((i,a,b)) for a,b in combinations(range(3,17),2)
                   if (i>=m or w in (a,b)) and not any(flowers(fixed+(mask((i,a,b)),)))]
        cells.append([s for s in combinations(options,n) if not any(flowers(fixed+s))])
    if reverse:
        cells.reverse()

    def choose(T,seen,i):
        if i==3:
            yield tuple(sorted(T))
            return
        for P in cells[i]:
            nxt = seen
            for p in P:
                nxt |= p
            # Rename previously unused exterior vertices in order of
            # first cell. Leave all visible labels and w fixed.
            if nxt & (nxt+1) or any(flowers(T+P)):
                continue
            yield from choose(T+P,nxt,i+1)
    yield from choose(fixed,(1<<(w+1))-1,0)


def canonical(T,w):
    used = sorted(set().union(*(set(members(t)) for t in T))-set(range(w+1)))
    def image(perm):
        phi = dict(zip(used,perm))
        return tuple(sorted(mask(phi.get(x,x) for x in members(a)) for a in T))
    return min(map(image,permutations(used)))


def run(compare):
    if compare:
        import ortools
        print('OR-Tools',ortools.__version__,'workers 1 seed 4269, no cutoff')
    timer = time.monotonic()
    rows = list(all_rows())
    by_group = Counter(a for a,b,c in rows)
    print('Label words and cells',by_group)
    assert by_group==dict(UU=8,UW=4,V=69,X=42)
    cases = set(select(*row) for row in rows)
    assert len(cases)==17
    control = tuple(cat()[71])
    h = find_extension(control,6)
    assert h and legal(tuple(frozenset(members(a)) for a in control+h))
    if compare:
        assert reference(control,6)
    print('PASS unrestricted exterior control to 16',control+h)
    total = good = bogus = orbits = 0
    for args in sorted(cases,key=str):
        initial = list(starts(*args))
        w = args[2]
        classes = {canonical(t,w) for t in initial}
        assert classes=={canonical(t,w) for t in starts(*args,reverse=True)}
        orbits += len(classes)
        total += len(initial)
        count = wrong = 0
        for t in initial:
            assert legal(tuple(frozenset(members(a)) for a in t))
            n = 16-len(t)
            added = find_extension(t,n)
            if compare:
                assert reference(t,n)==(added is not None)
            if added is not None:
                assert legal(tuple(frozenset(members(a)) for a in t+added))
                count += 1
                print('local extension',t,added)
            else:
                weak = find_extension(t,n,False)
                if weak is not None:
                    assert not legal(tuple(frozenset(members(a)) for a in weak))
                    wrong += 1
        print(args,'starts',len(initial),'orbits',len(classes),'extensions',count,
              'false positives',wrong,flush=True)
        good += count
        bogus += wrong
    print('Totals',total,'orbits',orbits,'extensions',good,'false positives',bogus)
    assert (total,orbits,good,bogus)==(485,388,0,118)
    if compare:
        print('PASS literal-set solver comparison. Seconds',round(time.monotonic()-timer,3),
              'maxrss KiB',resource.getrusage(0).ru_maxrss)


if __name__=='__main__':
    run('--compare' in sys.argv)
