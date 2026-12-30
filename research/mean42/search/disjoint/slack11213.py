"""A two-unit slack test for the extremal choice 11213. Exact integers only."""
from collections import Counter
from itertools import combinations, permutations
from math import comb, perm
from mincheck import generate
from tickets import catalogue
from ceiling import build, profiles

if not __debug__:
    raise RuntimeError('assertions required')

seed = (225, 771, 1038, 2076, 240)
triples = (769, 28, 1044, 1048)
slots = (0, 1, 8, 9)
allow = (9, 8, 8, 8)

def price(t):
    return sum(bool(t & r) for r in seed[:4]) + sum((t & q)==q for q in triples)

def mask(t):
    return sum(1 << x for x in t)

def injections(G):
    # Exhaust the preimage of the eight visible points and every injection
    # there. All other labels go to distinct exterior points.
    n = len(set().union(*G))
    assert n == 6 and set().union(*G)==set(range(n))
    for k in range(n+1):
        for labels in combinations(range(n), k):
            for images in permutations([1<<x for x in range(12) if x not in slots], k):
                h = [0]*n
                for x,y in zip(labels, images):
                    h[x] = y
                yield h

def direct(G, costs):
    counts = [Counter() for _ in slots]
    n = 0
    for h in injections(G):
        n += 1
        traces = [sum(h[y] for y in t) for t in G]
        for i,x in enumerate(slots):
            if len(G)<=allow[i]:
                continue
            a = 1 << x
            if x==0 and seed[0]-a not in traces:
                continue
            if x==1 and seed[2]-a not in traces:
                continue
            loss = 0
            for u in traces:
                loss += costs.get(u | a, 99)
                if loss>2:
                    break
            if loss<=2:
                counts[i][loss] += 1
    assert n==sum(comb(6,k)*perm(8,k) for k in range(7))
    return counts, n

def recurse(G, F, pool, x):
    # Cross-check with ordinary sets. Map each successive point to a new
    # exterior point or an unused visible point. Check each completed row.
    X = set().union(*F)
    targets = [frozenset(t) for t in [(0,8,9),(2,3,4),(2,4,10),(3,4,10)]]
    def charge(t):
        return sum(bool(r & t) for r in F[:4])+sum(u<=t for u in targets)-3
    costs = {t:charge(t) for t in pool}
    costs.update({t:0 for t in F})
    fixed = {r for r in F if r & F[1]=={x}}
    order = sorted(set().union(*G), key=lambda y:-sum(y in t for t in G))
    batches = [[t for t in G if max(map(order.index,t))==i] for i in range(len(order))]
    seen = Counter()
    def walk(d, left, need, loss):
        if len(d)==len(order):
            if not need:
                seen[loss] += 1
            return
        for v in left | {None}:
            a = {**d,order[len(d)]:v}
            missing, total = need, loss
            for t in batches[len(d)]:
                r = frozenset({x} | {a[y] for y in t if a[y] is not None})
                total += costs.get(r, 99)
                if total>2:
                    break
                missing = missing - {r}
            else:
                walk(a, left-{v}, missing, total)
    walk({}, X-F[1], fixed, 0)
    return seen

def adjusted_scores():
    pairs = list(combinations(range(4),2))
    totals, best, without_discount = Counter(), Counter(), Counter()
    for z,m,p in profiles(build()):
        h = sum(map(bool,z))
        base = 1+h+sum(p)
        k = [1+h-bool(z[j])+sum(t for t,q in zip(p,pairs) if j in q) for j in range(4)]
        # At most one of the m marked cells can retain a ninth free row.
        # A cell with index >=m obeys the old unmarked quota.
        bonus = int(m>0)
        bound = base+8*m+bonus+sum(6 if t>=10 else 7 for t in k[m:])
        totals[m] += 1
        best[m] = max(best[m],bound)
        without_discount[m] = max(without_discount[m],base+8*m+bonus+7*(4-m))
    assert [best[m] for m in range(5)] == [47]*5
    assert max(without_discount.values())>47
    print('By mark count, profiles, adjusted maximum, without unmarked discount')
    for m in range(5):
        print(m,totals[m],best[m],without_discount[m])
    return max(best.values())

def main():
    F,T = generate('11213')
    assert tuple(map(mask,F))==seed and mask(slots)==seed[1]
    assert len(T)==559 and len(set(T))==559
    costs = {mask(t):price(mask(t))-3 for t in T}
    assert Counter(costs.values())=={0:300,1:256,2:3}
    base = sum(map(price,seed))
    bound = 4*50+4*2
    slack = bound-base-3*(69-5)
    assert base==14 and slack==2
    print('Trace excess histogram',sorted(Counter(costs.values()).items()),'slack',slack)
    costs.update({t:0 for t in seed})
    print('Index, degree, slot, injection counts with excess 0, 1, 2')
    assert [i for i,G in enumerate(catalogue) if len(G)>=9]==[70,71]
    for i in [70,71]:
        G = catalogue[i]
        counts,n = direct(G,costs)
        print('Partial injections',n)
        for j,x in enumerate(slots):
            if len(G)<=allow[j]:
                continue
            c = counts[j]
            assert c == recurse(G,F,T,x)
            assert all(not c[w] or len(G)<=allow[j]+w for w in range(3))
            print(i,len(G),x,*(c[w] for w in range(3)))
    maximum = adjusted_scores()
    assert 3*50+maximum+4*2 < base+3*64
    print('Adjusted price upper',3*50+maximum+4*2,'required',base+3*64)

if __name__=='__main__':
    main()
