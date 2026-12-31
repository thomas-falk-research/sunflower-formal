"""Independent replay of the upper and lower passes for edge AB of 11212.

Run heavy_check first to verify the base universe and its prices.
No solver, floating point or discovery normalizer is used here.
"""
from functools import cache
from itertools import combinations
import gzip
import json
from verify_prices import BASE, generate, points, rejects
from bundle_check import mask, price

if not __debug__:
    raise RuntimeError('assertions required')

V = (1 << 13)-1


def read(name):
    return json.loads(gzip.decompress((BASE/('disjoint-heavy'+name+'.json.gz')).read_bytes()))


@cache
def flip(t):
    return mask(3 if x == 2 else 2 if x == 3 else x for x in points(t))


def signature(g):
    # Record a partition of the rows with an exterior point. Each block
    # carries the actual visible triples. Equal blocks retain multiplicity.
    def code(rows):
        blocks = {r & ~V for r in rows if r & ~V}
        return (tuple(sorted(r for r in rows if r <= V)),
                tuple(sorted(tuple(sorted(r & V for r in rows if r & x)) for x in blocks)))
    return frozenset([code(g),code(tuple(map(flip,g)))])


def catalog(groups, core, m):
    keys = set()
    for g in groups:
        assert len(g)==len(set(g))==m
        assert all(type(r) is int and r.bit_count()==4 and r & V in core for r in g)
        key = signature(g)
        assert key not in keys
        keys.add(key)
    return keys


def children(groups, core, active):
    # Work on all m+1 named labels, even when some names are unused.
    # Fix a representative of the first m rows. Every extra row uses
    # at most one more name. Try every label and every visible four-set.
    result = set()
    for g in groups:
        m = len(g)
        assert max(g) < 1 << (13+m)
        for t in core:
            for e in combinations(range(13,14+m),4-t.bit_count()):
                x = t | mask(e)
                if x in g:
                    continue
                if all(signature((*s,x)) in active for s in combinations(g,m-1)):
                    result.add(signature((*g,x)))
    return result


def check():
    seeds, traces = generate('11212')
    f = tuple(map(mask,seeds))
    T = set(map(mask,traces))
    AB = f[0] | f[1]
    assert set(map(flip,f))==set(f) and set(map(flip,T))==T and flip(AB)==AB
    core = {r for r in T if not r & AB}
    assert len(core)==21 and all(3<=t.bit_count()<=4 for t in core)
    bottom = read('11212')
    active = catalog([g for g,r in bottom if r is None],core,5)
    book = read('-descent')
    assert sorted(book)==['5','6','7','8']
    for m in range(5,9):
        groups = [g for g,r in book[str(m)]]
        assert catalog(groups,core,m)==active
        if m==5:
            rejects(lambda: catalog(groups[:-1]+[groups[0]],core,m))
        active = children(groups,core,active)
        print('Subsets',m,len(groups),'next',len(active),flush=True)
    assert not active
    control = False
    for m in range(8,4,-1):
        remaining = set()
        tests = 0
        for g, r in book[str(m)]:
            if r is None:
                remaining.add(signature(g))
                continue

            def prior(q):
                if q & AB:
                    return False
                assert q & V in core and 3<=q.bit_count()<=4
                x = q if q.bit_count()==4 else q | (1 << max(g).bit_length())
                assert x not in g
                return signature((*g,x)) not in active

            tests += price('11212',f,T,13,g,r,prior)
            if not control:
                try:
                    price('11212',f,T,13,g,r)
                except AssertionError:
                    control = True
        active = remaining
        print('Descent',m,'priced',len(book[str(m)])-len(active),
              'projections',tests,'remaining',len(active),flush=True)
    assert control
    print('PASS duplicate group and missing upper-level exclusion controls')


if __name__=='__main__':
    check()
