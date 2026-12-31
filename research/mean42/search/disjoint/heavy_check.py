"""Independent enumeration and integer price replay for the 11212 AB class."""
from collections import Counter
from itertools import combinations
from functools import cache
from math import comb
from fractions import Fraction
import gzip
import csv
import json
from bundle_check import mask, price
from verify_prices import BASE, generate, points, shape, good, score, rejects

if not __debug__:
    raise RuntimeError('assertions required')


def universe():
    f, T = generate('11212')
    V = set().union(*f)
    assert V == set(range(13))
    A,B = f[:2]
    C = [t for t in T if not (A|B) & t]
    assert len(C) == 21 and min(map(len,C)) == 3
    # Five fresh labels suffice. Unlike the discovery procedure this
    # includes gapped labels and every order of first appearance.
    U = [t | set(z) for t in C for z in combinations(range(13,18),4-len(t))]
    assert len(set(U)) == len(U) == 53
    adj = [set() for _ in U]
    for i,j in combinations(range(len(U)),2):
        p=(U[i],U[j])
        if not all(good(s,*p) for s in f):
            continue
        assert U[i] & U[j]
        if any((q:=shape(g+p)) and score(q)<score('11212') for g in combinations(f,3)):
            continue
        adj[i].add(j)

    def visit(chosen, pending):
        if len(chosen)==5:
            yield frozenset(mask(r) for r in chosen)
            return
        for i in pending:
            left = pending & adj[i]
            if len(left)+len(chosen)<4:
                continue
            if all(good(U[i],s,t) for s,t in combinations(chosen,2)):
                yield from visit(chosen+(U[i],),left)

    # A pentagon has no triangle. Since U is pairwise intersecting in
    # every surviving group, no cycle can involve three of its members.
    return tuple(map(mask,f)),set(map(mask,T)),set(visit((),set(range(len(U)))))


def generators(f, T):
    for i,j in [(2,3),(13,14),(14,15),(15,16),(16,17)]:
        @cache
        def flip(t,i=i,j=j):
            return mask(i if x==j else j if x==i else x for x in points(t))
        assert set(map(flip,f)) == set(f) and set(map(flip,T))==T
        yield flip


def account(cases, generators, data):
    remaining=cases.copy()
    counts=[]
    for g, r in data:
        S=frozenset(g)
        assert len(g)==5 and S in remaining
        orbit=[S]
        remaining.remove(S)
        for h in orbit:
            for p in generators:
                u=frozenset(map(p,h))
                assert u in cases
                if u in remaining:
                    remaining.remove(u)
                    orbit.append(u)
        k=max(g).bit_length()-13
        # Relabel embeddings from five to ten exterior points by choosing
        # the k-element exterior support. The fibre is equinumerous.
        size=Fraction(len(orbit)*comb(10,k),comb(5,k))
        assert size.denominator==1
        counts.append((len(orbit),int(size)))
    assert not remaining
    return counts


def main():
    f,T,cases = universe()
    data=json.loads(gzip.decompress((BASE/'disjoint-heavy11212.json.gz').read_bytes()))
    group = list(generators(f,T))
    counts=account(cases,group,data)
    assert sum(x for x,_ in counts)==len(cases)
    reference = list(csv.DictReader((BASE/'disjoint-heavy-five.csv').open()))
    assert reference[0]['type']=='11212' and reference[0]['edge']=='0'
    assert sum(y for _,y in counts)==int(reference[0]['five_groups'])
    print('11212 AB orbits',len(data),'on five labels',len(cases),
          'on ten labels',sum(y for _,y in counts),flush=True)
    rejects(lambda: account(cases,group,data[:-1]))
    rejects(lambda: account(cases,group,[data[0]]+data))
    tests=0
    left=Counter()
    for (g, r),(x,y) in zip(data,counts,strict=True):
        if r is None:
            left['orbits']+=1
            left['five']+=x
            left['ten']+=y
        else:
            tests+=price('11212',f,T,13,g,r)
    g,r=next((g,r) for g,r in data if r)
    rejects(lambda: price('11212',f,T,13,g,[r[0],r[1]+1,*r[2:]]))
    print('Prices',len(data)-left['orbits'],'projections',tests,'remaining',dict(left))
    print('PASS missing, duplicated and altered price controls')


if __name__=='__main__':
    main()
