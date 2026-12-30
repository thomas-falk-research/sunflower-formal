"""Literal replay for 11222 without a cycle ordering assumption."""
from itertools import combinations, product
from collections import Counter
from math import comb
from mincheck import good, shape

if not __debug__:
    raise RuntimeError('assertions required')

G = tuple(map(frozenset, ((0,6,7,8),(0,1,9,10),(1,2,3,11),(2,3,4,5),(4,5,6,7))))
A,B,C,D,E = G
W = frozenset(range(12))
assert W == frozenset().union(*G) and shape(G)=='11222'
two = {frozenset((i,j)) for i,j in product((2,3),(6,7))}
three = {p|{8} for p in two}
goal = {'11111','11112','11113','11122','11212','12122'}

def test(t):
    k = len(t)
    if k:
        i,j = sorted(t)[:2]
        u = t | frozenset(range(12,16-k))
        F = G + (u,)
    else:
        F = G
    assert all(len(p)==4 for p in F) and all(good(*abc) for abc in combinations(F,3))
    if not k:
        meet = [A,B,C]
        through = [(4,),(5,),(0,6,7),(0,9,10),(1,2,3),(1,9,10),(2,3,11),(6,7,8)]
        cells = [(C,(2,11)), (C,(3,11))]
        bonus = [B,B]
        targets = two | three
        rate = 3
    elif k==2:
        meet = [A,B,C,u]
        through = [(2,3,11),(6,7,8),(i,4,5,11),(4,5,j,8),D,E]
        cells = []
        bonus = [A,C]
        targets = set()
        rate = 3
    else:
        meet = [A,B,C,E,u]
        through = [(1,2,3),(1,9,10),(2,3,11),(6,7,8),(4,5,13-j,8),(1,5-i,9,10),E]
        cells = [(A,(0,)),(E,(4,5))]
        bonus = []
        targets = two
        rate = 4
    V = frozenset().union(*F)
    assert set(meet+bonus)<=set(F)
    assert all(len(set(p))==len(p) and set(p)<=V for p in through)
    assert all(len(set(p))==len(p) and r in F and set(p)<=r for r,p in cells)
    expense = 50*len(meet)+sum({1:20,3:2,4:1}[len(p)] for p in through)
    expense += sum({1:10,2:3}[len(p)] for _,p in cells)
    need = rate*69+len(bonus)
    assert expense < need
    counts=Counter()
    misses=set()
    for d in range(5):
        for X in combinations(sorted(V),d):
            q=frozenset(X)
            pay=sum(bool(r&q) for r in meet)+sum(set(p)<=q for p in through)
            pay+=sum(r&q==set(p) for r,p in cells)
            if pay>=rate+bonus.count(q):
                counts['covered']+=1
            elif q&W in targets:
                counts['next']+=1
                misses.add(q&W)
            elif any(not good(a,b,q) for a,b in combinations(F,2)):
                counts['flower']+=1
            elif any(shape(four+(q,)) in goal for four in combinations(F,4)):
                counts['choice']+=1
            else:
                raise AssertionError((t,q,pay))
    assert sum(counts.values())==sum(comb(len(V),d) for d in range(5))
    if not k:
        assert misses==targets
    print(''.join(map(str,sorted(t))) or 'entry', len(V), expense, need,
          *(counts[x] for x in ('covered','next','flower','choice')), sum(counts.values()))

if __name__=='__main__':
    print('pivot points expense need covered next flower choice total')
    test(frozenset())
    for p in sorted(two|three,key=lambda t:(len(t),sorted(t))):
        test(p)
