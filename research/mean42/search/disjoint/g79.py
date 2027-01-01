"""Independent exact checks for the proof, plus a graph-only order-78 control."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('assertions required')

I = range(5)


def frame():
    base = [(0,1),(2,3),(0,4),(0,5),(1,6),(1,7),(2,4),(2,6),(3,5),(3,7),(4,7)]
    full = base+[(5,6)]
    neighborhoods = [{v for v in range(8) if (u,v) in full or (v,u) in full} for u in range(8)]
    triples = []
    for bits in product((0,1), repeat=8):
        s = {i for i, bit in enumerate(bits) if bit}
        if any(x in s and y in s for x,y in base):
            continue
        assert len(s)<=3
        if {0,3}<=s and 6 not in s:
            assert len(s)<=2
        if {5,6}<=s or len(s)<3:
            continue
        assert neighborhoods.count(s)==1
        i = neighborhoods.index(s)
        other = {0:(2,3),1:(2,3),2:(0,1),3:(0,1),4:(5,6),7:(5,6),5:(4,7),6:(4,7)}
        assert s.isdisjoint(other[i])
        triples.append(i)
    assert sorted(triples)==list(range(8))
    assert 4*29-79>34 and 3*29-79>3*79-8*29
    assert max(21*u+5*(5-u) for u in range(6))==105<79*2
    print('Checked all 256 frame masks, including all eight replacements')


def profiles():
    # Enumerate sizes directly, in contrast with the Coq enumeration of potential degrees.
    covers = [bits for bits in product((0,1), repeat=5) if all(bits[i] or bits[i-1] for i in I)]
    chosen = {(i, (i+2)%5, (i+3)%5) for i in I}
    assert all(any(all(c[i] for i in mask) for mask in chosen) for c in covers)
    counts = Counter()
    survivors = []
    for p in product(range(11,22),repeat=5):
        if sum(p)!=79:
            continue
        counts['sum'] += 1
        d = tuple(p[(i+2)%5]+p[i-2] for i in I)
        if min(d)<29 or max(d)>34:
            continue
        counts['degrees'] += 1
        budget = (sum(a*b for a,b in zip(p,d))-79*31)//2
        if budget<0:
            continue
        counts['average'] += 1
        cost = tuple(p[i]+p[(i+2)%5]-21 for i in I)
        for bits in covers:
            m = tuple(x*y for x,y in zip(bits,cost))
            if sum(m)>budget:
                continue
            counts['covered_pairs'] += 1
            if any(m[i]+m[i-2]>p[i]*(d[i]-29) for i in I):
                continue
            counts['local_pairs'] += 1
            # Locate tight P,B and test even the largest possible loss on A,Q.
            paths = []
            for i, sign in product(I, (1,-1)):
                a,b,c,q = [(i+j*sign)%5 for j in range(4)]
                r,s = (a,b) if sign==1 else (c,q)
                if min(p[a]-12,p[b]-14,p[c]-14,p[q]-11)<0:
                    continue
                if p[a]*(d[a]-29)-m[(a-2 if sign==1 else a)]>p[c]-9:
                    continue
                if m[s]+budget-sum(m)>p[b]+p[q]-25:
                    continue
                paths.append((a,b,c,q))
            assert paths
            survivors.append(dict(sizes=p,potential=d,budget=budget,minima=m,paths=paths))
    assert len(survivors)==20
    selected = {s['sizes'] for s in survivors if s['minima'][1]==s['minima'][4]==0}
    assert selected=={(12,18,16,14,19),(12,18,15,15,19),(16,18,12,19,14),(15,18,12,19,15)}
    print('Size profiles, then (profile,cover) pairs',dict(counts))
    print('Every remaining pair supplies a path. Fixed orientation',sorted(selected))
    return {'counts':dict(counts),'survivors_before_extension':survivors}


def incidence():
    # Count rows with zero, one, or at least two meetings. Check all weak
    # compositions up to the largest group size at order 79.
    for n in range(14,22):
        for z in range(n+1):
            for o in range(n-z+1):
                if o+2*(n-z-o)<=n-9 and z<=10:
                    assert z>=9 and z+o-9>=4
    legal = [v for v in product((0,1),repeat=4) if all(a or b for a,b in combinations(v,2))]
    assert min(map(sum,legal))==3 and 3*14>4*10
    # The three-choice heuristic alone leaves room when A has size 14.
    assert 2*14<=3*10
    print('Four choices force at least 42 incidences against capacity 40')


def graph78():
    p = (16,16,16,15,15)
    m = (12,0,11,11,0)
    groups = [{(i,k) for k in range(p[i])} for i in I]
    g = {x: groups[x[0]-2] | groups[(x[0]+2)%5] for x in set.union(*groups)}
    for i,n in enumerate(m):
        for k in range(1,n+1):
            x,y = (i,k),((i+2)%5,k)
            g[x].remove(y)
            g[y].remove(x)
    assert all(x in g[y] and not g[x]&g[y] for x in g for y in g[x])
    assert sum(map(len,g.values()))>=78*30 and min(map(len,g.values()))>=29
    assert max(map(len,g.values()))<=34
    for i in I:
        # At most one non-neighbor per vertex on either diagonal.
        for j in ((i+2)%5, (i-2)%5):
            assert all(len(groups[j]-g[x])<=1 for x in groups[i])
        assert sum(len(groups[(i+2)%5]-g[x]) for x in groups[i])==m[i]
    # If an independent set uses two members of a group, only the two
    # adjacent groups remain. They are completely joined except a matching.
    assert max(p)*2==32 and all(not g[x]&groups[1] for x in groups[0])
    # Every four-group path has one diagonal whose missing matching
    # leaves size sum minus losses <=20. This persists on ALL subsets.
    fixed = [p[i]+p[(i+2)%5]-m[i]<=20 for i in I]
    assert all(fixed[i] or fixed[i-1] for i in I)
    print('Order 78 graph control',p,m,'minimum degree',min(map(len,g.values())),
          'directed degree sum',sum(map(len,g.values())))


if __name__=='__main__':
    frame()
    data=profiles()
    incidence()
    graph78()
    result=Path(__file__).resolve().parents[2]/'results/disjoint-g79-options.json'
    if sys.argv[1:]==['--emit']:
        result.write_text(json.dumps(data,indent=2)+'\n')
    else:
        assert not sys.argv[1:] and result.read_text()==json.dumps(data,indent=2)+'\n'
