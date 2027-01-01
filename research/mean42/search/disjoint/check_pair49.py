"""Independent set-based checker for the extension certificate.
Generate relabelings by transpositions. Test the covers, without using
the emitting program, by finding a forbidden pair for every uncovered trace.
"""
from collections import Counter
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from tickets import catalogue

if not __debug__:
    raise RuntimeError('assertions required')

DATA=Path(__file__).resolve().parents[2]/'results/disjoint-pair49.json'


@cache
def sets(n):
    return tuple(frozenset(t) for k in range(5) for t in combinations(range(n),k))


@cache
def decode(x):
    assert type(x)==int and 0<=x<4096
    return frozenset(i for i in range(12) if x&(1<<i))


def orbit(g):
    seen={frozenset(g)}
    todo=list(seen)
    while todo:
        f=todo.pop()
        for i in range(5):
            swap={i:i+1,i+1:i}
            h=frozenset(frozenset(swap.get(x,x) for x in t) for t in f)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return seen


def universe():
    for j in (9,10):
        for h in orbit(catalogue[j+61]):
            for m in range(64):
                label=sorted(decode(m))+list(range(6,12-m.bit_count()))
                h1=frozenset(frozenset(label[x] for x in t) for t in h)
                for i in range(9,j+1):
                    yield i,j,m.bit_count(),h1


def charge(cover,rows):
    cost=0
    for t in cover:
        assert 1<=len(t)<=4
        left=(0,20,6,2,1)[len(t)]-sum(t.issubset(r) for r in rows)
        assert left>=0
        cost+=left
    return cost


def check(info):
    i,j,k,b,kind,value,collection=info
    h=tuple(map(decode,b))
    g=tuple(catalogue[i+61])
    assert len(h)==len(set(h))==j and len(g)==i
    L=frozenset().union(*g,*h)
    assert L==frozenset(range(12-k))
    t=tuple(map(decode,collection))
    assert len(t)==len(set(t)) and all(p<=L for p in t)
    if kind=='empty':
        assert not any(not x&y for x in g for y in h)
        assert frozenset() in t and all(len(p)==3 for p in t if p)
        assert value==charge([p for p in t if p],g+h)<=2
    else:
        assert value==charge(t,g+h)
        if kind=='all':
            assert value<40
        else:
            assert kind=='short' and value<{18:18,19:15,20:14}[i+j]
    # Bucket the second group by its trace on w. For a matching
    # first trace, disjoint differences give a sunflower.
    for w in sets(len(L)):
        if kind=='short' and len(w)>3:
            continue
        if w in t or (kind!='empty' and any(p<=w for p in t)):
            continue
        hits={}
        for y in h:
            hits.setdefault(y&w,[]).append(y-w)
        assert any((x-w).isdisjoint(v) for x in g for v in hits.get(x&w,())),(info,w)
    return i,j,k,frozenset(h)


def run():
    data=json.loads(DATA.read_text())
    needed=set(universe())
    assert len(needed)==len(data['rows'])==9216
    counts=Counter()
    for row in data['rows']:
        needed.remove(check(row))
        counts[row[4]]+=1
    assert not needed
    assert counts=={'all':8628,'short':576,'empty':12}
    print('Checked every cover and alignment',sorted(counts.items()))
    missing={i for i,g in enumerate(catalogue) if len(g)>=6}
    for i,cost,v in data['transversals']:
        missing.remove(i)
        g=catalogue[i]
        t=list(map(decode,v))
        L=frozenset().union(*g)
        assert all(p<=L for p in t)
        for w in sets(len(L)):
            if all(w&x for x in g):
                assert any(p<=w for p in t)
        assert charge(t,g)==cost<=23
    assert not missing
    print('Every transversal of size at most four covered, cost at most 23')
    first=next(x for x in data['rows'] if x[4]=='all' and x[-1] and x[-2]>0)
    for delta in [first[:5]+[first[5]+1,first[-1]],first[:5]+[0,[]],
                  first[:3]+[first[3][:-1]]+first[4:]]:
        try:
            check(delta)
        except AssertionError:
            continue
        raise AssertionError('mutated certificate accepted')
    print('Rejected wrong cost, missing cover and truncated second group')


if __name__=='__main__':
    run()
