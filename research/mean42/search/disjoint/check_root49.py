"""Independent replay adding one row at a time. Does not assume triangle or fork bundles."""
from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path

from ranking import scores

if not __debug__:
    raise RuntimeError('assertions required')

I=range(4)
PAIRS=list(combinations(I,2))
ROOT=15
FILE=Path(__file__).resolve().parents[2]/'results/disjoint-root49.json'


def canon(s,p,z):
    def reorder(o):
        names={0:0}
        return (tuple(s[i] for i in o),
                tuple(p[PAIRS.index(tuple(sorted((o[i],o[j]))))] for i,j in PAIRS),
                tuple(names.setdefault(z[i],len(names)) for i in o))
    return min(reorder(o) for o in permutations(I))


def bits(t):
    assert len(set(t))==len(t)
    return sum(1<<i for i in t)


def sig(f):
    # Each label's incidence counts within each root cell recover all
    # rows. A two-edge cell is determined by its degree-two center. With
    # three edges each of the three vertices has degree two. Reconstruct
    # and compare explicitly before using the permutation invariant.
    labels=range(4,max(f).bit_length())
    fields=[tuple(sorted(a&ROOT for a in f if (a>>i)&1)) for i in labels]
    assert all(fields)
    out=[ROOT]
    for t in range(16):
        if t.bit_count() not in (2,3):
            continue
        v={i:r.count(t) for i,r in zip(labels,fields) if t in r}
        if not v:
            continue
        if t.bit_count()==3:
            assert len(v)==1 and sum(v.values())==1
            out.append(t|bits(v))
        elif len(v)==2:
            out.append(t|bits(v))
        else:
            assert len(v)==3
            out.extend(t|(1<<i)|(1<<j) for i,j in combinations(v,2) if max(v[i],v[j])==2)
    assert sorted(out)==sorted(f)
    return tuple(sorted(fields))


def check_record(s,p,h,record):
    f=[bits(r) for r in record['rows']]
    assert ROOT in f and len(set(f))==len(f)
    assert all(a.bit_count()==4 for a in f)
    assert all(not (a&b==a&c==b&c) for a,b,c in combinations(f,3))
    assert all(not (a&b==1<<i and s[i]>=8) for a,b in combinations(f,2) for i in I)
    assert [sum((a&ROOT)==bits(t) for a in f) for t in PAIRS]==list(p)
    assert sum((a&ROOT).bit_count()==3 for a in f)==h
    cut=record['cut']
    if cut['kind']=='cover':
        i=cut['point']
        assert i in I and s[i]<8
        triples=[bits([i]+t) for t in cut['pairs']]
        assert all(t.bit_count()==3 and t&ROOT==1<<i for t in triples)
        cost=sum(2-sum((a&t)==t for a in f) for t in triples)
        assert cost==cut['cost']<s[i]
        # Try every exterior triple on the used labels plus three
        # fresh labels, without relying on the generator's tracings.
        for e in combinations(range(4,max(f).bit_length()+3),3):
            x=bits(e)|(1<<i)
            if not any((x&t)==t for t in triples):
                assert any(a&b==a&x==b&x for a,b in combinations(f,2))
    else:
        assert cut['kind']=='support'
        g=set()
        for i,j in cut['edges']:
            assert i!=j and min(s[i],s[j])>=9
            g.update([i,j])
            def seen(x,a):
                support=0
                for b in f:
                    if b&(1<<x):
                        support|=b
                return a&~ROOT&~support==0
            assert any(a&ROOT==ROOT-(1<<i)-(1<<j) and seen(i,a) and seen(j,a) for a in f)
        assert len(cut['edges'])==2 and len(g)==3 and max(s[i] for i in g)==10
    return sig(f)


def leaves(s,p,h,counts):
    forbidden={1<<i for i in I if s[i]>=8}
    pairs=[bits(t) for t,n in reversed(list(zip(PAIRS,p))) for _ in range(n)]
    def extend(tasks,f,k):
        if not tasks:
            counts['leaves']+=1
            yield sig(f)
            return
        t=tasks[0]
        for i in range(4,k+1):
            a=t|(1<<i)
            for j in (range(i+1,max(k,i+1)+1) if t.bit_count()==2 else [None]):
                x=a if j is None else a|(1<<j)
                counts['tested additions']+=1
                if x in f or any(x&b in forbidden for b in f):
                    continue
                if any(x&b==x&c==b&c for b,c in combinations(f,2)):
                    continue
                yield from extend(tasks[1:],f+[x],max(k,x.bit_length()))
    for missing in combinations(I,h):
        yield from extend([ROOT^(1<<i) for i in missing]+pairs,[ROOT],4)


def run():
    data=json.loads(FILE.read_text())
    original=Counter(canon(s,p,z) for n,q,s,p,z in scores() if n==50 and q=='open')
    assert len(original)==24 and sum(original.values())==219
    assert sorted({(s,p) for s,p,z in original})==[(tuple(d['singletons']),tuple(d['pairs'])) for d in data]
    counts=Counter()
    for d in data:
        s,p,h=d['singletons'],d['pairs'],d['triples']
        assert sum(s)+sum(p)+h==49
        saved={check_record(s,p,h,r) for r in d['records']}
        rebuilt=set(leaves(s,p,h,counts))
        assert saved==rebuilt,(s,p,h,len(saved),len(rebuilt))
        counts['distinct signatures']+=len(saved)
    print('219 labeled records, 24 classes, 21 shapes after freeing triple labels')
    print('Independent one-row extension',counts)


if __name__=='__main__':
    run()
