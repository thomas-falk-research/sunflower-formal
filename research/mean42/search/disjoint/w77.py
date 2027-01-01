"""Independent audit of the complete Wagner blow-up obstruction at order 77.

The broad relay test reproduces the external review's diagnostic. The Coq
proof needs only the specific relay and two paths in WTable, plus the new
common-point test. Check those tests on both orientations separately.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import gzip
import sys

if not __debug__:
    raise RuntimeError('assertions required')

FILE = Path(__file__).resolve().parents[2]/'results/disjoint-w77.csv.gz'
I = range(8)
N = [frozenset((i+j)%8 for j in (-1,1,4)) for i in I]


def independent(s):
    return all(not s & N[i] for i in s)


def complete(s,t):
    return all(t <= N[i] for i in s)


def joined(s,t):
    return not s & t and independent(s | t)


sets = [frozenset(i for i in I if mask >> i & 1) for mask in range(1,256)]
parts = [s for s in sets if independent(s)]
links = [(x,y) for x,y in product(parts,repeat=2) if joined(x,y)]
paths = [(p,a,b,q) for p,a in links for b,q in links
         if complete(p,b) and complete(a,q) and joined(a,b)]
assert len(paths)==192 and all(sum(map(len,v))==len(set.union(set(),*v)) for v in paths)
assert {s for s in parts if not any(s<t for t in parts)}=={
    frozenset((i,(i+2)%8,(i+5)%8)) for i in I}


def orbit(w):
    return {v[i:]+v[:i] for v in (w,w[::-1]) for i in I}


def slopes(r,k):
    if not k:
        if r==0:
            yield ()
        return
    for x in range(max(0,r-7*(k-1)), min(r,7)+1):
        for suffix in slopes(r-x,k-1):
            yield (x,)+suffix


def broad(size):
    if any(min(size[x] for x in path)>=11 for path in paths):
        return 'path11'
    forced = {(p,a) for p,a,b,q in paths if size[p]>=7 and min(size[a],size[b],size[q])>=11}
    twice = {(x,y) for x,y in links if size[y]>=11 or
             any(y==p and complete(x,a) for p,a in forced)}
    if any(size[a]+size[b]>=21 and (a,p) in twice and (a,b) in twice and
           (b,a) in twice and (b,q) in twice for p,a,b,q in paths):
        return 'propagation'
    return 'residual'


def strong(w,i):
    def wide(j):
        return w[j]>=9 and w[(j+4)%8]+min(w[(j-1)%8],w[(j+1)%8])>=11
    j=(i+2)%8
    return wide(i) and wide(j) and w[i]+w[j]>=19


def local(w):
    a,b,c,d,e,f,g,h=w
    if strong(w,0):
        if a+c>=21:
            return 'large'
        if strong(w,6):
            return 'double'
    if min(g,h,max(min(a+d,f),min(a,c+f)))>=11:
        return 'path'
    if min(e,f)>=7 and min(c,d,g,h,a+f,b+e)>=11:
        return 'relay'
    return ''


def audit():
    # Generate every ordered surplus vector. Recompute degrees from edges.
    classes=Counter()
    raw=0
    for s in slopes(15,8):
        w=tuple(4+s[i-1]+s[i]+s[(i+1)%8] for i in I)
        d=tuple(sum(w[j] for j in N[i]) for i in I)
        assert sum(w)==77 and d==tuple(x+27 for x in s)
        total=sum(x*y for x,y in zip(w,d))
        assert total%2==0
        raw+=1
        if total>=77*29:
            classes[min(orbit(w))]+=1
    print('Vectors before sum test, ordered survivors, orbits',raw,sum(classes.values()),len(classes))
    stages=Counter()
    high=Counter()
    exact=Counter()
    rows=['weights,orbit,min_degree,directed,alpha,review,rotation,test,reverse_rotation,reverse_test']
    for w,num in sorted(classes.items()):
        assert len(orbit(w))==num
        size={s:sum(w[i] for i in s) for s in parts}
        deg=[size[x] for x in N]
        directed=sum(x*y for x,y in zip(w,deg))
        assert min(deg)>=27 and max(size.values())<=34
        first=broad(size)
        stages[first]+=1
        if min(deg)>=28:
            high[first]+=1
        out=[' '.join(map(str,w)),num,min(deg),directed,max(size.values()),first]
        for v in (w,w[::-1]):
            hits=[local(v[i:]+v[:i]) for i in I]
            assert any(hits),v
            choice=next(t for t in ('large','double','path','relay') if t in hits)
            if first=='residual':
                assert choice in ('large','double')
            if v is w:
                exact[choice]+=1
            out.extend([hits.index(choice),choice])
        rows.append(','.join(map(str,out)))
    print('Broader path and propagation diagnostic',stages,'minimum degree 28 subset',high)
    print('Patterns in the proof, priority large, double, path, relay',exact)
    assert stages==dict(path11=5084,propagation=848,residual=22)
    assert high==dict(path11=62,propagation=7)
    assert exact['path']==24 and exact['relay']==2
    return '\n'.join(rows)+'\n'


if __name__=='__main__':
    data=audit().encode()
    if sys.argv[1:]==['--emit']:
        FILE.write_bytes(gzip.compress(data,mtime=0))
    else:
        assert not sys.argv[1:] and gzip.decompress(FILE.read_bytes())==data
