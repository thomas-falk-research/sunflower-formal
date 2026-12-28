"""Exploratory unbounded-label root census. No new exclusion enters coverage.py."""
from collections import Counter
from functools import cache
from itertools import permutations, product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from cycles import literal, obstruction
from frontier import test
from roots import valid

FOUND = {((1,0,0),(0,3,3)), ((1,0,0),(1,3,3)), ((1,1,1),(3,3,3)),
         ((1,1,2),(1,1,2)), ((1,1,2),(1,1,3))}


def normal(t):
    names = {0:0}
    return tuple((p,names.setdefault(w,len(names))) for p,w in t)


@cache
def canonical(z,p):
    fields = min(normal(u) for u in permutations(zip(p,z)))
    return tuple(v for v,w in fields), tuple(w for v,w in fields)


def cases():
    grouped = Counter()
    for z in product(range(4),repeat=3):
        for p in product(range(4),repeat=3):
            if 1+sum(p)+sum(map(bool,z))>=8:
                q,u = canonical(z,p)
                grouped[u,q] += 1
    return sorted(grouped)


def search(z,p):
    n = max(z)+3
    fixed = (7,)+tuple(7^(1<<i)^(1<<(w+2)) for i,w in enumerate(z) if w)
    jobs = [(3,(i,)) for i,count in enumerate(p) for _ in range(count)]
    jobs += [(3,())]*(16-len(fixed)-len(jobs))
    return test(fixed,n,tuple(jobs))


def verify(F,expected):
    L = literal(F)
    assert len(set(L))==len(L)==16 and all(len(a)==3 for a in L)
    assert valid(L) and obstruction(L) and {0,1,2} in L
    assert valid([a|{101} for a in L])
    for a in L:
        p = tuple(sum(a&b=={x} for b in L) for x in sorted(a))
        z = []
        for x in sorted(a):
            hits = [next(iter(b-a))+1 for b in L if a&b==a-{x}]
            assert len(hits)<=1
            z.append(hits[0] if hits else 0)
        q,u = canonical(tuple(z),p)
        assert (u,q) in FOUND
        if a=={0,1,2}:
            assert (u,q)==expected


def cpp(inputs):
    with TemporaryDirectory() as t:
        path = Path(t)/'check16'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('check16.cpp')),
                        '-o',str(path)],check=True)
        args = ''.join(' '.join(map(str,z+p))+'\n' for z,p in inputs)
        return subprocess.run([str(path)],input=args,text=True,capture_output=True,check=True).stdout


def main():
    inputs = cases()
    assert len(inputs)==110
    path = Path('results/eight-numeric16.txt')
    if '--cpp' in sys.argv:
        new = cpp(inputs)
        if '--write' in sys.argv:
            path.write_text(new)
        assert new==path.read_text()
    output = iter(path.read_text().splitlines())
    found = set()
    totals = Counter()
    two = Counter()
    N=L=E=0
    for i,(z,p) in enumerate(inputs):
        witnesses = 0
        for line in output:
            code,*data = line.split()
            if code=='L':
                verify(list(map(int,data)),(z,p))
                witnesses += 1
            else:
                break
        assert code=='R' and len(data)==4
        pos,n,l,e = map(int,data)
        assert pos==i and n>=l>=e==witnesses
        N+=n
        L+=l
        E+=e
        ans,sol = search(z,p)
        assert ans==('exceptional' if e else 'split only' if l else 'no extension')
        if sol:
            verify(sol,(z,p))
            found.add((z,p))
        totals[ans] += 1
        if sum(map(bool,z))==2:
            two[ans] += 1
        print(i,z,p,ans,sorted(sol or []))
    assert not list(output) and found==FOUND
    assert totals=={'exceptional':5,'split only':8,'no extension':97}
    assert (N,L,E)==(387902,5904,51)
    print('PASS lexicographic vs numeric outcomes',dict(totals))
    print('Numeric order nodes, leaves, exceptional leaves',N,L,E)
    print('Exactly two replacements',dict(two))
    print('Each positive witness checked at every root')
    print('Exploratory only. No Coq coverage claim for these 110 tests.')


if __name__=='__main__':
    main()
