"""Match literal mask systems via their point degrees and pair codegrees."""
from collections import Counter
from pathlib import Path
from itertools import combinations
import re,sys
from tickets import points

here=Path(__file__).resolve().parent

def sets(K):
    return set(map(points,K))

def data(G):
    d=Counter(x for r in G for x in r)
    p=Counter(frozenset(v) for r in G for v in combinations(r,2))
    return {x:(d[x],sorted((d[y],p[frozenset((x,y))]) for y in d if y!=x)) for x in d},p

def iso(A,B):
    a,u=data(A)
    b,v=data(B)
    if sorted(a.values())!=sorted(b.values()):
        return
    n=len(a)
    assert set(a)==set(b)==set(range(n))
    order=sorted(a,key=lambda i:list(a.values()).count(a[i]))
    def walk(m):
        if len(m)==n:
            if {frozenset(m[x] for x in r) for r in A}==B:
                yield tuple(m[x] for x in range(n))
            return
        i=order[len(m)]
        for j in b:
            if b[j]!=a[i] or j in m.values():
                continue
            if all(u[frozenset((x,i))]==v[frozenset((y,j))] for x,y in m.items()):
                yield from walk({**m,i:j})
    yield from walk({})

def read(s):
    return [sets(list(map(int,w.split(';')))) for w in re.findall(r'\[([0-9;]+)\]',s)]

def matches():
    book=read((here/'Guards13.v').read_text())
    leaves=[]
    for n in range(1,19):
        line=next(l for l in (here/f'Order{n:02}.v').read_text().splitlines() if l.startswith('Definition ends'))
        leaves.extend(read(line))
    assert len(book)==217 and len(leaves)==46
    assigned=set()
    witness=[]
    for B in leaves:
        group=[]
        for i,A in enumerate(book):
            p=next(iso(A,B),None)
            if p is not None:
                assert i not in assigned
                group.append((i,p))
                assigned.add(i)
        assert group
        witness.append(group[0])
    assert assigned==set(range(217))
    print('Matched every one of',len(leaves),'leaves to the table and all',len(book),'records to unique leaves')
    return witness

def source():
    return ('Require Export CensusPaths Residual13.\nImport ListNotations. Local Open Scope nat_scope.\n'
            'Definition matches13 : list (nat * list nat) := [\n' +
            ';\n'.join(' ('+str(i)+',['+';'.join(map(str,p))+'])' for i,p in matches())+'].\n')

if __name__=='__main__':
    out=here/'Identify.v'
    s=source()
    if sys.argv[1:]==['--write']:
        out.write_text(s)
    else:
        assert s==out.read_text()
