"""One nine-triple test and four row tests obstruct a lower uniform debit.

This is a diagnostic on local inequalities only. These tests need not be
jointly realizable. Coq proves the arithmetic implication of the five tests.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'named'))
from certificate import cat, components, key

if not __debug__:
    raise RuntimeError('enable assertions')


def block():
    h = cat()[70]
    assert h==[7,11,21,26,28,38,41,44,49]
    H = [{v+1 for v in range(6) if a>>v&1} for a in h]
    marked = {2,3,4,5,6}
    cells = list(components(H,marked))
    for A in H:
        assert any(len(A&B)==2 and marked.intersection(B-A) for B in H)
    # Keep ordinary where fresh is impossible and choose the fresh
    # offer elsewhere. Each minimum is at most the chosen price.
    U,V,W,X = cells[0],cells[4],cells[8],cells[3]
    assert len(set(cells))==4 and Counter(cells)==Counter({U:4,V:2,W:1,X:2})
    assert [u[1] for u in (U,V,W,X)]==[False,True,True,True]
    print('Block 70, marks',sorted(marked),'all signals on, 4U+2V+W+2X')
    for letter,c in zip('UVWX',(U,V,W,X)):
        print(letter,c)
    return {c:l for l,c in zip('UVWX',(U,V,W,X))}


def row(names,m,z,p,expected):
    assert m in (1,2) and len(p)==6 and all(0<=x<=3 for x in p)
    Q = [[0]*4 for _ in range(4)]
    forced = set()
    for (i,j),a in zip(combinations(range(4),2),p):
        Q[i][j] = Q[j][i] = a
        if i<m and z[i] and z[j] and z[i]!=z[j] and a>1:
            assert j>=m
            forced.add(j)
    terms = []
    for i in range(4):
        other = [j for j in range(4) if j!=i]
        labels = tuple(z[j] for j in other)
        k = 1 + sum(Q[i]) + sum(bool(v) for v in labels)
        if i>=m:
            assert k-int(i in forced)>=8
        else:
            assert k>=3 and any(labels)  # flag every present label
            sig = key(tuple(Q[i][j] for j in other),labels,tuple(j>=m for j in other))
            fresh = bool(z[i]) and z[i] not in labels
            terms.append(names[sig,fresh])
    assert ''.join(terms)==expected
    print('Row',m,z,p,'+'.join(terms),'<=',4-m,'p')


def arithmetic():
    with TemporaryDirectory() as tmp:
        src = Path(tmp)/'PriceLimit.v'
        src.write_bytes(Path(__file__).with_name(src.name).read_bytes())
        r = subprocess.run(['coqc',src.name],cwd=tmp,text=True,capture_output=True,check=True)
        assert not r.stderr and 'Closed under the global context' in r.stdout and 'Axioms:' not in r.stdout
        print(r.stdout.strip())
        c = subprocess.run(['coqchk','-bytecode-compiler','yes','PriceLimit'],
                           cwd=tmp,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
        assert 'Checking library: PriceLimit\n' in c.stdout
        assert c.stdout.rstrip().endswith('Modules were successfully checked')
        print('PASS recursive coqchk PriceLimit, libraries',c.stdout.count('Checking library:'))


if __name__=='__main__':
    names = block()
    row(names,2,(1,1,2,3),(2,1,2,1,2,3),'UU')
    row(names,2,(0,1,2,3),(2,1,2,2,2,3),'UW')
    row(names,1,(1,2,3,4),(1,2,2,1,2,2),'V')
    row(names,1,(1,0,2,3),(2,2,2,1,1,3),'X')
    arithmetic()
