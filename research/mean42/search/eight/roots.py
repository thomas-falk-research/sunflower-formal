"""Independent link search and bounded controls.

Order triples as increasing lists, lexicographically (not by Coq's masks).
Anonymous names appear after every name in the dictionary. A newly used
name cannot make the former minimum larger than a remaining triple when
assigned first to that minimum. The literal controls below also test this
reduction against unrestricted, named enumeration on small domains.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError('enable assertions')


def bits(t):
    return sum(1<<i for i in t)


def valid(F):
    return all(not (a&b==b&c==c&a) for a,b,c in combinations(F,3))


@cache
def choices(t,n,limit):
    base,anchor = t
    size = 3-len(anchor)
    out = []
    for j in range(min(limit-n,size)+1):
        for q in combinations(range(base,n),size-j):
            row = anchor+q+tuple(range(n,n+j))
            out.append((row,bits(row),n+j))
    return out


def solve(F,n,cells,limit=64):
    # The default is above the largest possible number of names in
    # these tests, even if every slot introduced three new vertices.
    assert len(set(F))==len(F) and valid(F)
    assert all(x.bit_length()<=n for x in F)
    jobs = [slot for slot,count in cells for _ in range(count)]
    stats = Counter()
    def rec(T,k,i,last):
        stats['nodes'] += 1
        if i==len(jobs):
            return T
        same = i>0 and jobs[i]==jobs[i-1]
        for row,x,m in choices(jobs[i],k,limit):
            if same and row<=last:
                continue
            stats['offers'] += 1
            if x in T or any(x&a==x&b==a&b for a,b in combinations(T,2)):
                continue
            sol = rec((x,)+T,m,i+1,row)
            if sol:
                return sol
    sol = rec(T=F,k=n,i=0,last=())
    if sol:
        assert len(sol)==len(F)+len(jobs) and valid(sol) and len(set(sol))==len(sol)
    return sol,stats


def task(d,second,r,s,i,j,u):
    k = 2+r+s+i+j+u
    return ((7,22),5,[((3,(0,2)),r),((3,(0,1)),s),((4,(0,3)),i),
                      ((4,(1,3)) if second else (3,(1,)),j),
                      ((3,(2,)),u),((3,()),d-k)])


def twins(d,u):
    return ((7,14),4,[((3,(0,2)),1),((3,(0,)),3),((3,(1,)),3),
                      ((3,(2,)),u),((3,()),d-9-u)])


def small():
    count = yes = both = 0
    for n in range(5,9):
        L = [frozenset(t) for t in combinations(range(n),3)]
        for mode in (0,1):
            for r,s,i,j in product(range(2),range(2),range(3),range(3)):
                for u in (0,1):
                    # Include the empty-root cell with count 0 or 1.
                    F,K,cells = task(2+r+s+i+j+u,mode,r,s,i,j,0)
                    required = [frozenset(y for y in range(n) if t>>y&1) for t in F]
                    pool = [[A for A in L if A.intersection(range(b))==set(trace)]
                            for (b,trace),v in cells if v]
                    counts = [v for _,v in cells if v]
                    def brute(S,index):
                        if index==len(pool):
                            return True
                        for W in combinations(pool[index],counts[index]):
                            Q = S+list(W)
                            if len(set(Q))==len(Q) and valid(Q) and brute(Q,index+1):
                                return True
                        return False
                    good = brute(required,0)
                    found = bool(solve(F,K,cells,n)[0])
                    assert good==found
                    assert good==bool(solve(F,K,cells[::-1],n)[0])
                    count += 1
                    yes += int(good)
                    both += int(good and mode and i and j>0)
    assert 0<both<yes<count
    print('PASS named literal enumeration, both slot orders',count,'positive',yes,'negative',count-yes)


def archive():
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'seven'))
    from stars import all_rows, select
    old = list(all_rows())
    seen = set(select(*row) for row in old)
    assert len(old)==123 and len(seen)==17
    projected = []
    for m,z,w,p in sorted(seen,key=str):
        a = next(i for i in range(m) if p[i]>=2 and z[i]!=None and z[i]!=w)
        assert p[a]==2 and a in (0,1) and z[2]!=None
        projected.append((int(z[1-a]!=None),p[1-a],p[2]))
    data = Path('proof/Rooted.v').read_text().split('Definition old_starts')[1].split('Lemma old_limits')[0]
    formal = [tuple(map(int,a)) for a in re.findall(r'\((\d),(\d),(\d)\)',data)]
    assert projected==formal
    print('PASS 123 old rows including',Counter(g for g,z,p in old),
          '17 selected tests, projections match Rooted.old_starts in order')


def main():
    small()
    archive()
    tests = [('degree-16',task(15,False,0,0,2,3,3)),
             ('degree-15',task(14,True,1,1,2,2,2)),('twin',twins(15,3))]
    for name,args in tests:
        witness,_ = solve(*args)
        assert witness
        rows = [frozenset(i*101+17 for i in range(x.bit_length()) if x>>i&1) for x in witness]
        assert valid(rows[::-1])
        print('PASS',name,'lowered by one, literal witness',sorted(witness))
    for d,second in [(16,False),(15,True)]:
        total = Counter()
        for r,s,i,j,u in product(range(2),range(2),(2,3),range(4),range(4)):
            if 2+r+s+i+j+u<d-7:
                continue
            args = task(d,second,r,s,i,j,u)
            witness,stats = solve(*args)
            assert not witness,(args,witness)
            total.update(stats)
            total['roots'] += 1
        print('PASS',d,'second split',second,'no extension',dict(total),flush=True)
    total = Counter()
    for u in range(4):
        witness,stats = solve(*twins(16,u))
        assert not witness
        total.update(stats)
    print('PASS twin test, four counts',dict(total))


if __name__=='__main__':
    main()
