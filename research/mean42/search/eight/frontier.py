"""Five test inequalities and a local extension experiment for e=8.

No row or column in this diagnostic is assumed to come from a family.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory
from cycles import literal, obstruction
from roots import choices, valid
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'named'))
from certificate import cat, components, key

if not __debug__:
    raise RuntimeError('enable assertions')

R = range(4)
E = list(combinations(R,2))
EXAMPLES = {
    'C': ((0,0,0,1),(2,2,2,1,3,3)),
    'B': ((0,0,1,2),(1,2,2,1,3,3)),
    'DD': ((0,0,1,2),(2,2,1,1,2,3)),
    'AA': ((1,1,2,3),(2,1,1,1,1,2)),
}


def block():
    h = cat()[68]
    assert h==[7,11,21,26,28,38,41,49]
    H = [{v+1 for v in range(6) if a>>v&1} for a in h]
    marked = {2,3,4,5,6}
    assert valid(H) and all(a&b for a,b in combinations(H,2))
    assert all(sum(x in s for s in H)<5 for x in marked)
    cells = list(components(H,marked))
    names = {cells[i][0]:l for i,l in zip((0,3,5,6),'ABCD')}
    assert ''.join(names[u] for u,fresh in cells)=='AAABBCDD'
    print('Block 68, marks',sorted(marked),'all degree 16, S <= 3A+2B+C+2D')
    for u,l in names.items():
        print(l,u)
    return names


def rows(names):
    for z in product(range(5),repeat=4):
        if any(v>1+max(z[:i],default=0) for i,v in enumerate(z)):
            continue
        others = [z[:i]+z[i+1:] for i in R]
        for m in [1,2]:
            if any(z[i] and z[i] not in others[i] for i in range(m)):
                continue  # ordinary prices only
            keys = [{p:names.get(key(p,others[i],tuple(j>=m for j in R if j!=i)))
                     for p in product(range(4),repeat=3)} for i in range(m)]
            caps = [1 if i<m and z[i] and z[j] and z[i]!=z[j] else 3 for i,j in E]
            for p in product(*(range(k+1) for k in caps)):
                a,b,c,d,e,f = p
                if not keys[0][a,b,c]:
                    continue
                cells = ((a,b,c),(a,d,e),(b,d,f),(c,e,f))
                letters = ''.join(keys[i][cells[i]] or '-' for i in range(m))
                if letters not in EXAMPLES:
                    continue
                k = [1+sum(cells[i])+sum(map(bool,others[i])) for i in R]
                if min(k)<3 or min(k[m:])<8:
                    continue
                if any(all(others[i][:2]) and not others[i][2] and cells[i][:2]==(3,3)
                       for i in range(m,4)):
                    continue
                yield letters,z,p


def project(m,z,p,x):
    # Encode the other three named points by bits 0,1,2. When present,
    # the replacement for x is bit 3. Split neighbours then force it.
    others = [i for i in R if i!=x]
    q = [p[E.index(tuple(sorted((x,j))))] for j in others]
    names = {z[x]:3} if z[x] else {}
    fixed = [7]
    for i,j in enumerate(others):
        if z[j]:
            h = names.setdefault(z[j],3+len(names))
            fixed.append(7^(1<<i)^(1<<h))
    jobs = [(4,(i,3)) if i<m and z[x] else (3,(i,)) for i,v in enumerate(q) for _ in range(v)]
    k = len(fixed)+len(jobs)
    assert 8<=k<=16
    return tuple(fixed),3+len(names),tuple(jobs+[(3,())]*(16-k))


@cache
def test(F,n,jobs):
    assert len(set(F))==len(F) and n+3*len(jobs)<=64
    if not valid(F):
        return 'seed',None
    leaves = 0
    def rec(T,k,index,last):
        nonlocal leaves
        if index==len(jobs):
            L = literal(T)
            assert len(set(L))==16 and valid(L)
            leaves += 1
            if obstruction(L):
                return T
            return None
        same = index and jobs[index-1]==jobs[index]
        for row,x,m in choices(jobs[index],k,64):
            if same and row<=last:
                continue
            if x in T or any(x&a==x&b==a&b for a,b in combinations(T,2)):
                continue
            s = rec((x,)+T,m,index+1,row)
            if s:
                return s
    sol = rec(F,n,0,())
    return ('exceptional' if sol else 'split only' if leaves else 'no extension'),sol


def arithmetic():
    with TemporaryDirectory() as tmp:
        src = Path(tmp)/'Barrier.v'
        src.write_bytes(Path(__file__).with_name(src.name).read_bytes())
        r = subprocess.run(['coqc',src.name],cwd=tmp,text=True,capture_output=True,check=True)
        assert not r.stderr and 'Closed under the global context' in r.stdout and 'Axioms:' not in r.stdout
        print(r.stdout.strip())
        c = subprocess.run(['coqchk','-bytecode-compiler','yes','Barrier'],
                           cwd=tmp,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
        assert 'Checking library: Barrier\n' in c.stdout
        assert c.stdout.rstrip().endswith('Modules were successfully checked')
        print('PASS recursive coqchk Barrier, libraries',c.stdout.count('Checking library:'))


def main():
    names = block()
    cases = list(rows(names))
    for t,(z,p) in EXAMPLES.items():
        assert (t,z,p) in cases
        print('Row',z,p,'+'.join(t),'<=',4-len(t),'p')
    print('Terms and tests',Counter(t for t,z,p in cases),flush=True)
    seen = {}
    counts = Counter()
    for t,z,p in cases:
        m = len(t)
        tests = [project(m,z,p,x) for x in range(m,4)]
        for item in tests:
            if item not in seen:
                seen[item] = len(seen)
                kind,sol = test(*item)
                print('Test',seen[item],item[:2],list(Counter(item[2]).items()),kind,sorted(sol or []),flush=True)
        codes = [seen[s] for s in tests]
        verdicts = [test(*s)[0] for s in tests]
        verdict = next((v for v in ('seed','no extension','split only') if v in verdicts),'survives')
        counts[t,verdict] += 1
        print('Case',t,z,p,codes,verdict)
    print('Outcomes',sorted(counts.items()))
    assert len(cases)==109 and len(seen)==59
    assert counts=={('AA','no extension'):2,('B','no extension'):30,
                    ('B','split only'):3,('C','no extension'):72,('DD','no extension'):2}
    arithmetic()


if __name__=='__main__':
    main()
