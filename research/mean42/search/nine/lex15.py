"""Unbounded-label cross-check in lexicographic order, using literal root
intersections. Compare histograms and feasible task sets, not multiplicities
of first-occurrence labellings under the two different orders."""
from collections import Counter
from itertools import combinations, product, permutations
from pathlib import Path
import sys
from retain import read
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'eight'))
from cycles import literal,obstruction
from roots import valid,choices

def normal(z,p):
    def rename(order):
        names={0:0}
        return tuple((p[i],names.setdefault(z[i],len(names))) for i in order)
    return min(map(rename,permutations(range(3))))

def shape(L,r):
    cells=[sum(a&r=={x} for a in L) for x in sorted(r)]
    hues=[]
    for x in sorted(r):
        extra=[next(iter(a-r))+1 for a in L if r&a==r-{x}]
        assert len(extra)<=1
        hues.append(extra[0] if extra else 0)
    return normal(hues,cells)

def inspect(links):
    seen=Counter()
    for masks in links:
        L=literal(masks)
        assert len(L)==len(set(L))==15 and all(len(a)==3 for a in L)
        assert valid(L) and obstruction(L)
        assert valid([a|{100} for a in L])
        seen[tuple(sorted(Counter(shape(L,r) for r in L).items()))]+=1
    return seen

def search(z,p):
    T=(7,)+tuple(7^(1<<i)^(1<<(2+r)) for i,r in enumerate(z) if r)
    n=max(z)+3
    jobs=[(3,(i,)) for i,t in enumerate(p) for _ in range(t)]
    jobs+=[(3,())]*(15-len(T)-len(jobs))
    assert n+len(jobs)*3<=64
    accepted=[]
    nodes=leaves=0
    def visit(rows,n,j,previous):
        nonlocal nodes,leaves
        nodes+=1
        if j==len(jobs):
            leaves+=1
            L=literal(rows)
            if obstruction(L):
                assert shape(L,{0,1,2})==normal(z,p)
                accepted.append(rows)
            return
        same=j and jobs[j]==jobs[j-1]
        for order,a,m in choices(jobs[j],n,64):
            if same and order<=previous:continue
            if a in rows or any(a&b==a&c==b&c for b,c in combinations(rows,2)):continue
            visit(rows+(a,),m,j+1,order)
    if valid(T):visit(T,n,0,())
    return nodes,leaves,accepted

def main():
    tasks,counts,numeric=read()
    raw={normal(z,p) for z in product(range(4),repeat=3) for p in product(range(4),repeat=3)
           if sum(p)+sum(map(bool,z))>=6}
    assert raw=={normal(*t) for t in tasks}
    want=inspect(numeric)
    print('numeric',len(raw),'tasks',len(numeric),'exceptional leaves',sorted(want.values()))
    lex=[]
    visited=done=0
    for i,((z,p),(v,t,k)) in enumerate(zip(tasks,counts)):
        n,f,L=search(z,p)
        print(i,z,p,n,f,len(L))
        assert bool(f)==bool(t) and bool(L)==bool(k)
        visited+=n
        done+=f
        lex.extend(L)
    got=inspect(lex)
    assert set(got)==set(want) and len(got)==6
    print('lex',visited,done,len(lex),sorted(got.values()))
    print('PASS all 146 extension statuses and all six multisets of positions')
if __name__=='__main__':
    main()
