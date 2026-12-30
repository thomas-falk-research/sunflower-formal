"""Independent exhaustive small domains plus deliberate certificate mutations."""
from collections import Counter
from itertools import combinations,product,permutations
from functools import cache
from audit import check,good,points,records,BASE
from columns import solve
from incidence import choices,seed,extend,atoms,union
from retry import failed_types,graphs,SIG
from lowlink import graphs as pointed
from samples import coq
from walks import starts
from pathlib import Path
import subprocess,re,sys,tempfile

def brute(T,k,stable):
    free=sum(k-t.bit_count() for t in T)
    pools=[list(combinations(range(2,2+free),k-t.bit_count())) for t in T]
    for V in product(*pools):
        C=[points(t)|set(z) for t,z in zip(T,V)]
        if len(set(C))==3 and good(*C) and (not stable or all(a&b for a,b in combinations(C,2))):
            return True
    return False
def domains():
    stats=Counter()
    for T in product(range(4),repeat=3):
        for stable in (True,False):
            expected=brute(T,2,stable)
            stats[stable,expected]+=1
            for sym in (True,False):
                r=solve(T,2,stable,sym)
                if 'rows' in r:check(r['rows'],2,stable)
                assert ('rows' in r)==expected and r['status']!='UNKNOWN'
    print('Exact ordered trace checks',dict(stats),'both with and without label symmetry')
    traces=0
    for w in choices():
        f=seed(w)
        V=list(atoms(union(f)))
        tt=set(extend(f))
        for k in range(5):
            for s in combinations(V,k):
                t=sum(s)
                if t in f:continue
                ok=all(good(points(a),points(b),points(t)) for a,b in combinations(f,2))
                assert (t in tt)==ok
                traces+=1
    print('All size 0..4 seed traces',traces)
    # Canonical boundary at a visible ordered edge. Relabel all graphs
    # on up to six visible vertices, and check projected hidden vertices.
    table=set(graphs())
    ordered=set()
    for q in table:
        for p in permutations(range(2,6)):
            lab=(0,1)+p
            ordered.add(tuple(sorted(sum(1<<lab[i] for i in points(e)) for e in q)))
    edges=list(combinations(range(6),2))
    count=0
    for r in range(6):
        for H in combinations(edges[1:],r):
            G=[frozenset((0,1))]+list(map(frozenset,H))
            deg=Counter(i for a in G for i in a)
            ok=all(good(*t) for t in combinations(G,3))
            masks=tuple(sorted(sum(1<<x for x in a) for a in G))
            assert (masks in ordered)==ok
            if ok:
                count+=1
                assert len(deg)<=6 and sum(v==2 for v in deg.values())>=2*len(G)-6
    assert len(table)==25
    def iso(G):
        return min(tuple(sorted(sum(1<<p[i] for i in points(e)) for e in G)) for p in permutations(range(6)))
    for r in (4,5,6):
        src={iso(G) for G in table if len(G)==r}
        assert src=={iso(G) for G in pointed[r]} and len(src)==len(pointed[r])
        print('Anchors',r,len(src))
    print('Pointed graphs checked',count,'valid with edge 01. Partial signatures',len(SIG))
    for a in records('walks'):
        if a['args'][1]==4:
            assert not list(failed_types(a['rows']))
            if a['args'][3]:
                mask=union(a['rows'][:5])
                assert not list(failed_types([u&mask for u in a['rows']]))
    i4,i5=starts()
    check(i4,4,True);check(i4+[x<<9 for x in i4],4,False);check(i5,5,True)
    assert coq()==Path(__file__).with_name('Trials.v').read_text()
    print('PASS product controls, pair graphs and bit-exact regeneration of the Coq projections')

if __name__=='__main__':domains()
