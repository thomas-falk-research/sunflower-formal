"""Direct exhaustive meeting-50 experiment. Inputs are the 21 shapes of RootTable49.
All root labels are 0..3. Exterior point names start at 4. The Coq proof
of coverage and the experimental exclusions have different scopes.
"""
import argparse
import json
import re
from collections import Counter
from functools import lru_cache
from itertools import combinations as comb
from pathlib import Path

if not __debug__:
    raise RuntimeError('assertions required')

HERE=Path(__file__).resolve().parent
LEDGER=HERE.parents[1]/'results/disjoint-root49.json'


def shapes():
    data=(HERE/'RootTable49.v').read_text()
    out=[(tuple(map(int,s.split(';'))),tuple(map(int,p.split())))
         for s,p in re.findall(r'\(\[([0-9;]+)\],cnt ([0-9 ]+)\)',data)]
    assert len(set(out))==len(out)==21
    return out


def labels(h):
    # Omit any h of the four root labels in the triple cells. Allow all
    # equality patterns, regardless of the previous profile test.
    def go(z,maximum):
        if len(z)==4:
            yield tuple(z)
            return
        for x in range(1,maximum+2) if len(z) in positions else (0,):
            yield from go(z+[x],max(maximum,x))
    for positions in comb(range(4),h):
        yield from go([],0)


R=frozenset(range(4))
edges=list(comb(range(4),2))
def triples(z):
    return [R]+[R-{i}|{x+3} for i,x in enumerate(z) if x]
def valid(a,fam):
    # a is the last member. sunflower iff the two shadows off a are disjoint and the traces equal
    traces={}
    for r in fam:
        rest=r-a
        bucket=traces.setdefault(r&a,[])
        if any(rest.isdisjoint(s) for s in bucket):return False
        bucket.append(rest)
    return True
def addpair(i,j,n,top):
    L=frozenset((i,j))
    k=2 if n==1 else 3
    for r in range(k+1):
        for inside in comb(range(4,top),k-r):
            pts=inside+tuple(range(top,top+r))
            if n==2:
                for x in pts:
                    yield [L|{x,y} for y in pts if y!=x],top+r
            else:
                yield [L|set(e) for e in comb(pts,2)],top+r
def bases(s,p,z,check=True):
    work=sorted((e for e in range(6) if p[e]),key=lambda e:(sum(s[i]>=8 for i in edges[e]),p[e],e),reverse=True)
    big=[frozenset([i]) for i in R if s[i]>=8] if check else []
    def go(F,top,q):
        if len(work)==q:
            yield F;return
        e=work[q]
        for group,m in addpair(*edges[e],p[e],top):
            now=F[:]
            for a in group:
                if any((a&b) in big for b in now) or not valid(a,now):break
                now.append(a)
            else:yield from go(now,m,q+1)
    K=triples(z)
    if all(valid(a,K[:i]) for i,a in enumerate(K)):yield from go(K,4+max(z),0)
def patterns(S,F,i):
    top=max(max(a) for a in F)+1
    forbid=set().union(*(a-R for a in F if i in a)) if S[i]>=9 else set()
    for q in range(4):
        for t in comb(sorted(set(range(4,top))-forbid),q):
            if valid(frozenset(t)|{i}|set(range(top,top+3-q)),F):yield frozenset(t)
def cover(T,F,i):
    C=set().union(*T)
    choices=[(frozenset(x),n-sum(i in r and set(x)<=r for r in F)) for k,n in ((2,2),) for x in comb(C,k)]
    @lru_cache(None)
    def go(U):
        if not U:return 0,[]
        a=min(U,key=len)
        best=(999,[])
        for x,c in choices:
            if not x<=a:continue
            v,L=go(tuple(t for t in U if not x<=t))
            if v+c<best[0]:best=v+c,[x]+L
        return best
    return go(tuple(T))

def clean_edges(F,s):
    # Use only support separation from rows through the same point.
    used=[set().union(*(a-R for a in F if i in a)) for i in range(4)]
    for f in F:
        if len(f&R)==2:
            i,j=sorted(R-f)
            if min(s[i],s[j])>=9 and f-R<=used[i]&used[j]:
                yield (i,j)


def obstruction(F,s):
    if s[0]<8:
        # No need to consider separation from multi-point rows on this side.
        T=tuple(patterns(s,F,0))
        assert all(len(t)>=2 for t in T)
        cost,pairs=cover(T,F,0)
        assert cost<s[0]
        return dict(kind='cover',point=0,cost=cost,pairs=[sorted(a) for a in pairs])
    for x,y in comb(sorted(set(clean_edges(F,s))),2):
        group=set(x+y)
        if len(group)==3 and max(s[i] for i in group)==10:
            return dict(kind='support',edges=[list(x),list(y)])
    raise AssertionError((s,F))


def run():
    report=[]
    counts=Counter()
    for s,p in shapes():
        h=49-sum(p)-sum(s)
        assert 0<=h<=4
        records=[]
        for z in labels(h):
            counts['triple assignments']+=1
            for F in bases(s,p,z):
                assert len(F)==1+sum(p)+h==len(set(F))
                assert all(len(a)==4 for a in F)
                cut=obstruction(F,s)
                counts[cut['kind']]+=1
                records.append(dict(rows=sorted(sorted(a) for a in F),cut=cut))
        report.append(dict(singletons=list(s),pairs=list(p),triples=h,records=records))
    print('Meeting 50, shapes',len(report),'nonempty',sum(bool(q['records']) for q in report))
    print('Direct enumeration',counts)
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    out=run()
    if args.emit:
        LEDGER.write_text('[\n'+',\n'.join(json.dumps(x,separators=(',',':')) for x in out)+'\n]\n')
    else:
        assert json.loads(LEDGER.read_text())==out
