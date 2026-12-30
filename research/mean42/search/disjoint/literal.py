"""Independent native search, with exact positive and negative small counts."""
from itertools import combinations
from collections import Counter
from subprocess import check_output
import sys
from audit import good,points

def count(args):
    d,n,M,l,p,r,*root=args
    X=list(map(points,root))
    T=[frozenset(t) for t in combinations(range(bool(r),n),3)]
    z=0
    for Y in combinations(T,d-r):
        F=X+list(Y)
        deg=Counter(a for b in F for a in b)
        if any(not l<=deg[a]<=M for a in range(n)):continue
        if any(sum(not a&b for b in F)>p for a in F):continue
        if all(good(*t) for t in combinations(F,3)):z+=1
    return z

def run(jobs):
    lines=check_output([sys.argv[1]],input=''.join(' '.join(map(str,t))+'\n' for t in jobs),text=True).splitlines()
    assert len(lines)==len(jobs)
    for a,L in zip(jobs,lines):
        parts=L.split()
        assert list(map(int,parts[:len(a)]))==list(a)
        val=int(parts[parts.index('count')+1])
        nodes=[int(x) for x in parts[parts.index('nodes')+1:]]
        assert len(nodes)==a[1]
        if val:
            F=[points(int(t)) for t in parts[parts.index('witness')+1:parts.index('count')]]
            d,n,M,l,p,r,*root=a
            assert len(set(F))==len(F)==d and F[:r]==list(map(points,root))
            assert all(len(A)==3 and max(A)<n and sum(not A&B for B in F)<=p for A in F)
            assert all(l<=sum(i in a for a in F)<=M for i in range(n))
            assert all(good(*t) for t in combinations(F,3))
        yield val,sum(nodes),L
def main():
    J=[(d,n,M,l,p,0) for d in (3,4,5) for n in (4,5,6) for M in (2,4) for l in (0,1) for p in (0,2)]
    for root in [(7,11),(7,11,13),(7,11,13,49,81),(7,11,13,49,81,97)]:
        for p in (0,2,6):
            for l in (0,1):
                J.append((len(root)+2,7,len(root),l,p,len(root),*root))
    status=Counter()
    for a,(val,nodes,line) in zip(J,run(J)):
        assert count(a)==val,(a,val,line)
        status[bool(val)]+=1
    assert len(status)==2
    print('Literal controls checked',len(J),'positive',status[True],'negative',status[False])
    J=[]
    # Use just the incidence and square-sum inequalities. Keep d=18
    # as an extra cross-check on the separate Coq divisibility proof.
    anchors={6:[(7,11,13,49,81,97)],5:[(7,11,13,49,81),(7,11,21,41,49)]}
    for d in (16,17,18):
        for n in range(1,3*d//(d-13)+1):
            for M in range(d-13,7):
                if M*n<3*d:continue
                if 3*((M+d-13)*3*d-M*(d-13)*n)<4*d*d-22*d:continue
                for star in anchors[M]:J.append((d,n,M,d-13,6,M,*star))
    assert len(J)==9
    total=0
    for val,nodes,line in run(J):
        print(line)
        assert not val
        total+=nodes
    print('Nodes',total)
if __name__=='__main__': main()
