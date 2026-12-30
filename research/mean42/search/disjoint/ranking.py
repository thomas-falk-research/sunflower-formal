"""Replay the three obstructions on all losses down to a score of fifty."""
from collections import Counter
from itertools import combinations, permutations, product
from functools import cache
from ceiling import profiles, build

pairs=list(combinations(range(4),2))
orders=list(permutations(range(4)))

@cache
def rejected(s,p):
    # Build the complementary graph without the Coq permutation operators.
    w={frozenset(range(4))-set(ij):t for ij,t in zip(pairs,p)}
    def edge(u,v):return w[frozenset((u,v))]
    for a,b,c,d in orders:
        if s[a]==s[b]==10 and s[c]>=9 and edge(a,c) and edge(b,c):
            return 'wedge'
    for a,b,c,d in orders:
        if s[a]!=10 or min(s[b],s[c])<9:continue
        if min(edge(a,b),edge(a,c))>=2 and edge(b,c):return 'fan'
        if s[b]==10 and s[d]>=9 and edge(a,b) and edge(c,d) and min(edge(a,c),edge(b,d))>=2:
            return 'square'
    return 'open'

def scores():
    for z,m,p in profiles(build()):
        h=sum(map(bool,z))
        start=1+h+sum(p)
        if start+28+3*m<50:continue
        k=[1+h-bool(z[i])+sum(t for t,q in zip(p,pairs) if i in q) for i in range(4)]
        cap=tuple(10 if i<m else (6 if k[i]>=10 else 7) for i in range(4))
        excess=start+sum(cap)-50
        for loss in product(range(excess+1),repeat=4):
            if sum(loss)>excess:continue
            s=tuple(a-b for a,b in zip(cap,loss))
            yield start+sum(s),rejected(s,p),s,p,z

if __name__=='__main__':
    counts=Counter()
    for n,r,s,p,z in scores():counts[n,r]+=1
    for key,v in sorted(counts.items(),reverse=True):print(*key,v)
    assert max(n for (n,r),v in counts.items() if r!='wedge')==51
    assert max(n for (n,r),v in counts.items() if r=='open')==50
    assert counts[50,'open']==219
    for n,r in [(52,'wedge'),(51,'fan'),(51,'square')]:assert counts[n,r]>0
