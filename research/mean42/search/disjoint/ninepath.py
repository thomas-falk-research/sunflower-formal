"""Necessary inequalities only, conditional on five groups at order 78.

Two independent enumerations. The first branches on violated clauses, the
second checks a Cartesian product of all breakpoints with direct path tests.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('assertions required')

I = range(5)
RECORD = Path(__file__).resolve().parents[2]/'results/disjoint-ninepath.csv'


def orbit(p):
    return {q[i:]+q[:i] for q in (p,p[::-1]) for i in I}


def cuts(p, stage):
    found=set()
    for x,k in product(I,(1,-1)):
        a,b,c,d=[(x+k*j)%5 for j in range(4)]
        u,v=(a,b) if k==1 else (c,d)
        def add(A,B,C,D,r,s):
            if p[a]>=A and p[b]>=B and p[c]>=C and p[d]>=D and r>0 and s>0:
                found.add(tuple(sorted(((u,r),(v,s)))))
        t=p[a]+p[c]
        w=p[b]+p[d]
        add(11,11,11,11,t-21,w-21)  # ElevenCut.path11
        if stage>=1:
            add(12,14,14,11,p[c]-8,w-24)  # G79Count.use79
        if stage>=2:
            add(13,15,16,11,t-19,w-25)  # NinePath.path20_26
    return sorted(found)


def minimal(states):
    keep=[]
    for m in sorted(states,key=lambda v:(sum(v),v)):
        if not any(all(a<=b for a,b in zip(t,m)) for t in keep):
            keep.append(m)
    return keep


def solve(p,stage,md):
    deg=tuple(p[i-2]+p[(i+2)%5] for i in I)
    cap=tuple(a*(b-md) for a,b in zip(p,deg))
    budget=(sum(a*b for a,b in zip(p,deg))-78*30)//2
    def admissible(m):
        return sum(m)<=budget and all(m[i]+m[i-2]<=cap[i] for i in I)
    states=[(0,)*5] if budget>=0 else []
    for clause in cuts(p,stage):
        tmp=set()
        for m in states:
            if any(m[i]>=x for i,x in clause):
                tmp.add(m)
                continue
            for i,x in clause:
                t=m[:i]+(x,)+m[i+1:]
                if admissible(t):
                    tmp.add(t)
        states=minimal(tmp)
        if not states:
            break
    return states


def accepts(p,m,stage):
    # The diagonal pair indexed i,i+1 occurs in the two path directions.
    for i in I:
        a,b,c,d=(p[(i+k)%5] for k in range(4))
        r,s=m[i],m[(i+1)%5]
        x,y=a+c-r,b+d-s
        if min(a,b,c,d)>=11 and x>=22 and y>=22:
            return False
        if stage>=1:
            if a>=12 and min(b,c)>=14 and d>=11 and r<=c-9 and y>=25:
                return False
            if d>=12 and min(b,c)>=14 and a>=11 and s<=b-9 and x>=25:
                return False
        if stage>=2:
            if a>=13 and b>=15 and c>=16 and d>=11 and x>=20 and y>=26:
                return False
            if d>=13 and c>=15 and b>=16 and a>=11 and y>=20 and x>=26:
                return False
    return True


def direct(p,stage,md):
    # Rounding down to a breakpoint preserves every tested comparison
    # and can only improve degree and budget tests.
    domains=[]
    total=0
    for i in I:
        a,b=p[i],p[(i+2)%5]
        total+=a*b
        vals={0,a+b-21}
        if stage>=1:
            vals.update((a-8,b-8,a+b-24))
        if stage>=2:
            vals.update((a+b-19,a+b-25))
        domains.append([v for v in vals if v>=0])
    valid=[]
    for m in product(*domains):
        if 2*(total-sum(m))<2340:
            continue
        if any(p[i]*(p[(i+2)%5]+p[(i+3)%5])-m[i]-m[(i+3)%5]<md*p[i] for i in I):
            continue
        if accepts(p,m,stage):
            valid.append(m)
    return minimal(valid)


def control():
    p=(16,16,16,15,15)
    old=(12,0,11,11,0)
    new=(13,0,12,12,0)
    assert accepts(p,old,1) and not accepts(p,old,2)
    assert accepts(p,new,2)
    repairs=[]
    for extra in product(range(4),repeat=5):
        if sum(extra)<=3 and accepts(p,tuple(a+b for a,b in zip(old,extra)),2):
            repairs.append(extra)
    assert repairs==[(1,0,1,1,0)]
    matching_graph(p,new,29)
    print('Excluded',old,'unique repair by at most three extra deletions',new)
    matching_graph((14,17,15,15,17),(0,13,13,0,14),30)


def matching_graph(p,new,md):
    assert accepts(p,new,2)
    # Construct the modified graph and check every size-restricted path,
    # including subgroups. On each diagonal deletions form a matching.
    # Consequently |X|+|Y|-M cannot increase on restriction.
    blocks=[{(i,j) for j in range(n)} for i,n in enumerate(p)]
    g={x:blocks[x[0]-2]|blocks[(x[0]+2)%5] for x in set.union(*blocks)}
    for i,n in enumerate(new):
        for j in range(1,n+1):
            u,v=(i,j),((i+2)%5,j)
            g[u].remove(v)
            g[v].remove(u)
    assert all(u in g[v] and not g[u]&g[v] for u in g for v in g[u])
    assert min(map(len,g.values()))==md and sum(map(len,g.values()))==2358
    for i in I:
        for j in ((i+2)%5,(i-2)%5):
            assert all(len(blocks[j]-g[u])<=1 for u in blocks[i])
        assert sum(len(blocks[(i+2)%5]-g[u]) for u in blocks[i])==new[i]
    # use79's first diagonal condition r<=c-9, a>=12 would imply x>=21.
    # Check the stronger monotone test x>=21 instead.
    for i,k in product(I,(-1,1)):
        a,b,c,d=[(i+j*k)%5 for j in range(4)]
        r,s=(a,b) if k==1 else (c,d)
        x,y=p[a]+p[c]-new[r],p[b]+p[d]-new[s]
        assert min(x,y)<22 and (x<21 or y<25)
        assert x<20 or y<26 or p[c]<16 or p[b]<15 or p[a]<13
    # With a double in one block an independent set meets only adjacent
    # blocks, which between them supply at most max(p) vertices.
    assert 2*max(p)<=34
    print('Graph',p,'missing',new,'minimum degree',md,'directed sum 2358')


def run():
    # Directly check which size vectors are in the independent degree loop.
    all_sizes={p for p in product(range(10,23),repeat=5) if sum(p)==78 and
               all(28<=p[i]+p[i-1]<=34 for i in I)}
    degree_loop={tuple(78-d[i-1]-d[(i+1)%5] for i in I)
                 for d in product(range(28,35),repeat=5) if sum(d)==156}
    assert degree_loop==all_sizes and len(all_sizes)==1420
    lines=['minimum_degree,sizes,orbit,eleven,use79,nine,best_missing_nine']
    for md in (28,29,30):
        hist=Counter()
        for p in sorted(all_sizes):
            if p!=min(orbit(p)) or min(p[i]+p[i-1] for i in I)<md:
                continue
            n=len(orbit(p))
            hist['sizes']+=n
            hist['orbits']+=1
            costs=[]
            for t in range(3):
                candidates=solve(p,t,md)
                assert candidates==direct(p,t,md),(p,t,md)
                if candidates:
                    hist['profiles',t]+=n
                    hist['orbits',t]+=1
                    cost=sum(candidates[0])
                    if t and cost>costs[-1]:
                        hist['increase',t]+=n
                else:
                    cost=-1
                costs.append(cost)
            row=[str(md),' '.join(map(str,p)),str(n),*map(str,costs)]
            row.append(' '.join(map(str,candidates[0])) if candidates else '')
            lines.append(','.join(row))
        print('Degree floor',md,'profiles',hist['sizes'],'orbits',hist['orbits'],
              'survive by stage',[hist['profiles',t] for t in range(3)],
              'final orbits',hist['orbits',2],
              'strict cost increases',[hist['increase',t] for t in (1,2)],flush=True)
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    control()
    data=run()
    if sys.argv[1:]==['--emit']:
        RECORD.write_text(data)
    else:
        assert not sys.argv[1:] and RECORD.read_text()==data
