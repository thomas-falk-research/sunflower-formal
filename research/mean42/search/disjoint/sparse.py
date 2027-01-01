"""Explore the extra necessary conditions from SparsePath. No realizability claim."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
from ninepath import I, RECORD, accepts, minimal, orbit, solve

OUTPUT=Path(__file__).resolve().parents[2]/'results/disjoint-sparse.csv'


def checks(p,md,start,mode):
    # Each of the five paths needs a side with enough rows losing >=2
    # neighbors. At mode 2 this must persist after trimming the end to 14.
    d=[p[i-2]+p[(i+2)%5] for i in I]
    caps=[(x-md)*y for x,y in zip(d,p)]
    budget=(sum(x*y for x,y in zip(d,p))-2340)//2

    def threshold(end,middle):
        t=max(0,2*(p[middle]-10))
        if t and mode and d[middle]<md+2:
            return budget+1
        if mode==2:
            t+=(p[end]-14)*((t+13)//14)
        return t

    pairs=[]
    for i in I:
        a,b,c,q=[(i+j)%5 for j in range(4)]
        if min(p[a],p[q])>=14:
            pairs.append(((a,threshold(a,c)),(b,threshold(q,b))))

    # Branch on a diagonal for each path. A coordinatewise smaller vector
    # suffices whenever it has already met all the processed constraints.
    states=start
    for pair in pairs:
        more=set()
        for m in states:
            for j,x in pair:
                t=m[:j]+(max(m[j],x),)+m[j+1:]
                if sum(t)<=budget and all(t[k]+t[k-2]<=caps[k] for k in I):
                    more.add(t)
        states=minimal(more)

    # Second check. Enumerate the distinct raises of each starting vector
    # directly and test the equivalent capacities, with no choice of a path cover.
    def can(missing,end,middle):
        if p[middle]<=10:
            return True
        if mode and p[(middle+2)%5]+p[middle-2]-md<=1:
            return False
        if mode==2:
            # Largest sum of the smallest fourteen out of end nonnegative
            # integers with this total. Equalize to floor/ceiling.
            v,r=divmod(missing,p[end])
            missing=14*v+max(0,r-(p[end]-14))
        return p[middle]-missing//2<=10

    def passes(m):
        for i in I:
            j=(i+1)%5
            k=(i+2)%5
            l=(i+3)%5
            if p[i]>=14 and p[l]>=14 and not (can(m[i],i,k) or can(m[j],l,j)):
                return False
        return True

    alt=set()
    for lower in start:
        domain=[{x} for x in lower]
        for i in I:
            j=(i+2)%5
            top=min(caps[i],caps[j],budget)
            for a,b in ((i,j),(j,i)):
                if p[a]<14:
                    continue
                for x in range(lower[i],top+1):
                    if can(x,a,b):
                        domain[i].add(x)
                        break
        for m in product(*domain):
            if sum(m)>budget or any(m[k]+m[k-2]>caps[k] for k in I):
                continue
            if passes(m):
                assert accepts(p,m,2)
                alt.add(m)
    assert states==minimal(alt),(p,mode)
    return states


def matching_controls():
    # All cross-diagonal degrees are zero or one in each graph of matchings.
    for p,m in [((16,16,16,15,15),(12,0,11,11,0)),
                ((16,16,16,15,15),(13,0,12,12,0)),
                ((14,17,15,15,17),(0,13,13,0,14))]:
        assert min(p)>=14
        for i,k in product(I,(-1,1)):
            j=(i+2*k)%5
            n=m[i if k==1 else j]
            losses=[int(1<=t<=n) for t in range(p[j])]
            assert sum(losses)==n and sum(x<=1 for x in losses)>=11
    print('All three matching graphs violate sparse_path on all five full paths')


def run():
    matching_controls()
    rows=['minimum_degree,sizes,orbit,nine,sparse_total,row_capacity,trimmed,example']
    stats={md:Counter() for md in (28,29,30)}
    seen=set()
    for line in RECORD.read_text().splitlines()[1:]:
        md,word,n,_,_,old,_=line.split(',')
        p=tuple(map(int,word.split()))
        n=int(n)
        md=int(md)
        assert (md,p) not in seen and n==len(orbit(p))
        seen.add((md,p))
        hist=stats[md]
        first=solve(p,2,md)
        costs=[int(old)]
        assert costs[0]==(sum(first[0]) if first else -1)
        for mode in range(3):
            choices=checks(p,md,first,mode)
            cost=sum(choices[0]) if choices else -1
            if choices:
                assert 0<=costs[-1]<=cost
                hist['profiles',mode]+=n
                hist['orbits',mode]+=1
                if costs[-1]<cost:
                    hist['increase',mode]+=n
            costs.append(cost)
        rows.append(','.join([str(md),word,str(n),*map(str,costs),
                              ' '.join(map(str,choices[0])) if choices else '']))
    assert len(seen)==258
    for md,h in stats.items():
        print('Degree floor',md,'sparse total / row / trimmed',
              [h['profiles',k] for k in range(3)],'orbits',[h['orbits',k] for k in range(3)],
              'strict increases',[h['increase',k] for k in range(3)])
    return '\n'.join(rows)+'\n'


if __name__=='__main__':
    data=run()
    if sys.argv[1:]==['--emit']:
        OUTPUT.write_text(data)
    else:
        assert not sys.argv[1:] and OUTPUT.read_text()==data
