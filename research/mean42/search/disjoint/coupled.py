"""Joint necessary conditions from the eleven-row and sparse path tests.

A marked side of a diagonal has at least size-10 rows with two or more
meetings. On a diagonal blocking eleven disjoint rows per side, deleting
size-11 of these rows raises the lower bound on its missing count.
"""
from itertools import product
from collections import Counter
from pathlib import Path
import sys
from ninepath import I, orbit, solve
from sparse import checks, OUTPUT

RESULT=Path(__file__).resolve().parents[2]/'results/disjoint-coupled.csv'


def branches(p,md):
    d=[p[i-2]+p[(i+2)%5] for i in I]
    clean=[]
    heavy=[]
    for i in I:
        a,b,c,q=[(i+j)%5 for j in range(4)]
        if min(p[a],p[b],p[c],p[q])>=11:
            clean.append((a,b))
        if min(p[a],p[q])>=14 and min(p[b],p[c])>=11:
            heavy.append([(j,k) for j,k in ((a,c),(b,b)) if d[k]>=md+2])
    covers={frozenset(x) for x in product(*clean)}
    covers=[x for x in covers if not any(y<x for y in covers)]
    for marked in product(*heavy):
        penalties=[0]*5
        for j,k in marked:
            penalties[j]=max(penalties[j],p[k]-11)
        for cover in covers:
            # If two sides of one diagonal are marked, the stronger of
            # their two lower bounds applies. Do not add the penalties.
            yield tuple(max(p[j]+p[(j+2)%5]-21+penalties[j] if j in cover else 0,
                            2*max((p[k]-10 for i,k in marked if i==j),default=0))
                        for j in I)


def review69():
    p=(14,14,14,14,13)
    fixed=list(branches(p,19))
    best=min(sum(m) for m in fixed)
    opt={m for m in fixed if sum(m)==best}
    # Independent breakpoint enumeration. Status at an index is one of
    # neither, blocked only, marked only or both. Only diagonals with a
    # 14-row outer group can be marked. Here an eligible middle group
    # always has the smaller endpoint size (or both endpoints have 14).
    options=[]
    for i in I:
        x,y=p[i],p[(i+2)%5]
        options.append([(blocked,marked,max((x+y-21+marked*(min(x,y)-11))*blocked,
                              2*(min(x,y)-10)*marked)) for blocked,marked in product((0,1),repeat=2)])
    values=set()
    for w in product(*options):
        if not all(w[j][0] or w[j-1][0] for j in I):
            continue
        if not all(w[j][1] or w[j-1][1] for j in (1,3,4)):
            continue
        values.add(tuple(t[2] for t in w))
    assert best==min(map(sum,values))==26
    assert {v for v in values if sum(v)==best}==opt and len(opt)==4
    print('69-row control, minimum in coupled relaxation',best,'minimizers',sorted(opt))


def independently_check(p,md,base,budget,cap):
    # Enumerate every blocked index set and propagate both admissible
    # ways of paying for each path directly, with no minimal-cover rule.
    sums=[p[i]+p[(i+2)%5] for i in I]
    def fits(v):
        return sum(v)<=budget and all(v[i]+v[(i+3)%5]<=cap[i] for i in I)
    result=set()
    for flag in product((0,1),repeat=5):
        if any(not flag[i] and not flag[i-1] and
               min(p[i-1],p[i],p[(i+1)%5],p[(i+2)%5])>=11 for i in I):
            continue
        states={tuple(max(x[j],flag[j]*(sums[j]-21)) for j in I) for x in base}
        states={x for x in states if fits(x)}
        for i in I:
            if not states:
                break
            if min(p[i-1],p[(i+2)%5])<14:
                continue
            tmp=set()
            for j,k in ((i-1,(i+1)%5),(i,i)):
                if p[k]>10 and cap[k]<2*p[k]:
                    continue
                threshold=max(0,2*p[k]-20)
                if flag[j] and p[k]>=11:
                    threshold=max(threshold,sums[j]+p[k]-32)
                for x in states:
                    y=list(x)
                    y[j]=max(y[j],threshold)
                    if fits(y):
                        tmp.add(tuple(y))
            states=tmp
        result.update(states)
    return min(map(sum,result),default=-1)


def run():
    review69()
    counts=Counter()
    lines=['minimum_degree,sizes,orbit,trimmed,coupled,example']
    for row in OUTPUT.read_text().splitlines()[1:]:
        md,word,n,_,_,_,old,_=row.split(',')
        md,n,old=int(md),int(n),int(old)
        p=tuple(map(int,word.split()))
        assert n==len(orbit(p))
        base=checks(p,md,solve(p,2,md),2)
        assert old==(sum(base[0]) if base else -1)
        d=[p[i-2]+p[(i+2)%5] for i in I]
        budget=(sum(a*b for a,b in zip(p,d))-2340)//2
        cap=[p[i]*(d[i]-md) for i in I]
        feasible=set()
        if base:
            for lower in set(branches(p,md)):
                for v in base:
                    m=tuple(map(max,lower,v))
                    if sum(m)<=budget and all(m[i]+m[i-2]<=cap[i] for i in I):
                        feasible.add(m)
        if feasible:
            best=min(feasible,key=lambda x:(sum(x),x))
            cost=sum(best)
            counts[md,'count']+=n
            counts[md,'orbits']+=1
            assert cost>=old
        else:
            cost=-1
            best=()
        assert cost==independently_check(p,md,base,budget,cap),(md,p)
        lines.append(','.join([str(md),word,str(n),str(old),str(cost),' '.join(map(str,best))]))
    for md in (28,29,30):
        print('Coupled degree floor',md,'ordered',counts[md,'count'],'orbits',counts[md,'orbits'])
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    data=run()
    if sys.argv[1:]==['--emit']:
        RESULT.write_text(data)
    else:
        assert not sys.argv[1:] and RESULT.read_text()==data
