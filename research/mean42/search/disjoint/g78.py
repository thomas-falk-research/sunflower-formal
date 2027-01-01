"""Two exact replays of CostTable and a conditional test one row lower."""
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('assertions required')

I=range(5)
CSV=Path(__file__).resolve().parents[2]/'results/disjoint-g78.csv'


def orbit(p):
    return {v[i:]+v[:i] for v in (p,p[::-1]) for i in I}


def ordered(n):
    # Five neighboring sums. A group is the complement of two disjoint
    # neighboring pairs. Compare against direct size enumeration.
    d=n-50
    first={tuple(n-w[i-1]-w[(i+1)%5] for i in I)
           for w in product(range(d,35),repeat=5) if sum(w)==2*n}
    low=n-68
    second=set()
    for v in product(range(low,35-low),repeat=4):
        p=v+(n-sum(v),)
        if p[4]>0 and all(d<=p[i]+p[i-1]<=34 for i in I):
            second.add(p)
    assert first==second
    return first


def cost(p,b,l,h,reverse_test):
    k=min(3,(p-11)//(2 if l<=3 else 3))
    if h<=k or (reverse_test and 11+2*h<=p and 4*h<p and 3*l<b):
        return 999
    return p-10+(b-11)*(k+1)


def enumerate_sides(p,reverse_test=True):
    n=sum(p)
    d=[p[i-2]+p[(i+2)%5] for i in I]
    spare=[x-(n-50) for x in d]
    ways=[]
    for a in I:
        b,c,q=[(a+j)%5 for j in (1,2,3)]
        if min(p[a],p[b],p[c],p[q])<11:
            ways.append([(0,0)])
        else:
            ways.append([(cost(p[a],p[c],spare[a],spare[c],reverse_test),0),
                         (0,cost(p[q],p[b],spare[q],spare[b],reverse_test))])
    budget=(sum(x*y for x,y in zip(p,d))-n*(n-48))//2
    for w in product(*ways):
        m=tuple(max(w[i][0],w[i-1][1]) for i in I)
        if sum(m)<=budget and all(m[i]+m[i-2]<=p[i]*spare[i] for i in I):
            yield m


def breakpoints(p):
    # Re-derive the alternatives by checking k=0..3 individually.
    # Instead of choosing sides, enumerate the breakpoints of each
    # missing count. Rounding down preserves the tested lower bounds.
    n=sum(p)
    deg=[p[i-2]+p[(i+2)%5] for i in I]
    def threshold(i,j):
        a,b=p[i],p[j]
        loss=deg[i]-n+50
        target=deg[j]-n+50
        if a-2*target>=11 and a>4*target and b>3*loss:
            return None
        best=0
        for k in range(4):
            if a-3*k>=11 or (a-2*k>=11 and a>4*k and 3*loss<11):
                if k>=target:
                    return None
                best=max(best,a+b-21+(b-11)*k)
        return best
    domains=[{0} for i in I]
    tests=[]
    for i in I:
        a,b,c,q=[(i+j)%5 for j in range(4)]
        if min(p[a],p[b],p[c],p[q])>=11:
            clause=[]
            for idx,u,v in ((a,a,c),(b,q,b)):
                t=threshold(u,v)
                if t is not None:
                    domains[idx].add(t)
                    clause.append((idx,t))
            tests.append(clause)
    for m in product(*domains):
        if any(not any(m[i]>=t for i,t in clause) for clause in tests):
            continue
        edges=[p[i]*deg[i]-m[i]-m[i-2] for i in I]
        if sum(edges)>=n*(n-48) and all(edges[i]>=p[i]*(n-50) for i in I):
            yield m


def run(n):
    profiles=ordered(n)
    classes=sorted(p for p in profiles if p==min(orbit(p)))
    rows=['sizes,orbit,without_full_test,minimum,example']
    loose=set()
    final=set()
    for p in classes:
        m=min(enumerate_sides(p),key=lambda v:(sum(v),v),default=())
        val=sum(m) if m else -1
        assert val==min(map(sum,breakpoints(p)),default=-1)
        prior=min(map(sum,enumerate_sides(p,False)),default=-1)
        if prior>=0:
            loose.update(orbit(p))
        if m:
            assert val>=prior>=0
            final.update(orbit(p))
        rows.append(','.join([' '.join(map(str,p)),str(len(orbit(p))),str(prior),
                              str(val),' '.join(map(str,m))]))
    # No symmetry reduction on this replay.
    assert {p for p in profiles if any(enumerate_sides(p))}==final
    print('n',n,'ordered and orbits',len(profiles),len(classes),
          'without full test',len(loose),len({min(orbit(p)) for p in loose}),
          'with full test',len(final),len({min(orbit(p)) for p in final}))
    if n==78:
        last=(10,18,16,12,22)
        assert final==orbit(last) and len(loose)==50
        assert min(map(sum,enumerate_sides(last)))==32
        print('Only',last,'up to symmetry, excluded separately by TenCorner and SeventySeven')
    return '\n'.join(rows)+'\n'


def wagner_control():
    # A graph-only obstruction at the next order. Check the blow-up
    # directly as well as the weighted quotient.
    idx=range(8)
    w=(8,7,11,11,8,8,12,12)
    nb=[{(i+j)%8 for j in (1,4,7)} for i in idx]
    vertices=[i for i in idx for _ in range(w[i])]
    g=[{j for j,c in enumerate(vertices) if c in nb[i]} for i in vertices]
    assert len(g)==77 and all(i in g[j] and not g[i]&g[j] for i in range(77) for j in g[i])
    assert min(map(len,g))==27 and sum(map(len,g))==2252
    assert not any(all((f[i]-f[j])%5 in (1,4) for i in idx for j in nb[i])
                   for f in product(range(5),repeat=8))

    def independent(s):
        return all(not nb[i]&s for i in s)

    def complete(s,t):
        return all(t<=nb[i] for i in s)

    def size(s):
        return sum(w[i] for i in s)

    sets=[{i for i in idx if mask>>i & 1} for mask in range(1,256)]
    choices=[s for s in sets if independent(s)]
    assert max(map(size,choices))==31
    # Allow even overlapping class supports for consecutive groups.
    # The complete diagonals and independent unions force separation.
    paths=[]
    for p,b in product(choices,repeat=2):
        if not complete(p,b):
            continue
        for a in choices:
            if not (independent(p|a) and independent(a|b)):
                continue
            for q in choices:
                if complete(a,q) and independent(b|q):
                    assert len(p|a|b|q)==sum(map(len,(p,a,b,q)))
                    paths.append(tuple(map(size,(p,a,b,q))))
    assert len(paths)==192 and max(map(min,paths))==8
    print('Order 77 Wagner control: directed sum 2252, min degree 27, alpha 31, no map to C5')
    print('192 clean paths on class supports, largest possible minimum group size 8')


if __name__=='__main__':
    data=run(78)
    if sys.argv[1:]==['--emit']:
        CSV.write_text(data)
    else:
        assert not sys.argv[1:] and CSV.read_text()==data
    print('Conditional five-group relaxation only for n=77')
    run(77)
    wagner_control()
