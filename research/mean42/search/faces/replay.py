"""Exact, positional replay. Does not call fit_faces, the solver, or its profile generator."""
from itertools import combinations, product
import json
from pathlib import Path
from render import prices, render
from specialize import source
from certificate import key, components, cat

if not __debug__:
    raise RuntimeError("enable assertions")

def block_check(tables):
    count = bad = weakened = 0
    for i, h in enumerate(cat()):
        H = [{v+1 for v in range(a.bit_length()) if a >> v & 1} for a in h]
        if len(h)==8:
            assert all(any(len(A&B)==2 for B in H) for A in H)
        points = sorted(set().union(*H))
        for bits in product((0,1), repeat=len(points)):
            flags = {p for p, f in zip(points,bits) if f}
            seats = list(components(H, flags))
            need = 240*(len(H)-7)
            def bill(t, relax=False):
                return sum(min(t[0][s], t[1][s]) if ok or relax else t[0][s] for s,ok in seats)
            assert bill(tables)>=need
            weakened += bill(tables,True)<need
            count += 1
            if bill(tables)==need and not bad:
                forged = [t.copy() for t in tables]
                s,ok = seats[0]
                forged[int(ok and tables[1][s]<tables[0][s])][s] -= 1
                assert bill(forged)<need
                bad = 1
                print('REJECT unit corruption at tight block',i,'exceptional labels',sorted(flags))
    assert count==5785 and bad and weakened
    print('PASS',count,'colourings. Removing exterior test breaks',weakened)

def row_check(tables):
    counts = [0]*5
    maxima = [-10**6]*5
    no_edge = no_bonus = no_five = 0
    for z in product(range(5),repeat=4):
        if any(v>1+max(z[:i],default=0) for i,v in enumerate(z)):
            continue
        others = [z[:i]+z[i+1:] for i in range(4)]
        cost = {}
        for m in range(1,5):
            for i in range(m):
                book = tables[int(z[i]!=0 and z[i] not in others[i])]
                flags = tuple(j>=m for j in range(4) if j!=i)
                cost[i,m] = {q:book.get(key(q,others[i],flags),-1440)
                             for q in product(range(4),repeat=3)}
        offsets = [1+sum(map(bool,v)) for v in others]
        for a,b,c,d,e,f in product(range(4),repeat=6):
            p = ((a,b,c),(a,d,e),(b,d,f),(c,e,f))
            k = [r+sum(q) for r,q in zip(offsets,p)]
            if min(k)<3:
                continue
            for m in range(5):
                if any(r<5 for r in k[m:]):
                    continue
                bill = sum(cost[i,m][p[i]] for i in range(m))-36*(4-m)
                five = 20*k[m:].count(5)
                extra = 1440 if (m==3 and z[3] and c+e+f>4) else 0
                if any(z[i] and z[j] and z[i]!=z[j] and p[i][j-1]>1
                       for i,j in combinations(range(m),2)):
                    no_edge += bill>extra+five
                    continue
                counts[m] += 1
                maxima[m] = max(maxima[m],bill-extra-five)
                assert bill<=extra+five,(z,p,m,bill,extra,five)
                no_bonus += bill>five
                no_five += bill>extra
    print('PASS row profiles by split count',counts,'maxima',maxima)
    print('Failures without edge rule, shared cut, k=5 premium',no_edge,no_bonus,no_five)
    assert counts==[168209,176188,152308,119077,91866] and no_edge and no_bonus and no_five

def coverage():
    # Generate profiles by partitioning the 12 missing incidences first.
    cases = [[] for _ in range(19)]
    for a,b,c in product(range(5),range(7),range(13)):
        if 3*a+2*b+c!=12:
            continue
        all_counts = [a,b,c,18-a-b-c]
        for exc in product(*(range(t+1) for t in all_counts)):
            split = [t-u for t,u in zip(all_counts,exc)]
            e = sum(exc)
            old = 7*e-36
            base = sum((69*d-840)*u for d,u in enumerate(exc,13))
            limit = (base+25*exc[0]-1440)//36
            cap = min(old,limit,69)
            cases[e].append([list(exc),split,cap])
    prior = json.loads(Path('results/named-coverage.json').read_text())['cases']
    summary = []
    for e,entries in enumerate(cases):
        assert sorted([a,b] for a,b,c in entries)==sorted(prior[e]['profiles'])
        left = sum(t>=0 for _,_,t in entries)
        summary.append(dict(e=e,before=len(entries) if e>=6 else 0,remaining=left,
                            profiles=sorted(entries)))
        print('e',e,'total',len(entries),'remaining',left)
    assert sum(map(len,cases))==4529
    left = sum(z['remaining'] for z in summary)
    print('Additional exclusions',3569-left,'remaining',left)
    return json.dumps(dict(degrees=[13,14,15,16],fields=['exceptional','split','max_full_rows'],
                           negative_cap='excluded',cases=summary),separators=(',',':'))+'\n'

if __name__=='__main__':
    import sys
    assert render()==Path('proof/FaceRates.v').read_text()
    assert source()==Path('proof/FacePrice.v').read_text()
    t = prices()
    block_check(t)
    row_check(t)
    data = coverage()
    p = Path('results/face-coverage.json')
    if '--write' in sys.argv:
        p.write_text(data)
    assert data==p.read_text()
