"""Second check of the integer dual using literal sets and positional enumeration."""
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
from rates import prices, render
from ledger import cat

if not __debug__:
    raise RuntimeError("enable assertions")


@cache
def key(counts, labels, flags):
    def rename(order):
        codes = {0: 0}
        return tuple((counts[i],int(flags[i]),codes.setdefault(labels[i],j))
                     for j,i in enumerate(order,1))
    return min(map(rename, permutations(range(3))))


def components(H, marked):
    for s in H:
        points = sorted(s)
        out = []
        for y in points:
            hits = [next(iter(t-s)) for t in H if s & t == s-{y}]
            assert len(hits) <= 1
            out.append(hits[0] if hits else 0)
        counts = tuple(sum(s & t == {y} for t in H) for y in points)
        flags = tuple(y in marked for y in points)
        cells = [t-s for t in H if len(t & s)==1 and not (t & s & marked)]
        possible = not cells or bool(set.intersection(*cells)-set(out))
        yield key(counts, tuple(out), flags), possible


def blocks(tables):
    def cost(slots, table, weaken=False):
        old, new = table
        return sum(min(old[t],new[t]) if ok or weaken else old[t] for t,ok in slots)
    tested = corrupted = weakened = 0
    minimum = 10**6
    damaged = None
    for i,h in enumerate(cat()):
        H = [{j+1 for j in range(a.bit_length()) if a >> j & 1} for a in h]
        all_pts = sorted(set().union(*H))
        target = 360*(len(h)-7)
        for flags in product([False,True], repeat=len(all_pts)):
            marked = {j for j,b in zip(all_pts,flags) if b}
            slots = list(components(H,marked))
            slack = cost(slots,tables)-target
            minimum = min(minimum,slack)
            assert slack >= 0
            if not slack and damaged is None:
                damaged = [t.copy() for t in tables]
                s,can = slots[0]
                damaged[int(can and tables[1][s] < tables[0][s])][s] -= 1
                assert cost(slots,damaged)<target
                print('REJECT one-unit rate corruption at tight block', i, 'marks', sorted(marked))
            if damaged:
                corrupted += cost(slots,damaged)<target
            weakened += cost(slots,tables,True)<target
            tested += 1
    assert corrupted and weakened and tested==5785
    print('PASS',tested,'painted blocks, minimum slack',minimum)
    print('ABLATE common exterior test, failing blocks',weakened)


def rows(tables):
    totals = [0]*5
    high = [-10**6]*5
    no_bonus = no_edge = words = 0
    for z in product(range(5), repeat=4):
        if any(v>1+max(z[:i],default=0) for i,v in enumerate(z)):
            continue
        words += 1
        others = [z[:i]+z[i+1:] for i in range(4)]
        cost = {}
        for m in range(1,5):
            for i in range(m):
                book = tables[int(z[i]!=0 and z[i] not in others[i])]
                flags = tuple(j>=m for j in range(4) if j!=i)
                cost[i,m] = {q:book.get(key(q,others[i],flags),-2160)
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
                bill = sum(cost[i,m][p[i]] for i in range(m))
                bill -= sum((159,117,72,60)[min(r,8)-5] for r in k[m:])
                extra = 60 if (m==3 and z[0]==z[1]==z[2]!=0 and
                               max(c,e,f)<=2 and c+e+f>=5) else 0
                if any(z[i] and z[j] and z[i]!=z[j] and p[i][j-1]>1
                       for i,j in combinations(range(m),2)):
                    no_edge += bill>extra
                    continue
                totals[m] += 1
                high[m] = max(high[m],bill-extra)
                assert bill <= extra, (z,p,m,bill,extra)
                no_bonus += bill>0
    assert words==52 and totals==[168209,176188,152308,119077,91866]
    print('PASS row profiles by split count',totals,'maximum net',high)
    print('ABLATE special debit, violations',no_bonus,'or split edge rule, violations',no_edge)
    assert no_bonus and no_edge
    loss = [13*159-360,14*120,360+15*72+4*60,720+16*60]
    assert max(loss)==1707 and 1440*69-5040*18==8640>5*max(loss)
    print('PASS losses',loss,'8640 >',5*max(loss))


if __name__ == '__main__':
    tables = prices()
    assert render() == Path('proof/ExteriorRates.v').read_text()
    assert all(type(v) is int and -2160<=v<=720 for t in tables for v in t.values())
    blocks(tables)
    rows(tables)
