"""Independent integer arithmetic for all three peak books, including unused signatures."""
from itertools import product, combinations
from peak import books, rates, split_source, json, Path
from certificate import key, components, cat

if not __debug__:
    raise RuntimeError("enable assertions")

# Distinct implementation from fit_peak. Fees at effective k=5,6,7,8 or above.
terms = [(240,[360,150,150,78]),(240,[600,300,96,78]),(294,[600,360,300,76])]


def blocks_check(tables):
    n = 0
    tight = [0]*3
    for h in cat():
        D = [{v+1 for v in range(a.bit_length()) if a >> v & 1} for a in h]
        points = sorted(set().union(*D))
        for bits in product((0,1), repeat=len(points)):
            flags = {p for p, f in zip(points,bits) if f}
            seats = list(components(D, flags))
            for q,(regular,fresh) in enumerate(tables):
                value = sum(min(regular[i],fresh[i]) if ok else regular[i] for i,ok in seats)
                shift = terms[q][0]
                b = len(h)
                need = 600*(b-7)+(shift if b<7 else -shift if b>9 else 0)
                assert value>=need
                tight[q] += value==need
            n += 1
    assert n==5785 and all(tight)
    print('PASS painted blocks per tariff',n,'tight',tight)


def row_check(tables):
    n = [0]*5
    maxnet = [[-10000]*5 for _ in tables]
    no_adjust = [0]*3
    no_cut = [0]*3
    for z in product(range(5),repeat=4):
        if any(v>1+max(z[:i],default=0) for i,v in enumerate(z)):
            continue
        others = [z[:i]+z[i+1:] for i in range(4)]
        cost = {}
        for m in range(1,5):
            for i in range(m):
                fresh = int(z[i]!=0 and z[i] not in others[i])
                flags = tuple(j>=m for j in range(4) if j!=i)
                for q in product(range(4),repeat=3):
                    slot = key(q,others[i],flags)
                    cost[i,m,q] = tuple(t[fresh].get(slot,-6000) for t in tables)
        offsets = [1+sum(map(bool,v)) for v in others]
        for a,b,c,d,e,f in product(range(4),repeat=6):
            p = ((a,b,c),(a,d,e),(b,d,f),(c,e,f))
            k = [r+sum(q) for r,q in zip(offsets,p)]
            if min(k)<3:
                continue
            conflict = [(i,j) for i,j in combinations(range(4),2)
                        if z[i] and z[j] and z[i]!=z[j] and p[i][j-1]>1]
            for m in range(5):
                if any(j<m for i,j in conflict) or any(v<5 for v in k[m:]):
                    continue
                n[m] += 1
                down = {j for i,j in conflict if i<m}
                slot = [cost[i,m,p[i]] for i in range(m)]
                cut = m==3 and z[3] and c+e+f>4
                for idx,(_,debit) in enumerate(terms):
                    gross = sum(w[idx] for w in slot)
                    naive = gross - sum(debit[min(3,v-5)] for v in k[m:])
                    net = naive - sum(debit[min(3,max(0,k[j]-6))]-debit[min(3,k[j]-5)] for j in down)
                    no_adjust[idx] += naive>0 and not cut
                    no_cut[idx] += net>0
                    value = net - (3600 if cut else 0)
                    assert value<=0,(idx,m,z,p,k,net)
                    maxnet[idx][m] = max(maxnet[idx][m],value)
    print('PASS tested profiles per tariff',n,'maxima',maxnet)
    print('Failures without adjustment',no_adjust,'without cut',no_cut)
    assert sum(n)==707648 and all(no_adjust) and all(no_cut)


def coverage(write):
    # Read the independently regenerated base bound, then intersect all four tests.
    data = json.loads(Path('results/face-coverage.json').read_text())
    total = before = remaining = 0
    for case in data['cases']:
        e = case['e']
        profiles = case['profiles']
        old = case['remaining']
        for record in profiles:
            exc,split,base = record
            assert sum(exc)==e and sum(split)==18-e
            assert sum(d*(x+y) for d,(x,y) in enumerate(zip(exc,split),13))==276
            need = 600*sum((d-14)*x for d,x in enumerate(split,13))
            caps = [(sum(v*d*x for v,d,x in zip(debit,range(13,17),exc))-need)//304 for _,debit in terms]
            record[2] = min(base,*caps)
            if record[2]>=0 and e==6:
                assert exc==[0,0,0,6] and record[2]==0
        left = sum(q>=0 for u,v,q in profiles)
        case.update(before=old,remaining=left)
        print('e',e,'total',len(profiles),'after face',old,'remaining',left)
        total += len(profiles)
        before += old
        remaining += left
    assert total==4529 and before==3076
    print('New exclusions relative to Six',3569-remaining,'remaining',remaining)
    doc = json.dumps(data,separators=(',',':'))+'\n'
    p = Path('results/peak-coverage.json')
    if write:
        p.write_text(doc)
    assert p.read_text()==doc


if __name__=='__main__':
    import sys
    assert rates()==Path('proof/PeakRates.v').read_text()
    assert split_source()==tuple(Path('proof/Peak'+f+'.v').read_text() for f in ['Defs','Price'])
    tables = list(books())
    blocks_check(tables)
    row_check(tables)
    coverage('--write' in sys.argv)
