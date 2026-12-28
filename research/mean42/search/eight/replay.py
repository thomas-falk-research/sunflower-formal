"""Independent positional and literal-set checks. No solver or discovery import."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from render import prices, render
from certificate import key, components, cat

if not __debug__:
    raise RuntimeError('enable assertions')


def check_blocks(tables,unit=1240,shift=420):
    count = tight = weakened = inconsistent = 0
    corrupted = None
    for n, h in enumerate(cat()):
        H = [{j+1 for j in range(a.bit_length()) if a>>j & 1} for a in h]
        pts = sorted(set().union(*H))
        for labels in product(range(3), repeat=len(pts)):
            exc = {x for x,b in zip(pts,labels) if b}
            low = {x for x,b in zip(pts,labels) if b==2}
            slots = list(components(H,exc))
            def value(t, relax=False, rotate=False):
                total = 0
                for Y,(k,fresh) in zip(H,slots):
                    modes = (0,1) if rotate else (int(bool(Y & low)),)
                    total += min(t[i+2*j][k] for i in modes for j in range(1+int(fresh or relax)))
                return total
            target = unit*(len(H)-7) + (shift if len(H)<7 else -shift if len(H)>=10 else 0)
            slack = value(tables)-target
            assert slack>=0
            count += 1
            tight += slack==0
            weakened += value(tables,relax=True)<target
            inconsistent += value(tables,rotate=True)<target
            if not slack and corrupted is None:
                corrupted = [t.copy() for t in tables]
                k, fresh = slots[0]
                mode = int(bool(H[0]&low))
                pos = mode + 2*int(fresh and tables[mode+2][k]<tables[mode][k])
                corrupted[pos][k] -= 1
                assert value(corrupted)<target
                print('REJECT decrement on tight block',n,'marking',labels,'position',pos)
    assert corrupted
    if unit==1240:
        assert inconsistent and weakened
    assert count==sum(3**max(h,default=0).bit_length() for h in cat())
    print('PASS',count,'block markings, tight',tight)
    print('ABLATE common exterior',weakened,'failures, independent low bits per incidence',inconsistent)


def check_rows(tables,fees=(422,303,200,110)):
    # Use all low-position subsets, without pushing any designated point last.
    positions = range(4)
    pairs = list(combinations(positions,2))
    count = Counter()
    words = 0
    ablate = Counter()
    high = {}
    tight = Counter()
    def fee(d):
        return fees[max(13,d)-13]
    for z in product(range(5),repeat=4):
        if any(v>1+max(z[:i],default=0) for i,v in enumerate(z)):
            continue
        words += 1
        others = [z[:i]+z[i+1:] for i in positions]
        base = [1+sum(bool(t) for t in leaves) for leaves in others]
        q = {}
        for m in range(1,5):
            for i in range(m):
                flags = tuple(j>=m for j in positions if j!=i)
                fresh = int(z[i]!=0 and z[i] not in others[i])
                for low in (0,1):
                    book = tables[low+2*fresh]
                    q[m,i,low] = {cells:book.get(key(cells,others[i],flags),-12400)
                                  for cells in product(range(4),repeat=3)}
        for p in product(range(4),repeat=6):
            cells = [tuple(x for e,x in zip(pairs,p) if i in e) for i in positions]
            k = [base[i]+sum(cells[i]) for i in positions]
            if min(k)<3:
                continue
            bad = [(a,b) for (a,b),v in zip(pairs,p) if z[a] and z[b] and z[a]!=z[b] and v>=2]
            for m in range(1,5):
                if any(b<m for a,b in bad) or min(k[m:],default=5)<5:
                    continue
                T = 0
                if m==3 and z[3] and sum(cells[3])>4:
                    T = 12400
                caps, old, no_twin, no_second, no_initial = [], [], [], [], []
                for i in range(m,4):
                    failed = any(a<m and b==i for a,b in bad)
                    twin = all(others[i][:2]) and not others[i][2] and cells[i][:2]==(3,3)
                    first = min(16, k[i]+8-int(failed))
                    top = 15 if twin else 16
                    d = 16 if not failed else (14 if m>=2 else 15)
                    caps.append(min(first,top,d))
                    old.append(first)
                    no_twin.append(min(first,d))
                    no_second.append(min(first,top,16-int(failed)))
                    # Without the d=16 lemma, excluding 15 alone does not exclude 16.
                    no_initial.append(min(first,top) if min(first,top)==16 else min(first,top,d))
                offers = [sum(q[m,i,b][cells[i]] for i in range(m)) for b in (0,1)]
                for low in product((0,1),repeat=4-m):
                    b = int(any(low))
                    def charge(ds):
                        return sum(fee(min(d,15)) if l else fee(16) if d==16 else 12400
                                   for l,d in zip(low,ds))
                    net = offers[b]-charge(caps)
                    assert net<=T,(m,z,p,low,net,T)
                    count[m,b] += 1
                    high[m,b] = max(high.get((m,b),-100000),net-T)
                    tight[m,b] += net==T
                    if net>0:
                        ablate['three-split cut'] += 1
                    if offers[0]-charge(caps)>T:
                        ablate['always plain'] += 1
                    for name,c in [('both extensions and twins',old),('twin',no_twin),
                                   ('degree 15',no_second),('degree 16',no_initial)]:
                        if c!=caps and offers[b]-charge(c)>T:
                            ablate[name] += 1
    assert words==52 and max(high.values())==0
    print('PASS',words,'words x 4096 cell tuples. Admissible sorted classes, all low subsets')
    for m,b in sorted(count):
        print('split',m,'has low',b,'tests',count[m,b],'tight',tight[m,b],'max excess',high[m,b])
    print('ABLATE failures',sorted(ablate.items()))
    if fees==(422,303,200,110):
        assert all(ablate[k] for k in ['degree 16','degree 15','twin','always plain','three-split cut'])
        assert 4*(-min(map(fee,range(13,17))))==-440
    assert fee(16)==min(fees)
    print('PASS all-exceptional rows at most',-4*fee(16),'independently of colours and cells')


if __name__=='__main__':
    assert render()==Path('proof/MixRates.v').read_text()
    check_blocks(prices())
    check_rows(prices())
