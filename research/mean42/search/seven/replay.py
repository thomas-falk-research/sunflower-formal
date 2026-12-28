"""Literal coloured sets, all independent replacement flags, and integer accounts.

Use only the compact certificate, the original catalogue, and the independent
positional key. No numerical optimization or search routines are imported.
"""
from itertools import combinations, product
from functools import lru_cache
from pathlib import Path
import json
import sys
from render import source as rates_source, tables
from rules import source as rules_source
from certificate import key, cat

if not __debug__:
    raise RuntimeError('enable assertions')


def blocks(books):
    base,fresh,extra = books
    changed = {s:d for s,d in extra.items() if d}
    assert sorted(changed.values())==[-24,-20,-4,4,24]
    print('Nonzero changes in positional order',sorted(changed.items()))
    total = tight = lost = weak = 0
    mutation = False
    for j,h in enumerate(cat()):
        D = [{v+1 for v in range(a.bit_length()) if a>>v&1} for a in h]
        pts = sorted(set().union(*D))
        for bits in product((False,True),repeat=len(pts)):
            flags = {p for p, f in zip(pts,bits) if f}
            cost = plain = no_check = 0
            target = 1000*(len(h)-7)+520*((len(h)<=6)-(len(h)>=10))
            picked = []
            for S in D:
                nbr = sorted(S)
                pair = []
                repl = []
                pairs = []
                for v in nbr:
                    pair.append(sum(T&S=={v} for T in D))
                    hits = [T-S for T in D if T&S==S-{v}]
                    assert len(hits)<=1 and all(len(X)==1 for X in hits)
                    repl.append(next(iter(hits[0])) if hits else 0)
                    if v not in flags:
                        pairs.extend(T for T in D if T&S=={v})
                # Test each possible witness point by direct membership.
                can = not pairs or any(u not in S and u not in repl and all(u in T for T in pairs)
                                       for u in pts)
                s = key(tuple(pair),tuple(repl),tuple(v in flags for v in nbr))
                ordinary = base[s]
                cheaper = min(ordinary,fresh[s]) if can else ordinary
                correction = extra[s] if flags.intersection(repl) else 0
                cost += cheaper+correction
                plain += cheaper
                no_check += min(ordinary,fresh[s])+correction
                picked.append((s,can,correction))
            assert cost>=target
            if cost==target and not mutation:
                trial = [base.copy(),fresh.copy()]
                s,can,_ = picked[0]
                trial[int(can and fresh[s]<base[s])][s] -= 1
                result = sum((min(t[s] for t in trial) if v else trial[0][s])+u for s,v,u in picked)
                assert result<target
                print('REJECT one-unit price corruption at block',j,'marks',sorted(flags))
                mutation = True
            total += 1
            tight += cost==target
            weak += no_check<target
            lost += plain<target
    assert total==5785 and mutation and weak and lost
    print('PASS blocks',total,'tight',tight,'failures without signal',lost,'without exterior test',weak)


@lru_cache(None)
def all_signals(delta):
    # Four arbitrary bits. Ignore the additional equality/absence constraints.
    bills = []
    for marked in product((False,True),repeat=4):
        bills.append(sum(x for r,x in enumerate(delta) if any(marked[:r]+marked[r+1:])))
    return max(bills)


def rows(books):
    count = [0]*5
    maximum = [-10**6]*5
    loose = cut = ignore = missed = 0
    example = None
    for z in product(range(5),repeat=4):
        if any(v>1+max(z[:i],default=0) for i,v in enumerate(z)):
            continue
        other = [z[:i]+z[i+1:] for i in range(4)]
        slot = {}
        for m in range(1,5):
            for i in range(m):
                flags = tuple(j>=m for j in range(4) if j!=i)
                table = books[int(z[i]!=0 and z[i] not in other[i])]
                for q in product(range(4),repeat=3):
                    s = key(q,other[i],flags)
                    slot[i,m,q] = table.get(s,-12000),books[2].get(s,0)
        for p in product(range(4),repeat=6):
            a,b,c,d,e,f = p
            Q = ((a,b,c),(a,d,e),(b,d,f),(c,e,f))
            k = [1+sum(u)+sum(map(bool,t)) for u,t in zip(Q,other)]
            if min(k)<3:
                continue
            conflicts = [(i,j) for i,j in combinations(range(4),2)
                         if z[i] and z[j] and z[i]!=z[j] and Q[i][j-1]>1]
            for m in range(5):
                if min(k[m:],default=5)<5 or any(j<m for i,j in conflicts):
                    continue
                count[m] += 1
                v = [slot[i,m,Q[i]] for i in range(m)]
                delta = tuple(x[1] for x in v)+(0,)*(4-m)
                worst = all_signals(delta)
                assert worst==max(0,sum(delta)-min(0,*delta))
                total = sum(x[0] for x in v)+worst
                forced = {j for i,j in conflicts if i<m}
                penalty = sum(124 if k[j]-(j in forced)>=8 else 12000 for j in range(m,4))
                bonus = 12000 if m==3 and z[3] and c+e+f>=5 else 0
                value = total-penalty-bonus
                assert value<=0,(m,z,p,delta,k,value)
                maximum[m] = max(maximum[m],value)
                missed += total>bonus+124*(4-m)
                cut += total>penalty
                ignore += total>bonus+sum(124 if r>=8 else 12000 for r in k[m:])
                if value+sum(max(0,x) for x in delta)>worst:
                    loose += 1
                    if not example:
                        example = (m,z,p,delta,value,value+sum(max(0,x) for x in delta)-worst)
    assert sum(count)==707648 and loose and cut and ignore and missed
    print('PASS profiles',count,'maximum bills',maximum,'flag assignments',16*sum(count))
    print('Failures with independent signals',loose,'without shared cut',cut,
          'without failed-edge rule',ignore,'without degree or edge test',missed)
    print('Independent signal obstruction (m,z,p,changes,correct,relaxed)',example)


def coverage(write):
    data = json.loads(Path('results/peak-coverage.json').read_text())
    left = previous = 0
    for case in data['cases']:
        e = case['e']
        old = case['remaining']
        for p in case['profiles']:
            exc,split,limit = p
            if sum(exc[:3])==0:
                # The theorem applies exactly under saturation.
                p[2] = min(limit,(3984*e-24000)//496)
            if e<=6:
                assert p[2]<0
        n = sum(u>=0 for a,b,u in case['profiles'])
        case.update(before=old,remaining=n)
        left += n
        previous += old
        print('e',e,'total',len(case['profiles']),'after peak',old,'left',n)
    assert previous==3032 and left==3013
    print('PASS newly excluded vs Six',3569-left,'remaining',left)
    out = json.dumps(data,separators=(',',':'))+'\n'
    path = Path('results/seven-coverage.json')
    if write:
        path.write_text(out)
    assert out==path.read_text()


if __name__=='__main__':
    assert rates_source()==Path('proof/SignalRates.v').read_text()
    assert rules_source()==Path('proof/SignalDefs.v').read_text()
    t = tables()
    blocks(t)
    rows(t)
    coverage('--write' in sys.argv)
