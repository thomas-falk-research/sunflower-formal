"""Exact tests of two experimental price schedules, independent of the LP.
No change to the list of formally excluded cases follows from this script.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
from render import blocks
from certificate import cat, components, key

if not __debug__:
    raise RuntimeError('enable assertions')

MODES = ('two','five')
R = range(4)
PAIRS = list(combinations(R,2))


def read_book(mode):
    data = json.loads(Path(__file__).with_name('trial-'+mode+'.json').read_text())
    keys = sorted({k for _,group in blocks() for k in group})
    ids = [(k,b) for k in keys for b in (range(2) if any(v[1] for v in k) else [0])]
    n = len(ids)
    assert n==1046 and len(data)==2*n+6
    assert data[2*n:]==[0,320,320,320,56 if mode=='two' else 0,8400]
    assert all(type(v) is int and -3600<=v<=1200 for v in data[:2*n])
    table = {}
    for j in (0,1):
        book = dict(zip(ids,data[j*n:j*n+n]))
        for k in keys:
            for low in (0,1):
                table[k,j,low] = book[k,low if (k,1) in book else 0]
    return table


def check_blocks(tables):
    count = 0
    tight = Counter()
    for h in cat():
        H = [{v+1 for v in range(r.bit_length()) if r>>v&1} for r in h]
        pts = sorted(set().union(*H))
        for a in product(range(3),repeat=len(pts)):
            marked = {x for x,b in zip(pts,a) if b}
            low = {x for x,b in zip(pts,a) if b==2}
            jobs = [(k,f,int(bool(S&low))) for (k,f),S in zip(components(H,marked),H)]
            for mode,t in tables.items():
                total = sum(min(t[k,j,b] for j in range(1+int(f))) for k,f,b in jobs)
                assert total>=1200*(len(H)-7)
                tight[mode]+=total==1200*(len(H)-7)
            count += 1
    assert count==95770
    print('PASS',count,'block markings per book. Tight',dict(tight))


@cache
def possible(z,p):
    # Independent literal test of the five observed patterns up to permutation.
    if sum(map(bool,z))==1:
        i = next(i for i,a in enumerate(z) if a)
        return p[i]<=1 and sum(p)-p[i]==6
    if all(z):
        if len(set(z))==1:
            return p==(3,3,3)
        if len(set(z))==2:
            i = next(i for i,a in enumerate(z) if z.count(a)==1)
            return p[i]>=2 and p[:i]+p[i+1:]==(1,1)
    return False


def check_rows(tables):
    # At most two debit values. A low exception can be anywhere.
    # For each allowed high subset, use all positional bit patterns.
    tests = Counter()
    relaxed = Counter()
    tight = Counter()
    for z in product(range(5),repeat=4):
        if any(a>1+max(z[:i],default=0) for i,a in enumerate(z)):
            continue
        labels = [z[:i]+z[i+1:] for i in R]
        present = [sum(map(bool,v)) for v in labels]
        opts = {}
        for m in range(1,5):
            for i in range(m):
                flags = tuple(j>=m for j in R if j!=i)
                fresh = int(z[i]!=0 and z[i] not in labels[i])
                for p in product(range(4),repeat=3):
                    k = key(p,labels[i],flags)
                    for mode,t in tables.items():
                        opts[m,i,p,mode] = tuple(t.get((k,fresh,b),-12000) for b in (0,1))
        for a,b,c,d,e,f in product(range(4),repeat=6):
            cells = ((a,b,c),(a,d,e),(b,d,f),(c,e,f))
            k = [1+present[i]+sum(cells[i]) for i in R]
            if min(k)<3:
                continue
            bad = [(x,y) for (x,y),p in zip(PAIRS,(a,b,c,d,e,f))
                   if z[x] and z[y] and z[x]!=z[y] and p>1]
            for m in range(1,5):
                if any(y<m for x,y in bad) or min(k[m:],default=5)<5:
                    continue
                if m==3 and z[3] and sum(cells[3])>4:
                    continue
                must_low = {y for x,y in bad if x<m}
                for i in range(m,4):
                    if (k[i]<8 or (all(labels[i][:2]) and not labels[i][2] and cells[i][:2]==(3,3))):
                        must_low.add(i)
                trial = {'two':{i for i in range(m,4) if present[i]==2},
                         'five':{i for i in range(m,4) if not possible(labels[i],cells[i])}}
                costs = {mode:tuple(sum(opts[m,i,cells[i],mode][v] for i in range(m)) for v in (0,1))
                         for mode in MODES}
                for flags in product((0,1),repeat=4-m):
                    low = {m+i for i,v in enumerate(flags) if v}
                    if not must_low<=low:
                        continue
                    for mode,fee in zip(MODES,(56,0)):
                        excess = costs[mode][int(bool(low))]-320*len(low)-fee*(4-m-len(low))
                        if trial[mode]<=low:
                            assert excess<=0,(mode,m,z,cells,low)
                            tests[mode]+=1
                            tight[mode]+=excess==0
                        elif excess>0:
                            relaxed[mode]+=1
    for mode in MODES:
        assert tests[mode]>tight[mode]>0 and relaxed[mode]>0
        print(mode,'PASS row tests',tests[mode],'tight',tight[mode],
              'failures if the trial restriction is removed',relaxed[mode])


def impact():
    data = json.loads(Path('results/eight-coverage.json').read_text())
    rows = [r for r in data['cases'][8]['profiles'] if r[4]>=0]
    assert len(rows)==354
    later = json.loads(Path('results/refined-coverage.json').read_text())
    residual = {(tuple(h),tuple(s)) for h,s,_,_,cap,_ in later['cases'][8]['profiles'] if cap>=0}
    assert len(residual)==291
    for mode,high in zip(MODES,(56,0)):
        loss = [1200*(d-14)+d*(320 if d<16 else high) for d in range(13,17)]
        hits = Counter()
        extra = 0
        for h,s,*_ in rows:
            if sum(a*b for a,b in zip(loss,h))<24*1200:
                hits[tuple(h)] += 1
                extra += (tuple(h),tuple(s)) in residual
        print(mode,'loss vector',loss,'prospective count',sum(hits.values()),'of',len(rows))
        print('Additional prospective count after Refined',extra,'of',len(residual))
        assert (sum(hits.values()),extra)==((99,81) if mode=='two' else (198,174))
        print('Prospective exceptional histograms and counts',sorted(hits.items()))
    print('These scenarios are unproved. The certified ledger is unchanged.')


if __name__=='__main__':
    tables = {m:read_book(m) for m in MODES}
    check_blocks(tables)
    check_rows(tables)
    impact()
