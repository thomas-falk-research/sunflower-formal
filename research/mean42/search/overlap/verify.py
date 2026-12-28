"""Independent integer replay, negative tests and real-family controls.
Run from research/mean42. No scientific Python packages required.
"""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations, permutations
from pathlib import Path
from random import Random
import json
import re
import sys

from ledger import load, render, cat, key
from adjust import flagged, load_changes, render_changes
from model import constraints, keys

if not __debug__:
    sys.exit('Run with Python assertions enabled.')

BOOK, FIX = load(), load_changes()

def dual_check():
    rows = list(constraints())
    n = len(keys)
    assert (n,len(rows)) == (86,4053)
    dual = json.loads(Path(__file__).with_name('dual.json').read_text())
    terms = [(rows[int(i)],Fraction(v)) for i,v in dual.items()]
    assert all(v>0 for _,v in terms)
    lhs = [sum(v*a.get(i,0) for (a,_),v in terms) for i in range(n+1)]
    bound = -sum(v*b for (_,b),v in terms)
    assert lhs == [0]*n+[-1] and bound==Fraction(29,40)
    def feasible(b):
        w = [BOOK[k] for k in keys]+[b]
        return all(sum(t*w[i] for i,t in a.items())<=240*y for a,y in rows)
    assert feasible(174) and not feasible(173)
    print('PASS exact dual,',len(terms),'cuts out of',len(rows),
          'imply penalty >=',bound,'* 240 = 174. Penalty 173 rejected.')

def valid(f,r):
    return (len(f)==len(set(f)) and all(x.bit_count()==r for x in f)
            and all(not a&b==a&c==b&c for a,b,c in combinations(f,3)))

def bits(s):
    while s:
        yield s&-s
        s &= s-1

def support(h):
    u=0
    for s in h:
        u|=s
    return u

def charges(h,order,book=BOOK,fix=FIX):
    s=sum(order)
    p=tuple(sum(t&s==i for t in h) for i in order)
    u=[]
    for i in order:
        outside=[t&~s for t in h if t&s==s-i]
        assert len(outside)<=1
        u.append(outside[0] if outside else 0)
    u=tuple(u)
    return book[key(p,u)],{x:fix.get(flagged(p,u,j),0) for j,x in enumerate(order)}

def audit(h,book=BOOK,fix=FIX):
    total=0
    bypoint=Counter()
    for s in h:
        value,adjust=charges(h,tuple(bits(s)),book,fix)
        for order in permutations(bits(s)):
            assert charges(h,order,book,fix)==(value,adjust)
        total+=value
        bypoint.update(adjust)
    return total>=240*(len(h)-7) and all(t>=0 for t in bypoint.values())

def catalogue_check():
    H=cat()
    assert len(H)==72
    assert len(FIX)==19 and max(map(abs,FIX.values()))<=14
    assert max(BOOK.values())<=120
    exact_one=[]
    for h in H:
        assert valid(h,3) and all(a&b for a,b in combinations(h,2))
        assert audit(h)
        for mask in range(1<<support(h).bit_length()):
            if all((s&mask).bit_count()==1 for s in h):
                exact_one.append(len(h))
    assert max(exact_one)==6
    print('PASS 72 blocks, all triple orderings, all fixed neighbours.',
          'Maximum with exactly one coloured point per triple:',max(exact_one))
    # The preliminary rates had assigned -720 to both size-two signatures.
    assert sum(v==-600 for v in BOOK.values())==2
    bad={k:(-720 if v==-600 else v) for k,v in BOOK.items()}
    assert [i for i,h in enumerate(H) if not audit(h,bad)]==[2,3]
    negative={k:v for k,v in FIX.items() if v<0}
    assert any(not audit(h,fix=negative) for h in H)
    print('PASS countertests rejected preliminary size-two rates and unbalanced corrections.')

def full_table():
    # Build restricted growth strings independently, with zero denoting absence.
    colours=[z for z in product(range(5),repeat=4)
             if all(v<=max(z[:i],default=0)+1 for i,v in enumerate(z))]
    assert len(colours)==52
    marker=[0,0,0,0]
    peaks=[-10000]*3
    no_edge=0
    focal=0
    for z in colours:
        def entry(a,b,c):
            u=(a,b,c)
            return {p:(1+sum(p)+sum(map(bool,u)),BOOK.get(key(p,u),-720),
                       FIX.get(flagged(p,u,2),0))
                    for p in product(range(4),repeat=3)}
        A,B,C,D=[entry(*(z[:i]+z[i+1:])) for i in range(4)]
        for a,b,c,d,e,f in product(range(4),repeat=6):
            marker[0]+=1
            x,y,w,t=A[a,b,c],B[a,d,e],C[b,d,f],D[c,e,f]
            if min(x[0],y[0],w[0],t[0])<3:
                continue
            price=x[1]+y[1]+w[1]
            combined=price+x[2]+y[2]+w[2]
            def ok(i,j,p):
                return not (z[i]*z[j] and z[i]!=z[j] and p>1)
            triangle=ok(0,1,a) and ok(0,2,b) and ok(1,2,d)
            other=ok(0,3,c) and ok(1,3,e) and ok(2,3,f)
            if not (triangle and other) and price+t[1]>0:
                no_edge+=1
            if not triangle:
                continue
            marker[1]+=1
            peaks[0]=max(peaks[0],price)
            if other:
                marker[2]+=1
                peaks[1]=max(peaks[1],price+t[1])
            if t[0]>=7:
                marker[3]+=1
                peaks[2]=max(peaks[2],combined)
            elif combined>149:
                focal+=1
    assert marker[0]==52*4096 and peaks==[174,0,149],peaks
    assert no_edge and focal
    print('PASS profiles [raw, triangle, all four, triangle with k_d>=7]',marker)
    print('PASS exact maxima [three, four, corrected three]',peaks)
    print('Negative controls:',no_edge,'positive four-cost profiles without edge checks,',
          focal,'violations of 149 below the floor. Profiles are not families.')

def split(h):
    return all(not any(not b&c for b,c in combinations([s for s in h if s&a],2)) for a in h)

def family_check():
    h=cat()[67]
    crossed=[1+2*t for t in h]+[1+256*(t%64)+128*(t//64) for t in h]
    def cone(a,b):
        return [1+2*t for t in cat()[a]]+[1+512*t for t in cat()[b]]
    names=[('f15',cone(63,68)),('f16',cone(68,68)),('crossed',crossed)]
    sharp=Path('proof/Sharp.v').read_text()
    w50=list(map(int,re.search(r'Definition witness := \[([0-9;]+)\]',sharp)[1].split(';')))
    names.append(('W50',w50))
    rng=Random(184269)
    def stats(f):
        assert valid(f,4)
        e=set()
        for i in bits(support(f)):
            link=[s-i for s in f if s&i]
            assert valid(link,3)
            if split(link):
                root=link[0]
                halves=[[s for s in link if bool(root&s)==side] for side in (True,False)]
                for j,block in enumerate(halves):
                    assert all(b&c for b,c in combinations(block,2))
                    assert all(not b&c for b in block for c in halves[1-j])
                    assert audit(block)
            else:
                e.add(i)
                assert max(sum(not s&t for s in link) for t in link)<=8
        return len(e),sum(sum(bool(x&s) for x in e)>=2 for s in f)
    for name,f in names:
        if name!='W50':
            assert split([s-1 for s in f])==(name!='crossed')
        print('PASS',name,'size',len(f),'[exceptions, multiple-exception rows]',stats(f))
        for _ in range(12):
            g=[s for s in f if rng.randrange(5)]
            indices=list(bits(support(g)))
            new=[1<<a for a in rng.sample(range(64),len(indices))]
            perm=dict(zip(indices,new))
            assert stats(g)==stats([sum(perm[i] for i in bits(s)) for s in reversed(g)])
    print('PASS 48 fixed-seed subfamilies and relabelings (regression only).')

def count_check():
    # Necessary arithmetic inequalities. No existence or sufficiency is implied.
    states=[]
    for a,b,c in product(range(19),repeat=3):
        d=18-a-b-c
        if d<0 or 13*a+14*b+15*c+16*d!=276:
            continue
        for u,v,w,t in product(*(range(i+1) for i in (a,b,c,d))):
            n=u+v+w+t
            s=13*u+14*v+15*w+16*t
            stage1=414*s-3360*n>=5760
            stage2=stage1 and (u+v>0 or 389*s-3360*n>=5760)
            states.append((n,s,stage1,stage2))
    assert min(n for n,s,p,q in states if p)==2
    assert min(s for n,s,p,q in states if p and n==2)==31
    assert min(n for n,s,p,q in states if q)==3
    print('PASS',len(states),'degree and exception histograms. Minimum counts:',
          '2 for the first inequality, 3 with the second. Relaxation only.')

if __name__=='__main__':
    assert render(BOOK)==Path('proof/Rates.v').read_text()
    assert render_changes(FIX)==Path('proof/Increments.v').read_text()
    dual_check()
    catalogue_check()
    full_table()
    family_check()
    count_check()
