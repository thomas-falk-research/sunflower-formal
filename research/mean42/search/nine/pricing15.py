"""Optional discovery for a whole-star debit at degree fifteen."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
import json
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix
from retain import read
from find import build
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'eight'))
from try_shapes import five
from shapes16 import canonical

def classify(z,p):
    q,u=canonical(z,p)
    return (u,q)

def groups():
    def shape(F,a):
        p=tuple(sum(a&b=={x} for b in F) for x in sorted(a))
        z=tuple(next((next(iter(b-a))+1 for b in F if a-b=={x}),0) for x in sorted(a))
        return classify(z,p)
    hist=Counter()
    for masks in read()[2]:
        rows=[{i for i in range(v.bit_length()) if v>>i&1} for v in masks]
        hist[tuple(sorted(Counter(shape(rows,a) for a in rows).items()))]+=1
    print('degree 15 star profiles',sorted(hist.values()))
    return hist

def price(unit,fee13,fee14,fee16,limit):
    stars=groups()
    gs,keys,rows=build(five,classify)
    n=len(keys)
    h=2*n
    db=h+1
    shapes=sorted({c for g in stars for c,t in g})
    ids={c:db+3+i for i,c in enumerate(shapes)}
    L=db+3+len(ids)
    X,Y,V,rhs=[],[],[],[]
    def cut(t,b):
        for j,a in t:
            X.append(len(rhs));Y.append(j);V.append(a)
        rhs.append(b)
    for g in gs:
        cut([(i,-1) for i in g]+[(h,int(len(g)<=6)-int(len(g)>=10))],7-len(g))
    for i in range(n):cut([(i,-1),(n+i,1)],0)
    cut([(db+1,1),(db,-1)],0)
    for d,i in [(13,db),(14,db+1),(16,db+2)]:
        cut([(i,d),(L,-1)],14-d)
    for g in stars:
        cut([(ids[c],t) for c,t in g]+[(L,-1)],-1)
    used=set()
    for ks,ex in rows:
        ts=[]
        for j,cap,bad,c in ex:
            if bad:cap=min(cap,14)
            cap=max(13,cap)
            if j==1 and cap<16:break
            if j==1:ts.append([db+2])
            else:ts.append([db+min(cap,14)-13]+([ids[c]] if cap>=15 and c in ids else []))
        if len(ts)!=len(ex):continue
        for t in product(*ts):
            t=tuple(sorted(t))
            if (ks,t) in used:continue
            used.add((ks,t))
            cut([(i,1) for i in ks]+[(i,-1) for i in t],0)
    A=coo_matrix((V,(X,Y)),shape=(len(rhs),L+1)).tocsr()
    C=np.zeros(L+1);C[L]=1
    bds=[(-6,6)]*h+[(0,2)]+[(0,5)]*(L+1-db)
    r=linprog(C,A,rhs,bounds=bds,method='highs-ipm')
    print('LP only',r.fun,r.x[h:].round(5))
    fixed=[fee13,fee14,fee16]
    lo=np.array([-3*unit]*h+[0]+fixed+[16]*len(ids)+[limit])
    hi=np.array([unit]*h+[unit]+fixed+[unit]*len(ids)+[limit])
    obj=np.zeros_like(lo);obj[h]=1
    b=np.array(rhs)*unit
    r=milp(obj,integrality=1,bounds=Bounds(lo,hi),constraints=LinearConstraint(A,-np.inf,b),
           options={'time_limit':120,'mip_rel_gap':1})
    print('integer',r.message)
    w=r.x.round().astype(int)
    assert np.all(A@w<=b)
    print('unit',unit,'tail',w[h:],'rows',len(used))
    data=dict(unit=unit,shift=int(w[h]),fees=fixed,limit=limit,root=[[z,p,int(w[i])] for (z,p),i in ids.items()],
              weights=[int(x) for x in w[:h]])
    path=Path(__file__).with_name('ten.json')
    doc=json.dumps(data,separators=(',',':'))+'\n'
    if '--write' in sys.argv:path.write_text(doc)
    assert path.read_text()==doc

if __name__=='__main__':
    price(512,142,96,20,1360)
