"""Optional exact-integer schedule discovery specialized to the remaining degree mixes."""
from itertools import product
import sys
from pathlib import Path
import json
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'nine'))
from pricing15 import build, five, classify, groups

def constraints():
    stars=groups()
    gs,keys,rows=build(five,classify)
    n=len(keys)
    h=2*n+1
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
        cut([(i,-1) for i in g]+[(h-1,1),(h,int(len(g)<=6)-int(len(g)>=10))],7-len(g))
    for i in range(n):cut([(i,-1),(n+i,1)],0)
    cut([(db+1,1),(db,-1)],0)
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
    return A,np.array(rhs,dtype=int),ids,h,db,L

def generate(A,rhs,ids,h,db,L,name,unit,offset,shift,a,b,c,limit):
    fixed=[-offset, shift,a,b,c]
    lo=np.array([-3*unit]*(h-1)+fixed+[0]*len(ids)+[limit])
    hi=np.array([unit]*(h-1)+fixed+[unit]*len(ids)+[limit])
    obj=np.zeros(L+1)
    r=milp(obj,integrality=1,bounds=Bounds(lo,hi),constraints=LinearConstraint(A,-np.inf,rhs*unit),
           options={'time_limit':100})
    print(name,r.message,flush=True)
    if r.x is None:return
    w=r.x.round().astype(int)
    assert (w>=lo).all() and (w<=hi).all() and (A@w<=rhs*unit).all()
    data=dict(unit=unit,offset=offset,shift=shift,fees=[a,b,c],limit=limit,
              root=[[z,p,int(w[i])] for (z,p),i in ids.items()],weights=[int(x) for x in w[:h-1]])
    path=HERE/(name+'.json')
    doc=json.dumps(data,separators=(',',':'))+'\n'
    if '--write' in sys.argv:path.write_text(doc)
    assert path.read_text()==doc

if __name__=='__main__':
    args=constraints()
    for row in [('A',600,0,0,120,120,0,1500),('B',600,120,0,90,90,10,1230),
                ('C',600,0,0,120,110,0,1692)]:
        generate(*args,*row)
