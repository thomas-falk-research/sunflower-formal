"""Optional discovery and exact constraint replay for prices.json.
This MILP proposes coefficients. The independent proof checks the coefficients
without relying on the search, its pruning, optimality or solver status."""
import csv,hashlib,json,resource,sys,time
from itertools import product
from pathlib import Path
import numpy as np
import scipy
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from represent import HERE,compress,read,read16,decode
from pricing15 import five
from find import build,signature

def histograms(leaves):
    result=set()
    for K in compress(leaves)[0]:
        D,points,_,_=decode(K)
        H=list(map(set,D))
        data=[]
        for Y in H:
            p=tuple(sum(Y&A=={i} for A in H) for i in sorted(Y))
            z=tuple(next((next(iter(A-Y))+1 for A in H if Y-A=={i}),0) for i in sorted(Y))
            data.append({sum(1<<i for i,v in zip(sorted(Y),t) if v):signature(p,z,t)
                         for t in product(range(2),repeat=3)})
        for mask in range(1<<len(points)):
            result.add(tuple(sorted(t[mask&m] for t,m in zip(data,K))))
    print('distinct marked whole-link histograms',len(result),flush=True)
    return result

def model():
    G={15:histograms(read()[2]),16:histograms(read16())}
    gs,keys,rows=build(five,mark_slots=True)
    n=len(keys)
    h=2*n+1
    db=h+1
    keylist=[(13,None),(14,None)]+sorted({(d,c) for d,H in G.items() for g in H for c in g})
    ids={k:i+db for i,k in enumerate(keylist)}
    ls=db+len(ids)
    L=ls+4
    X,Y,V,rhs=[],[],[],[]
    def cut(t,b):
        for j,a in t:
            X.append(len(rhs))
            Y.append(j)
            V.append(a)
        rhs.append(b)
    for g in gs:
        cut([(i,-1) for i in g]+[(h-1,1),(h,int(len(g)<=6)-int(len(g)>=10))],7-len(g))
    for i in range(n):cut([(i,-1),(n+i,1)],0)
    for d in (13,14):cut([(ids[d,None],d),(ls+d-13,-1)],14-d)
    for d in (16,15):
        for g in G[d]:cut([(ids[d,c],1) for c in g]+[(ls+d-13,-1)],14-d)
    used=set()
    for ks,ex in rows:
        ts=[]
        for j,cap,bad,c in ex:
            if bad:cap=min(cap,14)
            cap=max(13,cap)
            allowed=range(13,min(cap,15)+1) if j!=1 else range(16,cap+1)
            ts.append([ids[d,None] if d<=14 else ids[d,c] for d in allowed if d<=14 or (d,c) in ids])
        for t in product(*ts):
            t=tuple(sorted(t))
            if (ks,t) in used:continue
            used.add((ks,t))
            cut([(i,1) for i in ks]+[(i,-1) for i in t],0)
    with open('results/range-ten.csv') as f:
        hist=sorted({tuple(map(int,r[:4])) for r in list(csv.reader(f))[1:]})
    for a,b,c,d in hist:
        # There are sixteen split components at ten exceptions.
        cut([(ls,a),(ls+1,b),(ls+2,c),(ls+3,d),(L,-1),(h-1,-16)],0)
    for (d,c),j in ids.items():
        if d==16:
            p,_,z=zip(*c)
            i=ids[d,signature(p,z,(0,0,0))]
            cut([(j,1),(i,-1)],0)
            cut([(i,1),(j,-1)],0)
    A=coo_matrix((V,(X,Y)),shape=(len(rhs),L+1),dtype=np.int64).tocsr()
    return A,np.array(rhs,dtype=np.int64),h,db,ids,ls,L,keys

def main():
    start=time.monotonic()
    print('Python',sys.version.split()[0],'NumPy',np.__version__,'SciPy',scipy.__version__)
    for p in map(Path,['results/range-ten.csv','results/nine-numeric15.txt','results/eight-numeric16.txt',
                       'proof/TripleCensus.v','search/zero/prices.json']):
        print(hashlib.sha256(p.read_bytes()).hexdigest(),p)
    A,rhs,h,db,ids,ls,L,keys=model()
    print('matrix',A.shape,'variables integral',flush=True)
    assert A.shape==(56380,3737)
    u=2400
    low=np.array([-3*u]*(h-1)+[-378,0]+[0]*(L+1-db))
    up=np.array([u]*(h-1)+[-378,0]+[u]*(ls-db)+[5*u]*4+[24*u-1])
    low[db:db+2]=up[db:db+2]=[480,360]
    def check(v):
        assert np.issubdtype(v.dtype,np.integer)
        assert np.all(v>=low) and np.all(v<=up) and np.all(A@v<=rhs*u)
        print('PASS exact matrix check, maximum excess',max(A@v-rhs*u),'losses and objective',v[ls:])
    data=json.loads((HERE/'prices.json').read_text())
    charges={(d,tuple(map(tuple,c))):v for d,c,v in data['slots']}
    saved=np.array(data['weights']+[data['offset'],0]+data['constant']+
                   [charges[d,c] for d,c in ids if c]+[3840,5040,5097,5328,57599])
    check(saved)
    if '--solve' in sys.argv:
        print('Feasibility only, default HiGHS seed, 40 second limit')
        r=milp(np.zeros(L+1),integrality=1,bounds=Bounds(low,up),
               constraints=LinearConstraint(A,-np.inf,rhs*u),options={'time_limit':40})
        print(r.message)
        if r.x is not None:
            v=r.x.round().astype(np.int64)
            check(v)
            print('same vector as saved',np.array_equal(saved,v))
    print('wall seconds',round(time.monotonic()-start,3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':main()
