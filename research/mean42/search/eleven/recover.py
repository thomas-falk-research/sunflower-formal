"""Optional LP screen and exact MILP recovery for the four follow-up tests."""
import csv,hashlib,sys,time,resource
from pathlib import Path
import numpy as np
import scipy
from scipy.sparse import csr_matrix,vstack
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from expand import NAMES,read_data,HERE
sys.path.insert(0,str(HERE.parent/'zero'))
from optimize import model

TARGETS={
    'D':[(0,0,10,1),(0,0,11,0),(0,1,10,0),(1,0,8,2),(1,0,9,1)],
    'E':[(0,4,0,7),(0,5,0,6),(0,6,0,5)],
    'F':[(2,1,4,4)],
    'G':[(1,3,1,6),(1,4,1,5)]}

def main():
    start=time.monotonic()
    print('Python',sys.version.split()[0],'NumPy',np.__version__,'SciPy',scipy.__version__)
    A,rhs,h,db,ids,ls,L,keys=model()
    # Drop the previous ten-exception targets. Enforce fee13 >= fee14.
    m=np.ones(len(rhs),bool)
    m[A[:,L].nonzero()[0]]=False
    row=np.zeros(L+1,dtype=np.int64)
    row[db:db+2]=[-1,1]
    M=vstack([A[m,:],csr_matrix(row)]).tocsr()
    T=np.r_[rhs[m],0]
    bounds=[(-3,1)]*(h-1)+[(-1,1),(0,0)]+[(0,1)]*len(ids)+[(-2,20)]*4+[(0,60)]
    with open('results/zero-eleven.csv') as f:
        hist=[tuple(map(int,r[:4])) for r in list(csv.reader(f))[1:]]
    assert len(set(hist))==56
    if '--screen' in sys.argv:
        for t in sorted(set(hist)):
            c=np.zeros(L+1)
            c[ls:L]=t
            c[h-1]=-14
            r=linprog(c,M,T,bounds=bounds,method='highs-ipm')
            print(t,hist.count(t),r.status,r.fun,flush=True)
    for n in NAMES:
        data,w,target=read_data(n)
        print(n,hashlib.sha256((HERE/(n+'.json')).read_bytes()).hexdigest(),w,target,flush=True)
        ts=TARGETS[n]
        mat=np.zeros((len(ts),L+1),dtype=np.int64)
        mat[:,ls:L]=ts
        mat[:,h-1]=-14
        mat[:,L]=-1
        B=vstack([M,csr_matrix(mat)]).tocsc()
        R=np.r_[T,np.zeros(len(ts),dtype=np.int64)]
        u=data['unit']
        lo=np.array([a for a,b in bounds])*u
        hi=np.array([b for a,b in bounds])*u
        lo[h-1]=hi[h-1]=data['offset']
        lo[db:db+2]=hi[db:db+2]=data['constant']
        hi[L]=u*24-1
        fees={(d,tuple(map(tuple,c))):v for d,c,v in data['slots']}
        saved=np.array(data['weights']+[data['offset'],0]+data['constant']+
                       [fees[d,c] for d,c in ids if c]+[v-2*data['offset'] for v in w]+[hi[L]])
        def check(v):
            assert np.issubdtype(v.dtype,np.integer)
            assert np.all(lo<=v) and np.all(v<=hi) and np.all(B@v<=R*u)
        check(saved)
        print('PASS exact constraints',B.shape,'max excess',max(B@saved-R*u),flush=True)
        if '--solve' in sys.argv:
            obj=np.zeros(L+1)
            obj[L]=1
            r=linprog(obj,B,R,bounds=bounds,method='highs-ipm')
            print('LP',r.status,r.fun,'default HiGHS seed, integer feasibility limit 30s')
            assert r.x is not None
            assert round(u*r.x[h-1])==data['offset'] and np.array_equal(np.round(u*r.x[db:db+2]),data['constant'])
            alt=milp(np.zeros(L+1),integrality=1,bounds=Bounds(lo,hi),
                     constraints=LinearConstraint(B,-np.inf,R*u),options={'time_limit':30})
            print(alt.message)
            if alt.x is not None:
                v=alt.x.round().astype(np.int64)
                check(v)
                print('same prices as saved',np.array_equal(v[:ls],saved[:ls]),'before tightening',v[ls:L])
    print('wall seconds',round(time.monotonic()-start,3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

if __name__=='__main__':main()
