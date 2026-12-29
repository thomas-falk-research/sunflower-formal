"""Optional MILP regeneration and exact checks of the saved integer vectors."""
import hashlib,json,resource,sys,time
from pathlib import Path
import numpy as np
import scipy
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csr_matrix,vstack
from build import HERE,read
sys.path.insert(0,str(HERE.parent/'zero'))
from optimize import model

def setup():
    A,t,h,db,ids,ls,L,_=model()
    # Remove the old ten-exception objective constraints. Retain the
    # unmarked degree-16 equalities, omitting tautological zero rows.
    keep=np.ones(len(t),dtype=bool)
    keep[A[:,L].nonzero()[0]]=False
    A.eliminate_zeros()
    keep &= np.diff(A.indptr)!=0
    assert np.all(t[np.diff(A.indptr)==0]==0)
    A=A[keep,:]
    t=t[keep]
    row=np.zeros(L+1,dtype=np.int64)
    row[db:db+2]=[-1,1]
    A=vstack([A,csr_matrix(row)]).tocsr()
    t=np.r_[t,0]
    # Block constraints have offset coefficient +1 and RHS 7-k.
    block=A[:,h-1].toarray().ravel()==1
    assert sum(block)==30036
    A=A.tolil()
    A[:,h]=csr_matrix((block & (t>=1)).astype(np.int64)).T
    A=A.tocsr()
    assert A.shape==(56360,3737)
    return A,t,h,db,ids,ls,L

def main():
    start=time.monotonic()
    print('Python',sys.version.split()[0],'NumPy',np.__version__,'SciPy',scipy.__version__)
    A,t,h,db,ids,ls,L=setup()
    for name in 'HIJ':
        data,w=read(name)
        print(name,hashlib.sha256((HERE/(name+'.json')).read_bytes()).hexdigest(),flush=True)
        u=data['unit']
        a,b=data['constant']
        fees={(d,tuple(map(tuple,c))):v for d,c,v in data['slots']}
        saved=np.array(data['weights']+[0,data['extra'],a,b]+
                       [fees[d,c] for d,c in ids if c]+w+[0],dtype=np.int64)
        lo=saved.copy()
        hi=saved.copy()
        lo[:h-1]=-3*u
        hi[:h-1]=u
        lo[db+2:ls]=0
        hi[db+2:ls]=u
        def check(v):
            assert np.issubdtype(v.dtype,np.integer)
            assert np.all(lo<=v) and np.all(v<=hi) and np.all(A@v<=t*u)
        check(saved)
        print('PASS exact constraints',A.shape,'maximum excess',max(A@saved-t*u),w,data['extra'],flush=True)
        if '--solve' in sys.argv:
            print('Feasibility, HiGHS default seed, limit 50 seconds',flush=True)
            r=milp(np.zeros(L+1),integrality=1,bounds=Bounds(lo,hi),
                   constraints=LinearConstraint(A,-np.inf,t*u),options={'time_limit':50})
            print(r.message)
            if r.x is not None:
                v=r.x.round().astype(np.int64)
                check(v)
                print('verified integer result, same prices as saved',np.array_equal(v,saved),flush=True)
    print('wall seconds',round(time.monotonic()-start,3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

if __name__=='__main__':main()
