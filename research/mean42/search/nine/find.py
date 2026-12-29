"""Optional discovery. A low point here means an exception of degree below 16.

The marking stays fixed across the whole split block. The rate retains the
individual marking of each of the three neighbours.
Run from research/mean42. The checked proof uses only the saved integers.
"""
import sys
import json
import resource
import time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'named'))
from fit import cat, labels, E, R, product, signature, np, scipy, milp, Bounds, LinearConstraint, coo_matrix
from scipy.optimize import linprog


def build(ceiling=None,record=None,*,mark_slots=False):
 dom = 3
 def key(p,u,q):
    return signature(p,u,q)
 gs=set(); keys=set()
 for h in cat():
    pts=sorted({1<<i for x in h for i in range(x.bit_length()) if x>>i&1})
    hrow=[]
    for s in h:
        a=tuple(y for y in pts if s&y)
        p=tuple(sum(x&s==y for x in h) for y in a)
        u=tuple(next((x^s^y for x in h if x&s==s^y),0) for y in a)
        opts={}
        for flags in product(range(dom),repeat=3):
            t=key(p,u,flags);keys.add(t)
            edges=[x&~s for x in h if (x&s).bit_count()==1 and not flags[a.index(x&s)]]
            ok=not edges or any(all(x&v for x in edges) for v in pts if v not in u)
            opts[flags]=t,ok
        hrow.append(([pts.index(y) for y in a],opts))
    for marks in product(range(dom),repeat=len(pts)):
        gs.add(tuple(sorted(opts[marks[i],marks[j],marks[k]] for (i,j,k),opts in hrow)))
 ix={k:i for i,k in enumerate(sorted(keys))};n=len(ix)
 gs=[tuple(ix[t]+n*b for t,b in g) for g in sorted(gs)]
 print('blocks',len(gs),n,flush=True)
 rows=set()
 for z in labels():
    t=sum(map(bool,z))
    for m in range(1,5):
        caps=[1 if b<m and z[a] and z[b] and z[a]!=z[b] else 3 for a,b in E]
        marked=[(0,)*m+q for q in product(range(1,dom),repeat=4-m)]
        maps={q:[{p:ix.get(key(p,z[:i]+z[i+1:],q[:i]+q[i+1:])) for p in product(range(4),repeat=3)} for i in range(m)] for q in marked}
        for p in product(*(range(v+1) for v in caps)):
            a,b,c,d,e,f=p
            counts=((a,b,c),(a,d,e),(b,d,f),(c,e,f))
            if any(maps[marked[0]][i][counts[i]]==None for i in range(m)):continue
            k=tuple(1+sum(counts[i])+t-bool(z[i]) for i in R)
            if min(k)<3 or min(k[m:],default=5)<5:continue
            if m==3 and z[3] and sum(counts[3])>4:continue
            ex=[]
            for i in range(m,4):
                bad=any(z[i] and z[j] and z[i]!=z[j] and counts[i][j]>1 for j in range(m))
                cap=min(k[i]+8-int(bad),16-int(bool(bad)))
                # Two split neighbours, with the third replacement absent.
                if m>=2 and z[0] and z[1] and not z[5-i] and counts[i][0]==counts[i][1]==3:
                    cap=min(cap,15)
                if ceiling is not None:
                    cap=min(cap,ceiling(z[:i]+z[i+1:],counts[i]))
                extra=() if record is None else (record(z[:i]+z[i+1:],counts[i]),)
                if mark_slots:
                    extra=(signature(counts[i],z[:i]+z[i+1:],(1,)*m+(0,)*(3-m)),)
                ex.append((cap,bool(bad) and m>=2)+extra)
            for q in marked:
                ids=tuple(sorted(maps[q][i][counts[i]]+n*(bool(z[i]) and z.count(z[i])==1) for i in range(m)))
                rows.add((ids,tuple(sorted((r,)+v for r,v in zip(q[m:],ex)))))
 print('rows',len(rows),flush=True)
 return gs,sorted(keys),sorted(rows)

def solve(ceiling,name='tri.json',unit=208,fees=(63,43,27,12),limit=616):
 fees=list(fees)
 start=time.monotonic()
 print('Python',sys.version.split()[0],'NumPy',np.__version__,'SciPy',scipy.__version__)
 gs,keys,rows=build(ceiling)
 n=len(keys);h=2*n;db=h+1;L=db+4
 X,Y,V,rhs,desc=[],[],[],[],[]
 def cut(t,b,d=None):
    for j,a in t:
        X.append(len(rhs));Y.append(j);V.append(a)
    rhs.append(b);desc.append(d)
 for g in gs:cut([(i,-1) for i in g]+[(h,int(len(g)<=6)-int(len(g)>=10))],7-len(g),g)
 for i in range(n):cut([(i,-1),(n+i,1)],0)
 for i in range(3):cut([(db+i+1,1),(db+i,-1)],0)
 for d in range(13,17):cut([(db+d-13,d),(L,-1)],14-d,d)
 used=set()
 for ids,ex in rows:
    ts=[]
    for j,cap,bad in ex:
        if bad:cap=min(cap,14)
        cap=max(13,cap)
        if j==1 and cap<16:break
        ts.append(db+min(cap,17-j)-13)
    if len(ts)!=len(ex):continue
    ts=tuple(sorted(ts))
    if (ids,ts) in used: continue
    used.add((ids,ts))
    cut([(i,1) for i in ids]+[(i,-1) for i in ts],0,(ids,ex))
 print('row inequalities',len(used))
 A=coo_matrix((V,(X,Y)),shape=(len(rhs),L+1)).tocsr()
 C=np.zeros(L+1);C[L]=1
 bds=[(-6,6)]*h+[(0,2)]+[(0,5)]*5
 r=linprog(C,A,rhs,bounds=bds,method='highs-ipm')
 print('continuous discovery only',r.message,r.fun,r.x[h:].round(8))
 b=np.array(rhs)*unit
 lo=np.array([-3*unit]*h+[0]+fees+[limit])
 hi=np.array([unit]*h+[unit]+fees+[limit])
 obj=np.zeros_like(lo); obj[h]=1
 r=milp(obj,integrality=1,bounds=Bounds(lo,hi),constraints=LinearConstraint(A,-np.inf,b),options={'time_limit':30,'mip_rel_gap':1})
 print(unit,r.message,flush=True)
 assert r.x is not None
 w=r.x.round().astype(int)
 assert np.all(A@w<=b)
 print('integers',unit,w[h:],min(w),max(w))
 path=Path(__file__).with_name(name)
 doc=json.dumps([int(x) for x in w])+'\n'
 if '--write' in sys.argv:path.write_text(doc)
 else:
    assert doc==path.read_text()
    print('matches checked file',name)
 print('wall_s',round(time.monotonic()-start,3),'maxrss_KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=='__main__':
 sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'eight'))
 from try_shapes import five
 solve(five)
