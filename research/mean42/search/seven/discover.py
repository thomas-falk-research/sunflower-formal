"""Optional integer price discovery for the six-exception case.

The objective minimizes total absolute change between the two signal states.
Nothing here is imported by the independent arithmetic checker.
"""
import sys
import json
from pathlib import Path
import time
import resource
from render import blocks
from fit import cat, labels, E, R, product, signature, np, scipy, milp, Bounds, LinearConstraint, coo_matrix


def data():
    keys=sorted(set(k for _,q in blocks() for k in q))
    ix={k:i for i,k in enumerate(keys)}
    n=len(keys)
    groups=set()
    for h in cat():
        pts=sorted({1<<i for x in h for i in range(x.bit_length()) if x>>i&1})
        for bits in product([0,1],repeat=len(pts)):
            mask=sum(x*y for x,y in zip(pts,bits))
            group=[]
            for s in h:
                a=tuple(y for y in pts if s&y)
                p=tuple(sum(x&s==y for x in h) for y in a)
                u=tuple(next((x^s^y for x in h if x&s==s^y),0) for y in a)
                key=signature(p,u,tuple(bool(y&mask) for y in a))
                edges=[x&~s for x in h if (x&s).bit_count()==1 and not x&s&mask]
                ok=not edges or any(all(x&v for x in edges) for v in pts if v not in u)
                group.append((ix[key]+n*ok,bool(any(mask&x for x in u))))
            groups.add(tuple(sorted(group)))
    rows=set()
    for z in labels():
        t=sum(map(bool,z))
        for m in range(1,5):
            caps=[1 if b<m and z[a] and z[b] and z[a]!=z[b] else 3 for a,b in E]
            codes=[{p:ix.get(signature(p,z[:i]+z[i+1:],tuple(j>=m for j in R if j!=i))) for p in product(range(4),repeat=3)} for i in range(m)]
            for p in product(*(range(v+1) for v in caps)):
                a,b,c,d,e,f=p
                counts=((a,b,c),(a,d,e),(b,d,f),(c,e,f))
                ids=tuple(codes[i][counts[i]] for i in range(m))
                if None in ids:continue
                k=tuple(1+sum(counts[i])+t-bool(z[i]) for i in R)
                if min(k)<3 or min(k[m:],default=8)<8:continue
                if any(k[j]==8 and z[j] and z[i] and z[i]!=z[j] and counts[j][i]>=2 for i in range(m) for j in range(m,4)):continue
                if m==3 and z[3] and sum(counts[3])>4:continue
                ids=tuple(i+len(ix)*(int(bool(z[r])) and z.count(z[r])==1) for r,i in enumerate(ids))
                rows.add((ids,z))
    return sorted(groups),keys,sorted(rows)


def go():
    start=time.monotonic()
    gs,keys,rows=data()
    n=len(keys)
    h=4*n;loss=h+1
    X,Y,V,rhs=[],[],[],[]
    def cut(t,b):
        for j,a in t:
            X.append(len(rhs));Y.append(j);V.append(a)
        rhs.append(b)
    def number(i,b): return i+2*n*(b and (sum(x[1] for x in keys[i%n])==1))
    for g in gs:cut([(number(i,b),-1) for i,b in g]+[(h,int(len(g)<7)-int(len(g)==10))],7-len(g))
    for j in range(n):
        for k in [0,2]:cut([(j+(k+1)*n,1),(j+k*n,-1)],0)
        for d in [-1,1]:cut([(j,d),(j+n,-d),(j+2*n,-d),(j+3*n,d)],0)
    # -2 activates none, -1 activates all. For a single flagged
    # replacement, exactly the indicated slot misses the change.
    costs=set()
    for ids,z in rows:
        for j in [-2,-1,*range(len(ids))]:
            v=tuple(sorted(number(i,j!=-2 and r!=j) for r,i in enumerate(ids)))
            if v in costs:continue
            costs.add(v)
            cut([(x,1) for x in v]+[(loss,len(ids)-4)],0)
    for i in range(n):
        allowed=sum(x[1] for x in keys[i])==1
        for j in (i,i+n):
            if not allowed:
                cut([(j,1),(j+2*n,-1)],0);cut([(j,-1),(j+2*n,1)],0)
            else:
                for d in (-1,1):cut([(j,d),(j+2*n,-d),(h+2+i,-1)],0)
    A=coo_matrix((V,(X,Y)),shape=(len(rhs),loss+1+n)).tocsr()
    scale=1000
    bds=[(-3000,1800)]*h+[(0,1400),(124,124)]+[(0,1500)]*n
    c=np.zeros(loss+1+n);c[loss+1:]=1
    r=milp(c,integrality=1,bounds=Bounds(*zip(*bds)),constraints=LinearConstraint(A,-np.inf,np.array(rhs)*scale),options={'time_limit':50})
    print('NumPy',np.__version__,'SciPy',scipy.__version__,'blocks',len(gs),'positional',len(rows),
       'distinct bills',len(costs),'limit 50 s')
    print(r.message,'objective',r.fun,'bound',getattr(r,'mip_dual_bound',None),
       'elapsed',round(time.monotonic()-start,3),'maxrss KiB',resource.getrusage(0).ru_maxrss)
    if r.x is not None:
        w=r.x.round().astype(np.int64);assert max(A@w-np.array(rhs)*scale)<=0
        print(w[h:loss+1],flush=True)
        for i,k in enumerate(keys):
            if w[2*n+i]!=w[i]:print(i,k,w[2*n+i]-w[i])
        saved=json.loads(Path(__file__).with_name('rates.json').read_text())
        print('Exact integer checks passed. Identical certificate',saved==w[:loss+1].tolist())
        if '--dump' in sys.argv:
            print(json.dumps(w[:loss+1].tolist()))
if __name__=='__main__':
    go()
