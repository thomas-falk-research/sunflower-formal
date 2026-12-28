"""Optional integer price search. Writes only to stdout. Run at research/mean42."""
import json
from pathlib import Path
import resource
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'named'))
from fit import cat, signature, labels, E, R, product, np, scipy, milp, Bounds, LinearConstraint, coo_matrix

def profiles():
    groups, keys, rows = set(), set(), set()
    for h in cat():
        pts = sorted({1<<i for x in h for i in range(x.bit_length()) if x>>i & 1})
        for marks in product([0,1], repeat=len(pts)):
            mask = sum(x*y for x,y in zip(pts,marks))
            group = []
            for s in h:
                a = tuple(y for y in pts if s&y)
                p = tuple(sum(x&s==y for x in h) for y in a)
                u = tuple(next((x^s^y for x in h if x&s==s^y),0) for y in a)
                key = signature(p,u,tuple(bool(y&mask) for y in a))
                edges = [x&~s for x in h if (x&s).bit_count()==1 and not x&s&mask]
                ok = not edges or any(all(x&v for x in edges) for v in pts if v not in u)
                keys.add(key)
                group.append((key,ok))
            groups.add(tuple(sorted(group)))
    for z in labels():
        t = sum(map(bool,z))
        for m in range(1,5):
            caps = [1 if b<m and z[a] and z[b] and z[a]!=z[b] else 3 for a,b in E]
            for p in product(*(range(v+1) for v in caps)):
                counts = [tuple(v for e,v in zip(E,p) if i in e) for i in R]
                k = tuple(1+sum(counts[i])+t-bool(z[i]) for i in R)
                if min(k)<3 or min(k[m:],default=5)<5:
                    continue
                ids = tuple(sorted((signature(counts[i],z[:i]+z[i+1:],tuple(j>=m for j in R if j!=i)),
                                    bool(z[i]) and z.count(z[i])==1) for i in range(m)))
                if any(g not in keys for g,b in ids):
                    continue
                if m==3 and z[3] and sum(counts[3])>4:
                    continue
                rows.add((ids,tuple(sorted(k[m:]))))
    return sorted(groups),sorted(keys),sorted(rows)


def search(scale):
    start = time.monotonic()
    groups, keys, rows = profiles()
    n = len(keys)
    ix = {k:i for i,k in enumerate(keys)}
    x,y,v,rhs = [],[],[],[]
    def cut(terms, upper):
        for j,a in terms:
            x.append(len(rhs))
            y.append(j)
            v.append(a)
        rhs.append(upper)
    for g in groups:
        cut([(ix[k]+n*f,-1) for k,f in g],60*scale*(7-len(g)))
    for ids,ks in rows:
        cost = sum(14 if k==5 else 9 for k in ks)
        cut([(ix[k]+n*f,1) for k,f in ids],scale*cost)
    for i in range(n):
        cut([(n+i,1),(i,-1)],0)
    a = coo_matrix((v,(x,y)),shape=(len(rhs),2*n)).tocsr()
    c = np.array([1]*n+[-1]*n)
    print('NumPy',np.__version__,'SciPy',scipy.__version__,'blocks',len(groups),
          'keys',n,'rows',len(rows),'scale',scale,'time limit 60 s',flush=True)
    r = milp(c,integrality=1,bounds=Bounds(-160*scale,120*scale),
             constraints=LinearConstraint(a,-np.inf,rhs),options={'time_limit':60})
    print(r.message,'objective',r.fun,'bound',getattr(r,'mip_dual_bound',None),
          'elapsed',round(time.monotonic()-start,3),'maxrss KiB',resource.getrusage(0).ru_maxrss)
    if r.x is not None:
        w = r.x.round().astype(np.int64)
        assert max(a@w-rhs)<=0 and min(w)>=-160*scale and max(w)<=120*scale
        print(json.dumps(w.tolist()))

if __name__ == '__main__':
    search(int(sys.argv[1]) if len(sys.argv)>1 else 4)
