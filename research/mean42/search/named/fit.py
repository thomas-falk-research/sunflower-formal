"""Optional integer search. Its result has no authority without full replay."""
from itertools import product
from pathlib import Path
import json
import resource
import time
import numpy as np
import scipy
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
from rates import prices
from colours import signature
from ledger import E, R, labels, cat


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
                # Keep two diagnostic row classes separate. Only the second
                # receives extra credit in the optimization below.
                distinguished = (m==2 and z[0] and z[1] and not z[2] and not z[3]
                                 and p[:5]==(0,3,3,3,3))
                special = (m==3 and z[0] and z[0]==z[1]==z[2] and max(counts[3])<=2
                           and sum(counts[3])>=5)
                rows.add((ids,tuple(sorted(k[m:])),bool(distinguished or special)))
    return sorted(groups), sorted(keys), sorted(rows)


def run():
    start = time.monotonic()
    groups, keys, rows = profiles()
    n = len(keys)
    ix = {k:i for i,k in enumerate(keys)}
    x, y, v, rhs = [], [], [], []
    def cut(terms, b):
        for j,a in terms:
            x.append(len(rhs))
            y.append(j)
            v.append(a)
        rhs.append(b)
    for g in groups:
        cut([(ix[k]+n*f,-1) for k,f in g],360*(7-len(g)))
    for ids,ks,flag in rows:
        cut([(ix[k]+n*f,1) for k,f in ids]+[(2*n+min(r,8)-5,-1) for r in ks]+[(2*n+4,0)],
            60 if len(ks)==1 and flag else 0)
    for i in range(n):
        cut([(n+i,1),(i,-1)],0)
    for i in range(3):
        cut([(2*n+i+1,1),(2*n+i,-1)],0)
    a = coo_matrix((v,(x,y)),shape=(len(rhs),2*n+5)).tocsr()
    c = np.array([1]*n+[-1]*n+[0]*5)
    lb,ub = map(list,zip(*([(-2160,720)]*(2*n)+[(p,p) for p in (159,117,72,60,0)])))
    print('NumPy', np.__version__, 'SciPy', scipy.__version__, 'blocks',len(groups),
          'keys',n,'rows',len(rows),'time limit 35 s')
    r = milp(c, integrality=1, bounds=Bounds(lb,ub),
             constraints=LinearConstraint(a,-np.inf,rhs),options={'time_limit':35})
    print(r.message, 'objective', r.fun, 'bound', r.mip_dual_bound,
          'elapsed',round(time.monotonic()-start,3),'maxrss KiB',resource.getrusage(0).ru_maxrss)
    if r.x is None:
        return
    w = r.x.round().astype(np.int64)
    assert max(a@w-rhs)<=0 and np.all(w>=lb) and np.all(w<=ub)
    expected = json.loads(Path(__file__).with_name('rates.json').read_text())
    print('integer constraints passed, identical to frozen rates', w.tolist()==expected)
    if w.tolist()!=expected:
        print('alternative raw candidate only',json.dumps(w.tolist()))


if __name__ == '__main__':
    run()
