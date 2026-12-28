"""Three exact targets. Optional discovery with HiGHS, independently replayed."""
from fit_faces import *
from functools import cache

# Block scale, compensation between blocks, debits indexed by k corrected for failed edges.
modes = {'low':(240,(360,150,150,78)),
         'middle':(240,(600,300,96,78)),
         'top':(294,(600,360,300,76))}


@cache
def corrected():
    groups,keys,_ = profiles()
    ix = {k:i for i,k in enumerate(keys)}
    rows = set()
    for z in labels():
        t = sum(map(bool,z))
        for m in range(1,5):
            caps = [1 if b<m and z[a] and z[b] and z[a]!=z[b] else 3 for a,b in E]
            codes = [{q:ix.get(signature(q,z[:i]+z[i+1:],tuple(j>=m for j in R if j!=i)))
                      for q in product(range(4),repeat=3)} for i in range(m)]
            for p in product(*(range(v+1) for v in caps)):
                a,b,c,d,e,f = p
                counts = ((a,b,c),(a,d,e),(b,d,f),(c,e,f))
                ids = tuple(codes[i][counts[i]] for i in range(m))
                if None in ids:
                    continue
                k = tuple(1+sum(counts[i])+t-bool(z[i]) for i in R)
                if min(k)<3 or min(k[m:],default=5)<5:
                    continue
                if m==3 and z[3] and sum(counts[3])>4:
                    continue
                ids = tuple(sorted(i+len(ix)*(int(bool(z[j])) and z.count(z[j])==1)
                                   for j,i in enumerate(ids)))
                failed = [any(z[i] and z[j] and z[i]!=z[j] and counts[j][i]>1
                              for i in range(m)) for j in range(m,4)]
                levels = tuple(sorted(min(3,max(0,v-5-w)) for v,w in zip(k[m:],failed)))
                rows.add((ids,levels))
    return groups,keys,sorted(rows)


def fit(mode):
    start = time.monotonic()
    groups,keys,rows = corrected()
    h,debits = modes[mode]
    n = len(keys)
    ix = {k:i for i,k in enumerate(keys)}
    x,y,v,rhs = [],[],[],[]
    def cut(terms,upper):
        for j,a in terms:
            x.append(len(rhs))
            y.append(j)
            v.append(a)
        rhs.append(upper)
    for g in groups:
        b = len(g)
        cut([(ix[k]+n*f,-1) for k,f in g],600*(7-b)-h*((b<=6)-(b>=10)))
    for ids,levels in rows:
        cut([(i,1) for i in ids],sum(debits[k] for k in levels))
    for i in range(n):
        cut([(n+i,1),(i,-1)],0)
    A = coo_matrix((v,(x,y)),shape=(len(rhs),2*n)).tocsr()
    print(mode,np.__version__,scipy.__version__,len(groups),n,len(rows),'limit 60 s',flush=True)
    result = milp(np.array([1]*n+[-1]*n),integrality=1,bounds=Bounds(-2000,1200),
                  constraints=LinearConstraint(A,-np.inf,rhs),options={'time_limit':60})
    print(result.message,'objective',result.fun,'bound',getattr(result,'mip_dual_bound',None),
          'elapsed',round(time.monotonic()-start,3),'maxrss KiB',resource.getrusage(0).ru_maxrss,flush=True)
    if result.x is not None:
        w = result.x.round().astype(np.int64)
        assert max(A@w-rhs)<=0 and min(w)>=-2000 and max(w)<=1200
        print(json.dumps(w.tolist()),flush=True)


if __name__=='__main__':
    for name in sys.argv[1:] or modes:
        fit(name)
