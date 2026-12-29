"""Optional LP reconstruction and integer replay. Run from research/mean42.
The certificates select one of many feasible tables. Their Coq verification
does not depend on floating point values, optimality or the LP generator.
"""
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import hashlib, resource, sys, time
import numpy as np
import scipy
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from stamps import read, HERE
sys.path.insert(0,str(HERE.parent/'small'))
from pair_roles import families, decode, cat
from replay import five

def price_map(doc):
    return {(m,tuple(map(tuple,k)),f):a for m,k,f,a in doc['prices']}

@cache
def corner(m,p,z,t,w,f):
    def entry(s):
        return tuple((p[i],t[i],0 if not z[i] else 1+next(j for j,k in enumerate(s) if z[k]==z[i]),w[i])
                     for i in s)
    return (m,min(map(entry,permutations(range(3)))),f if m=='split' else False)

def blocks(index):
    reps=families()
    reps['split']=[decode(K)[0] for K in cat()]
    for m,stars in reps.items():
        seen=set()
        for G in stars:
            A=list(map(set,G))
            V=sorted(set().union(*A))
            assert V==list(range(len(V)))
            slots=[]
            dom=range(3 if m=='split' else 2)
            for T in A:
                a=sorted(T)
                p=tuple(sum(Y&T=={i} for Y in A) for i in a)
                z=tuple(next((next(iter(Y-T))+1 for Y in A if T-Y=={i}),0) for i in a)
                D={}
                for marks in product(dom,repeat=3):
                    cells=[Y-T for Y in A if len(Y&T)==1 and marks[a.index(next(iter(Y&T)))]==0]
                    ok=not cells or bool(set.intersection(*cells)-{i-1 for i in z})
                    for w in product(*[range(2) if i else [0] for i in z]):
                        D[marks,w]=index.get(corner(m,p,z,marks,w,ok))
                slots.append((a,z,D))
            for c in product(dom,repeat=len(V)):
                terms=[]
                for a,z,D in slots:
                    w=tuple(int(i!=0 and (c[i-1]==0 if m=='split' else c[i-1]==1)) for i in z)
                    j=D[tuple(c[i] for i in a),w]
                    assert j is not None
                    terms.append(j)
                seen.add(tuple(sorted(terms)))
        print('distinct constraints',m,len(seen),flush=True)
        for terms in sorted(seen):
            yield m,terms

def row_terms(index):
    R=range(4)
    E=list(combinations(R,2))
    out=set()
    for z in product(range(5),repeat=4):
        if any(a>1+max(z[:i],default=0) for i,a in enumerate(z)):
            continue
        other=[z[:i]+z[i+1:] for i in R]
        status=[tuple(c[i] for i in z) for c in [(0,)+b for b in product(range(2),repeat=max(z))]]
        @cache
        def price(i,p,m,n):
            y=other[i]
            if i<m:
                tags=(0,)*m+(1,)*(n-m)+(2,)*(4-n)
                t=tags[:i]+tags[i+1:]
                mode='split'
                fresh=bool(z[i]) and z[i] not in y
                options=()
            else:
                t=(1,)*m+(0,)*(3-m)
                conflict=any(z[j] and z[i] and z[j]!=z[i] and p[j]>1 for j in range(m))
                k=1+sum(p)+sum(map(bool,y))
                d=min(k-int(conflict),6 if conflict and m>=2 else 7 if conflict or not five(y,p) else 8)
                mode='16' if i<n else '15'
                fresh=False
                if mode=='16' and d<8:
                    return ()
                options=() if i<n else (index['13' if d<6 else '14',(),0],)
                if d<7:
                    return (options,)*len(status)
            result=[]
            for w in status:
                key=corner(mode,p,y,t,w[:i]+w[i+1:],fresh)
                j=index.get(key)
                if j is None and mode=='split' and not fresh:
                    j=index.get((key[0],key[1],True))
                result.append(options if j is None else options+(j,))
            return tuple(result)
        for counts in product(range(4),repeat=6):
            a,b,c,d,e,f=counts
            p=((a,b,c),(a,d,e),(b,d,f),(c,e,f))
            k=[1+sum(p[i])+sum(map(bool,other[i])) for i in R]
            if min(k)<3:
                continue
            for m in range(1,5):
                if any(j<m and z[i] and z[j] and z[i]!=z[j] and u>1 for u,(i,j) in zip(counts,E)):
                    break
                if min(k[m:],default=5)<5 or (m==3 and z[3] and sum(p[3])>4):
                    continue
                for n in range(m,5):
                    for choices in zip(*(price(i,p[i],m,n) for i in R)):
                        out.update(tuple(sorted(v)) for v in product(*choices))
        price.cache_clear()
    print('distinct row constraints',len(out),flush=True)
    return sorted(out)

def run():
    start=time.monotonic()
    print('Python',sys.version.split()[0],'NumPy',np.__version__,'SciPy',scipy.__version__)
    for path in (HERE/'stamp.json',HERE/'low.json',HERE.parent/'zero/RepData.v',Path('proof/TripleCensus.v')):
        print(hashlib.sha256(path.read_bytes()).hexdigest(),path.resolve().relative_to(HERE.parents[1]))
    docs=[read(),read(True)]
    a,b=map(price_map,docs)
    assert a.keys()==b.keys()
    keys=[('13',(),0),('14',(),0)]+sorted(a)
    index={k:i for i,k in enumerate(keys)}
    h=len(keys)
    limit=h+5
    X,Y,V,rhs=[],[],[],[]
    def add(terms,r):
        for j,v in terms:
            X.append(len(rhs))
            Y.append(j)
            V.append(v)
        rhs.append(r)
    for (m,k,f),j in index.items():
        if f and (m,k,0) in index:
            add([(j,1),(index[m,k,0],-1)],0)
    add([(0,1),(1,-1)],0)
    for d in (13,14):
        add([(d-13,-d),(h+1+d-13,-1)],14-d)
    for m,v in blocks(index):
        terms=[(j,-1) for j in v]
        if m=='split':
            add(terms+[(h,1)],7-len(v))
        else:
            add(terms+[(h+1+int(m)-13,-1)],14-int(m))
    for v in row_terms(index):
        add([(j,1) for j in v],0)
    for i in range(4):
        add([(h+1+i,1),(limit,-1)],0)
    matrix=coo_matrix((V,(X,Y)),shape=(len(rhs),limit+1),dtype=np.int64).tocsr()
    print('matrix',matrix.shape,flush=True)
    bounds=[(-3,1) if m=='split' else (-1,0) for m,_,_ in keys]+[(0,0)]+[(-3,20)]*4+[(0,20)]
    for doc,book in zip(docs,[a,b]):
        u=doc['unit']
        t=doc['offset']
        losses=[x-2*t for x in doc['weights']]
        w=np.array([-j for j in doc['constant']]+[book[k] for k in keys[2:]]+[t]+losses+[max(losses)],dtype=np.int64)
        assert all(lo*u<=x<=hi*u for (lo,hi),x in zip(bounds[:h],w))
        margin=u*np.array(rhs)-matrix@w
        assert min(margin)>=0
        print('PASS integer scale',u,'offset',t,'losses',doc['weights'],'tight',sum(margin==0),flush=True)
    if '--solve' in sys.argv:
        for uniform in (True,False):
            objective=np.zeros(limit+1)
            if uniform:
                objective[limit]=1
            else:
                objective[h+1:limit]=[3,0,3,6]
            r=linprog(objective,matrix,rhs,bounds=bounds,method='highs-ipm')
            print('continuous uniform' if uniform else 'continuous low',r.message,r.fun,flush=True)
    print('seconds',round(time.monotonic()-start,3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':run()
