"""Integer counterexample search for the signature relaxation.

Four exceptional stars are fixed at degree 16. We only search rows having
at least one split position. Failure in this restricted search proves no
exclusion. Returned counts are not labelled four-sets.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
import json
from colours import blocks, profile
from ledger import E, R, labels


def pair_counts(z,p,m):
    """Codegree in each exceptional pair slot. Count every unordered pair once."""
    return tuple(sorted(1+v+sum(bool(z[i]) for i in R if i not in (a,b))
                        for (a,b),v in zip(E,p) if a>=m))


def limits(z,m):
    # Also impose the existing replacement caps (Caps.v) when sampling.
    for a,b in E:
        need={z[y] for x,y in ((a,b),(b,a)) if x<m and z[y]}
        rest=[z[j] for j in R if j not in (a,b)]
        yield min([1 if len(need)>1 else 3]+[2-rest.count(v) for v in need])


def descriptions(keys,d,integral):
    seen=set()
    for m in (4,3,2,1):
        for z in labels():
            for p in product(*(range(v+1) for v in limits(z,m))):
                item=profile(z,p,m,d)
                if not item or any(x not in keys for x in item[0]):
                    continue
                pairs=pair_counts(z,p,m) if integral else ()
                if (item,pairs) in seen:
                    continue
                seen.add((item,pairs))
                yield (z,p,m),item,pairs


def solve(integral):
    from scipy.sparse import coo_matrix
    from scipy.optimize import milp,Bounds,LinearConstraint
    import numpy as np
    d=16
    data=[]
    def add(tag,values,**kw):
        data.append((tag,Counter(values),kw))
    shapes=set()
    keys=set()
    for (j,marked),ids in blocks():
        if len(ids)<3 or len(marked)>4:
            continue
        shape=len(ids),len(marked)
        shapes.add(shape)
        keys.update(ids)
        col=Counter(ids)
        col[shape]=-1
        add(('block',j,marked),col)
    for a,b in combinations_with_replacement(sorted(shapes),2):
        if 13<=a[0]+b[0]<=16 and a[1]+b[1]<=4:
            add(('pair',a,b),Counter([a,b]),stars=1,meet=2*a[0]*b[0])
    for desc,(ids,score),pairs in descriptions(keys,d,integral):
        col={j:-n for j,n in Counter(ids).items()}
        col.update(Counter(pairs))
        add(('row',)+desc,col,rows=1,bad=4-len(ids),meet=score)
    add(('excess',),{},meet=-2)
    target={'stars':14,'rows':69,'bad':4*d,'meet':2899}
    if integral:
        target['pairs']=6
        for q in range(7):
            # Includes pairs of codegree zero.
            add(('multiplicity',q),{q:-q},pairs=1)
    indexes=sorted(keys)+sorted(shapes)+list(target)
    if integral:
        indexes+=list(range(7))
    ix={v:i for i,v in enumerate(indexes)}
    dest=[target.get(i,0) for i in indexes]
    x,y,z=[],[],[]
    for j,(_,col,kw) in enumerate(data):
        for k,v in {**col,**kw}.items():
            x.append(ix[k])
            y.append(j)
            z.append(v)
    a=coo_matrix((z,(x,y)),shape=(len(indexes),len(data))).tocsr()
    print('degree',d,'pair integrality',integral,'shape',a.shape,flush=True)
    r=milp(np.zeros(len(data)),integrality=1,bounds=Bounds(0,np.inf),
           constraints=LinearConstraint(a,dest,dest),options={'time_limit':45})
    print(r.message,flush=True)
    if r.x is not None:
        w=np.rint(r.x).astype(int)
        assert (w>=0).all() and (a@w==dest).all()
        return {'degree':d,'records':[[int(t),entry[0]] for t,entry in zip(w,data) if t]}


if __name__=='__main__':
    for integral in [False,True]:
        ans=solve(integral)
        if ans:
            print(json.dumps(ans),flush=True)
