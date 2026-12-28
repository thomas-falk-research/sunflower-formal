"""Search over all colours at once. Only the rounded, checked rates matter.

Signed sparse columns below use j for +x[j] and -(1+j) for -x[j].
The last six variables are four penalties (k=5,6,7,>=8), the largest
exceptional loss above the reference d-14, and an offset per split block.
"""
from itertools import product
import json

from scipy.sparse import coo_matrix
from scipy.optimize import linprog
import numpy as np

from colours import blocks, signature
from ledger import E, R, labels


def row_cuts(idx):
    n = len(idx)
    for z in labels():
        outside = [z[:i]+z[i+1:] for i in R]
        for p in product(range(4),repeat=6):
            ps = [tuple(v for e,v in zip(E,p) if i in e) for i in R]
            k = [1+sum(q)+sum(map(bool,u)) for q,u in zip(ps,outside)]
            if min(k)<3:
                continue
            for m in (4,3,2,1):
                if any(z[a] and z[b] and z[a]!=z[b] and v>1
                       for (a,b),v in zip(E,p) if b<m):
                    continue
                if any(y<5 for y in k[m:]):
                    continue
                ids = sorted(signature(ps[i],outside[i],tuple(j>=m for j in R if j!=i))
                             for i in range(m))
                if any(g not in idx for g in ids):
                    continue
                # Unlisted entries fall back to -6000. Other entries are <=2000.
                penalty = sorted(-1-n-(min(8,v)-5) for v in k[m:])
                yield tuple(idx[g] for g in ids)+tuple(penalty)


def main():
    data = list(blocks())
    keys = sorted(set(k for _,q in data for k in q))
    idx = {g:i for i,g in enumerate(keys)}
    n = len(idx)
    rows = sorted(set(row_cuts(idx)))
    print('signatures',n,'block constraints',len(data),'row constraints',len(rows))

    cuts = [(tuple(-1-idx[k] for k in q),7-len(q)) for _,q in data]
    cuts += [(q,0) for q in rows]
    # Penalties cannot increase when k increases.
    cuts += [([n+j,-n-j],0) for j in range(1,4)]
    x,y,v = [],[],[]
    for i,(row,_) in enumerate(cuts):
        for j in row:
            x.append(i)
            y.append(j if j>=0 else -1-j)
            v.append(1 if j>=0 else -1)
        if i<len(data):
            x.append(i)
            y.append(n+5)
            v.append(-1)
    # d * penalty + d - 14 <= worst_loss for each d.
    for j in range(4):
        x.extend([len(cuts)+j]*2)
        y.extend([n+j,n+4])
        v.extend([13+j,-1])
    a = coo_matrix((v,(x,y)),shape=(len(cuts)+4,n+6)).tocsr()
    b = np.array([rhs for _,rhs in cuts]+[1,0,-1,-2])
    # At three exceptions, 15 split stars pay 30 block offsets.
    result = linprog([0]*(n+4)+[1,10],A_ub=a,b_ub=b,
                     bounds=[(-3,2)]*n+[(0,None)]*6,method='highs')
    assert result.success, result.message
    print('floating search objective',result.fun,'last variables',result.x[-6:])
    w = np.floor(1000*result.x[:n]+1e-7).astype(int)
    proposal = np.array(list(w)+[540,430,333,250,6020,141])
    assert max(w)<=2000 and (a@proposal<=1000*b).all()
    print('PASS integer replay at scale 1000. Candidate follows.')
    print(json.dumps(w.tolist()))


if __name__=='__main__':
    main()
