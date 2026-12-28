"""Second MILP. Fix the original rates, then minimize the L1 cost of
corrections with a 149-unit target on three-active rows when k_d >= 7.
Also retain the exploratory cap 186 on the other three-active rows.
Only the 149-unit cut is needed by the second Coq proof.
"""
from collections import defaultdict
from itertools import product
import json
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix, eye, hstack, vstack
from ledger import load, key, cat, labels, E, R
from adjust import flagged

def same_neighbour():
    for block in cat():
        hits = defaultdict(list)
        for s in block:
            bits = [1<<i for i in range(s.bit_length()) if s>>i&1]
            p = tuple(sum(x&s==y for x in block) for y in bits)
            u = tuple(next((x^s^y for x in block if x&s==s^y),0) for y in bits)
            for t,y in enumerate(bits):
                hits[y].append(flagged(p,u,t))
        yield from hits.values()

def row_cuts(book):
    cuts = set()
    for z in labels():
        u = [tuple(y for j,y in enumerate(z) if j!=i) for i in R]
        caps = [1 if z[a] and z[b] and z[a]!=z[b] and b<3 else 3 for a,b in E]
        for a,b,c,d,e,f in product(*(range(1+t) for t in caps)):
            ps = ((a,b,c),(a,d,e),(b,d,f),(c,e,f))
            k = [1+sum(p)+sum(map(bool,h)) for p,h in zip(ps,u)]
            if min(k)<3:
                continue
            q = sum(book.get(key(ps[i],u[i]),-720) for i in range(3))
            cap = 149 if k[3]>=7 else 186
            if q+3*14<=cap:
                continue
            row = tuple(sorted(flagged(ps[i],u[i],2) for i in range(3)))
            cuts.add((row,cap-q))
    return sorted(cuts)

def main():
    blocks = list(same_neighbour())
    keys = sorted(set(sum(blocks,[])))
    ids = {v:i for i,v in enumerate(keys)}
    cuts = row_cuts(load())
    x,y,t = [],[],[]
    for j,row in enumerate(blocks+[s for s,_ in cuts]):
        for v in row:
            x.append(j)
            y.append(ids[v])
            t.append(-1 if j<len(blocks) else 1)
    n = len(keys)
    rhs = [0]*len(blocks)+[v for _,v in cuts]
    a = coo_matrix((t,(x,y)),shape=(len(rhs),n)).tocsr()
    matrix = vstack([hstack([a,0*a]),hstack([eye(n),-eye(n)]),hstack([-eye(n),-eye(n)])])
    r = milp([0]*n+[1]*n,integrality=1,bounds=Bounds([-14]*n+[0]*n,14),
             constraints=LinearConstraint(matrix,ub=rhs+[0]*(2*n)))
    assert r.success, r.message
    w = np.rint(r.x[:n]).astype(int)
    assert (a@w<=rhs).all() and max(abs(w))<=14
    print('marked keys',n,'point constraints',len(blocks),'nontrivial row cuts',len(cuts))
    print('candidate L1 cost',sum(map(abs,map(int,w))))
    print('nonzero changes',json.dumps([(v,int(i)) for v,i in zip(keys,w) if i]))
    print('There may be ties. The checker verifies the stored solution independently.')
if __name__=='__main__':
    main()
