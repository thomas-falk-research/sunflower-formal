"""Optional candidate generation. Never overwrite the audited rates or Coq source."""
from fractions import Fraction
import json
import numpy as np
import scipy
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
from model import constraints, keys

def main():
    print('NumPy',np.__version__,'SciPy',scipy.__version__)
    cuts = list(constraints())
    n = len(keys)
    a = np.zeros((len(cuts),n+1),dtype=int)
    for i,(v,_) in enumerate(cuts):
        for j,m in v.items():
            a[i,j] = m
    b = np.array([y for _,y in cuts])
    c = np.array([0]*n+[1])
    print('variables',len(c),'inequalities',len(b))
    r = linprog(c,A_ub=csr_matrix(a),b_ub=b,bounds=(None,None),method='highs')
    assert r.success, r.message
    multipliers = [Fraction(float(-t)).limit_denominator(100000) for t in r.ineqlin.marginals]
    assert min(multipliers)>=0
    active = [(i,t) for i,t in enumerate(multipliers) if t]
    assert all(sum(t*int(a[i,j]) for i,t in active)==-int(c[j]) for j in range(n+1))
    lower = -sum(t*int(b[i]) for i,t in active)
    print('exact lower bound on penalty per unit', lower)
    print('dual',json.dumps({str(i):str(t) for i,t in active}))
    scale = 240
    rhs = b*scale
    sol = milp(c,integrality=1,bounds=Bounds(-720,720),
               constraints=LinearConstraint(csr_matrix(a),ub=rhs))
    assert sol.success,sol.message
    w = np.rint(sol.x).astype(int)
    assert (a@w<=rhs).all() and w[-1]==scale*lower
    print('integer optimum',int(w[-1]),'at scale',scale)
    print('candidate',json.dumps(w[:-1].tolist()))
    print('The checked-in rates can differ. Only the minimum penalty is optimized.')
if __name__=='__main__':
    main()
