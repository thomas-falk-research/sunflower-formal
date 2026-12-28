"""Exact integer maximization of a necessary-condition relaxation.
Run from research/mean42. A histogram is never a claim of realizability.
"""
from functools import cache
from collections import Counter
from profiles import cat

N = 69
INC = 4*N

def tokens(H):
    return sum((18,9,6,5)[(a & b).bit_count()] for a in H for b in H)

def charge(c):
    return 3*c*(3-c)

def catalogue_maxima():
    plain=[0]*11
    paid=[0]*11
    attained=[]
    for i,H in enumerate(cat()):
        n=len(H)
        if not H: continue
        deg=[sum(a>>x&1 for a in H) for x in range(max(H).bit_length()+1)]
        p=tokens(H)
        plain[n]=max(plain[n],p)
        paid[n]=max(paid[n],p+max(map(charge,deg)))
        attained.extend((p,c,n,i) for c in set(deg) if c in (1,2))
    return plain,paid,attained

PLAIN,PAID,OBS=catalogue_maxima()

def valuation(d,level):
    if level>=2 and d==1:
        return 5
    if level>=2 and d>=15:
        # Nonsplit m<=7 or two intersecting parts of sizes m and d-m.
        choices=[8*d*d+10*d*7+6]
        choices.extend(PAID[m]+PAID[d-m]+36*m*(d-m) for m in [8,9,10] if d-m<=10)
        return max(choices)
    if level:
        return max(8*d*d+10*min(2*(d*m//2),2*m*(d-m)) for m in range(min(d,10)+1))
    return 13*d*d

def odd_bound(score):
    a=(score-2*N)//18
    return min(48*N-1,a-(1-a%2))

@cache
def best(total,limit,stage,has6):
    # Exact maximum by unbounded knapsack, state records presence of degree six.
    if total==0:
        return None if has6 else (0,())
    options=[]
    for d in range(1,min(total,limit)+1):
        for flag in (False,True):
            if (flag or d==6)!=has6: continue
            b=best(total-d,limit,stage,flag)
            if b is not None:
                options.append((b[0]+valuation(d,stage),b[1]+(d,)))
    return max(options,default=None)

def anchor(d):
    # For Delta <=15 with a degree-six pivot use the Coq affine majorant.
    return 15*d*d-25*d

def solve(limit,stage):
    opts=[]
    for flag in (False,True):
        res=best(INC,limit,min(stage,2),flag)
        if res is None: continue
        val,hist=res
        if stage==3 and flag and limit<=15:
            val=min(val,2883*(INC-6)//15+anchor(6))
        opts.append((val,hist))
    return max(opts)

def by_support(limit):
    # Independent second optimizer with an explicit number of points.
    # Equality at a row of this table is only equality of the relaxation.
    dp=[[-1]*(INC+1) for _ in range(INC+1)]
    dp[0][0]=0
    costs=[valuation(d,2) for d in range(1,limit+1)]
    for size in range(1,INC+1):
        for n in range(size,min(INC,size*limit)+1):
            dp[size][n]=max(dp[size-1][n-d]+v for d,v in enumerate(costs,1)
                            if n>=d and dp[size-1][n-d]>=0)
    return [row[INC] for row in dp]

def main():
    print("Catalogue sizes and maxima, ordinary and after one charge")
    for n in range(5,11):
        print(n, PLAIN[n], PAID[n])
    print("Coefficient search using the concrete 7- and 8-blocks")
    for a in range(1,6):
        violations=[(i,c) for p,c,n,i in OBS if n in (7,8) and p+a*c*(3-c)>PLAIN[n]]
        print("coefficient",a,"distinct violating blocks",sorted(set(violations)))
    for i,name in enumerate(["quadratic","even disjoint counts","block cuts","pivot cut"]):
        score,hist=solve(15,i)
        print(name,score,odd_bound(score),dict(sorted(Counter(hist).items())))
    print("Limit, largest token total, M ceiling (incl. 48n and parity), maximizing degrees,")
    print("largest support still allowing M >= 2899 before the pivot cut")
    for limit in range(14,21):
        score,hist=solve(limit,2)
        row=by_support(limit)
        assert max(row)==score and row[len(hist)]==score
        assert sum(hist)==INC and sum(valuation(d,2) for d in hist)==score
        print(limit,score,odd_bound(score),dict(sorted(Counter(hist).items())),
              max((s for s,v in enumerate(row) if v>=18*2899+2*N),default=None))

if __name__=='__main__':
    main()
