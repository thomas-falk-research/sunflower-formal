"""Literal replay of the subfamily prices, isolation and residual choices."""
from collections import Counter
from itertools import combinations, product
from tickets import candidates, catalogue

if not __debug__:raise RuntimeError("assertions required")

def price(i,j,d):
    return min([d+d*(len(p)+len(q))-x-y+(a*b if r+s==4 else 0)
                for (p,x,r,a),(q,y,s,b) in product(candidates(i),candidates(j)) if r+s>=4]
               or [999])

def run():
    tested=Counter()
    worst=Counter()
    failed=[]
    for d in range(13,17):
        for i,G in enumerate(catalogue):
            for j,H in enumerate(catalogue):
                a,b=len(G),len(H)
                if not (6<=a<=8 and (d<=8+b or a>=7 and d<=10+b)):continue
                n=price(i,j,d)
                assert n<35
                tested[d]+=1
                worst[d]=max(worst[d],n)
                if n>=32:failed.append((i,j,d,n))
    assert failed
    print('Subfamily price checks at degree, ordered tests, worst total')
    for d in sorted(tested):print(d,tested[d],worst[d])
    print('Countertest to a strict 32 for this price rule',failed[0])
    left=[]
    quiet=[]
    for i,G in enumerate(catalogue):
        if len(G) not in (7,8):continue
        X=sorted(set.union(set(),*G))
        traces=[t for size in (1,2) for p in combinations(X,size) if
                all((a&b,a&b)!=(a&set(p),b&set(p)) for a,b in combinations(G,2))
                for t in [set(p)]]
        # Every nonempty open trace contributes to the charge for all points.
        if len(G)==7 and (len(traces)>3 or
           any(len(t)<2 or not any(t<=a for a in G) for t in traces)):
            left.append(i)
        if len(G)==8:
            isolated=sum(all(not a&t for t in traces) for a in G)
            quiet.append((i,isolated))
    assert left==[59,60,65] and quiet==[(67,6),(68,8),(69,8)]
    print('Isolated triples at peak eight',quiet)
    print('Unresolved miss types at peak seven (zero based)',left)

if __name__=='__main__':run()
