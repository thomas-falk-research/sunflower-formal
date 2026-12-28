"""Numerical candidate generation. Each excluded case needs a separate proof."""
from pathlib import Path
from itertools import combinations, product, permutations
from collections import Counter,defaultdict
import re,json
from functools import cache
R=range(4)
E=list(combinations(R,2))
def cat():
    s=Path('proof/TripleCensus.v').read_text()
    return json.loads(s.split(':= [[];')[1].split('%N.')[0].replace(';',',').join(['[[],','']))
def pattern(t):
    return tuple(0 if not y else 1+t.index(y) for y in t)
def sigs():
    data=defaultdict(set)
    for n,H in enumerate(cat()):
        for S in H:
            for b in permutations([1<<i for i in range(S.bit_length()) if S>>i&1]):
                p=tuple(sum(x&S==y for x in H) for y in b)
                u=tuple(next((x^S^y for x in H if x&S==S^y),0) for y in b)
                data[p,pattern(u)].add(n)
    return data
def labels(a=()):
    if len(a)==4:yield a
    else:
        for z in range(max(a,default=0)+2):yield from labels(a+(z,))
def profiles():
    g=sigs()
    for m in range(5):
      for z in labels():
        caps=[]
        for x,y in E:
            req={z[v] for u,v in ((x,y),(y,x)) if u<m and z[v]}
            rest=[z[i]for i in R if i!=x and i!=y]
            caps.append(min([1 if len(req)>1 else 3]+[2-rest.count(v)for v in req]))
        t=sum(bool(i) for i in z)
        tst=[pattern(tuple(z[j] for j in R if j!=i)) for i in R]
        for p in product(*(range(c+1)for c in caps)):
            a=[tuple(v for e,v in zip(E,p) if i in e)for i in R]
            if any((a[i],tst[i]) not in g for i in range(m)):continue
            k=tuple(1+sum(a[i])+t-bool(z[i]) for i in R)
            ex=(m==2 and z[2]*z[3] and z[2]!=z[3] and len({z[0],z[1]}-{0})==1 and not ({z[0],z[1]}&{z[2],z[3]}) and p[:5]==(2,)*5)
            s=tuple(max(8,k[i]) if i<m else 3 if ex else 7 if k[i]<=9 else 6 for i in R)
            yield 1+sum(p)+t+sum(s),z,p,m,k,s
if __name__=='__main__':
 c=Counter();h={}
 for y,z,p,m,k,s in profiles():
    c[y,m]+=1
    h.setdefault((y,m,tuple(sorted(k[:m])),tuple(sorted(k[m:])),sum(bool(r)for r in z)),(z,p,s))
 for v in range(48,41,-1):
    print(v,[c[v,m] for m in range(5)],sum(a[0]==v for a in h))
 for a,b in sorted(h.items(),reverse=True):
    if a[0]>=47:print(a,b)
