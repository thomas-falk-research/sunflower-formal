"""Exact arithmetic and small-instance falsification tests for Tensor.md.
These checks do not construct or verify a spectral point.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from collections import defaultdict

def sizes(b):
    n=1+isqrt((b-1)//65536)
    d=48+n
    h=9+2*n
    assert 65536*(n-1)**2 < b <= 65536*n**2
    extra=0
    for i in (1,2):
        W=b+i*(2*d+h)
        m=(W+d-1)//d
        assert (m-1)*d<W<=m*d
        assert m<=2048*n*n<=2**h
        assert m<=F(b,d)+2*i+i*F(h,d)+1
        extra+=W+2*m-b
    assert extra<=F(4*b,d)+343+12*n
    assert extra<=F(4*b,49)+358+F(b,4096)
    assert extra-F(83*b,1000)<=358-F(b,1000)

def arithmetic():
    assert (4+22*F(83,1000))**2<34
    assert 3**6<2**11
    assert F(65536,49)+9<2048
    assert F(4,49)+F(1,4096)+F(1,1000)<F(83,1000)
    assert 6*48+3*9+28==343
    # (u/64 - 3/2)^2 >= 0 absorbs the square-root term.
    assert F(12,256)==F(3,64) and 343+12+F(9,4)<358
    assert 1+2000*2**359<2**370
    assert 11*(1+2*370)+2==8153
    for b in range(1,20001):sizes(b)
    for n in (*range(1,64),100,1000,10000):
        for delta in (-1,0,1):sizes(65536*n*n+delta)
    print('PASS arithmetic and 20198 parameter tests including ceiling boundaries')

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def shell(a):
    c=5-a
    box=list(product(range(3),repeat=3))
    H=[v for v in box if dot(v,v)==1]
    count=solutions=0
    for u in H:
        buckets=defaultdict(list)
        for v in box:buckets[dot(u,v),dot(v,v) if a==3 else None].append(v)
        for V in buckets.values():
            assert len(V)>0
            for t in product(H,repeat=c):
                for v in product(V,repeat=a):
                    D=[sum(g[j] for g in t)-c*u[j]-sum(w[j] for w in v[1:])+(a-1)*v[0][j] for j in range(3)]
                    assert max(map(abs,D))<9
                    eq=all(r%9==0 for r in D)
                    assert eq==(all(g==u for g in t) and len(set(v))==1)
                    count+=1
                    solutions+=int(eq)
    assert solutions==len(H)*len(box)
    print('Broadcast',a,'sources',count,'assignments',solutions,'accepted')
def verify():
    arithmetic()
    shell(2);shell(3)
    u=(1,0)
    v,w,t=(0,1),(0,0),(0,2)
    assert dot(u,v)==dot(u,w)==dot(u,t) and dot(v,v)!=dot(t,t)
    assert all(2*a==b+c for a,b,c in zip(v,w,t)) and v!=w
    print('REJECT removing equal norms at three sources, explicit false return')
    for b in range(1,7):
        N=2**b
        for x,y in product(range(N),repeat=2):
            good=[p for p in range(1,N) if min(x,x^p)==min(y,y^p)]
            assert good==(list(range(1,N)) if x==y else [x^y])
    print('PASS matching correction through 6 bits')
if __name__=='__main__':verify()
