"""Sensitivity of the conditional five-group calculation in the review.
No claim here that partitions or improved global bounds hold at 77.
"""
import argparse
import ast
from functools import lru_cache
from pathlib import Path
from itertools import product
from g78 import orbit, ordered, enumerate_sides, cost

I = range(5)
LEDGER=Path(__file__).resolve().parents[2]/'results/disjoint-five77.csv'


@lru_cache(None)
def peeled(p,b,l,h,reverse=False):
    # If i exceeds the upper bound for the number of B rows costing at
    # most k, the ith sorted cost must be at least k+1.
    def cap(k):
        if 11+3*k<=p:
            return 10
        if 11+2*k<=p and 4*k<p:
            return max(10,3*l)
        if reverse and 11+k<=p and 3*k<p:
            return max(10,10+2*l,4*l)
        return b
    if cap(h)<b:
        return 999
    lower=[max((k+1 for k in range(h) if cap(k)<i),default=0) for i in range(1,b+1)]
    value=max(p-10,sum(lower[:11]))+sum(lower[11:])
    # Sum over thresholds instead of order statistics, as in Reverse77.v.
    assert value==p-10+sum(max(0,b-max(11,cap(k))) for k in range(h))
    return value


def both(p,b,l,h):
    return peeled(p,b,l,h,True)


def standard(p,b,l,h):
    return cost(p,b,l,h,True)


def possible(v,delta,mean,price):
    d=[v[i-2]+v[(i+2)%5] for i in I]
    spare=[x-delta for x in d]
    budget=sum(x*y for x,y in zip(v,d))-77*(77-mean)
    def side(i,j):
        return price(v[i],v[j],spare[i],spare[j])
    choices=[]
    for i in I:
        a,b,c,q=((i+j)%5 for j in range(4))
        if min(v[a],v[b],v[c],v[q])<11:
            choices.append([(0,0)])
        else:
            choices.append([(0,side(q,b)),(side(a,c),0)])
    for selected in product(*choices):
        m=[max(selected[i][0],selected[i-1][1]) for i in I]
        if 2*sum(m)<=budget and all(m[i]+m[i-2]<=v[i]*spare[i] for i in I):
            return True
    return False


def code(v):
    return sum(x*35**i for i,x in enumerate(reversed(min(orbit(v)))))


def check_coq(file,final):
    a,b=file.read_text().split(': list (list Z)')
    data=ast.literal_eval(a.split('=')[1].strip().replace(';',','))
    keys=ast.literal_eval(b.split('=')[1].split(':')[0].strip().replace(';',','))
    assert len(data)==len(final) and set(map(tuple,data))==final
    assert len(keys)==len(set(keys)) and set(keys)==set(map(code,final))
    print('Exact match with Coq for',len(data),'profiles and',len(keys),'codes')


def run(coq):
    all_sizes=ordered(77)
    rows=['sizes,orbit,standard,peel,reverse,code']
    for delta,mean,alpha,counts in [
            (27,48,34,(252,157,150,133)),(27,47,34,(252,25,25,25)),
            (27,48,33,(109,85,84,79)),(28,48,34,(154,5,4,2)),(28,47,34,(154,0,0,0))]:
        sizes={v for v in all_sizes if all(delta<=v[i]+v[i-1]<=alpha for i in I)}
        stages=[sizes]+[{v for v in sizes if possible(v,delta,mean,price)}
                        for price in (standard,peeled,both)]
        _,before,after,final=stages
        assert final<=after<=before
        classes=[{min(orbit(v)) for v in s} for s in stages]
        for s,c,t in zip(stages,classes,counts):
            assert set().union(*(orbit(v) for v in c))==s and len(c)==t
            assert len({code(v) for v in s})==len(c)
        if (delta,mean,alpha)==(27,48,34):
            assert before=={v for v in sizes if any(enumerate_sides(v))}
            assert list(map(len,stages))==[2380,1480,1415,1250]
            if coq:
                check_coq(coq,final)
            for v in sorted(classes[0]):
                rows.append(','.join([' '.join(map(str,v)),str(len(orbit(v))),
                                      *(str(int(v in s)) for s in stages[1:]),str(code(v))]))
        print('delta,mean,alpha',delta,mean,alpha,'profiles',*map(len,stages),
              'classes',*map(len,classes))
        if len(classes[-1])<=5:
            print('  remaining',sorted(classes[-1]))
    return '\n'.join(rows)+'\n'


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',action='store_true')
    parser.add_argument('--coq',type=Path,help='Output from Eval vm_compute in profiles77 and codes77')
    flags=parser.parse_args()
    report=run(flags.coq)
    if flags.emit:
        LEDGER.write_text(report)
    else:
        assert report==LEDGER.read_text()
