"""Replay all three sets of integer charges on marked blocks and literal links."""
from collections import Counter
from itertools import permutations
from functools import cache
from instantiate import read, NAMES
from replay import blocks,rows
from check15 import colours
from retain import read as recorded

def review(name):
    data,split,exc=read(name)
    print('Schedule',name,data['fees'],data['limit'],flush=True)
    @cache
    def fee(z,p):
        return exc.get((colours(z),p),12400)
    fees=data['fees']
    assert min(fees)>=0 and fees[1]<=fees[0]
    totals=Counter()
    for K in recorded()[2]:
        H=[{i+1 for i in range(v.bit_length()) if (v>>i)&1} for v in K]
        total=0
        for Y in H:
            bills=set()
            for order in permutations(Y):
                counts=tuple(sum(A&Y=={i} for A in H) for i in order)
                replacements=tuple(next((next(iter(A-Y)) for A in H if Y-A=={i}),0) for i in order)
                bills.add(fee(replacements,counts))
            assert len(bills)==1
            total+=bills.pop()
        totals[total]+=1
    assert sum(totals.values())==562 and max(totals)<=data['limit']-data['unit']
    print('PASS whole-link totals',sorted(totals.items()),flush=True)
    blocks(split,data['unit'],data['shift'],data['offset'])
    rows(split,fee,fees=fees,minimum=0)

if __name__=='__main__':
    for name in NAMES:review(name)
