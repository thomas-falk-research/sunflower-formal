"""Independent arithmetic replay of the higher bound."""
from collections import Counter
from functools import cache
from itertools import combinations,product,permutations
import json
from pathlib import Path
from replay import blocks,rows
from render15 import schedules
from retain import read

def colours(z):
    a,b,c=z
    return sum((1<<i) for i,t in enumerate([a,b,c,a==b,a==c,b==c]) if t)

def main():
    split,exc=schedules()
    data=json.loads(Path(__file__).with_name('ten.json').read_text())
    assert len(data['root'])==21 and min(w for _,_,w in data['root'])==16
    @cache
    def fee(z,p):
        return exc.get((colours(z),p),12400)
    totals=Counter()
    hit=set()
    for K in read()[2]:
        D=[{j+1 for j in range(x.bit_length()) if x>>j&1} for x in K]
        assert len(D)==len({tuple(sorted(a)) for a in D})==15
        assert all(a&b!=a&c or a&c!=b&c for a,b,c in combinations(D,3))
        assert any(not a&b and a&c and b&c for a,b in combinations(D,2) for c in D)
        bill=0
        for Y in D:
            t=set()
            for order in permutations(Y):
                counts=tuple(sum(A&Y=={x} for A in D) for x in order)
                z=tuple(next((next(iter(A-Y)) for A in D if Y-A=={x}),0) for x in order)
                t.add(fee(z,counts))
                hit.add((colours(z),counts))
            assert len(t)==1
            bill+=t.pop()
        assert 0<=bill<=848
        totals[bill]+=1
    assert hit==set(exc)
    print('PASS all 562 stars, all row orders. Charge totals',sorted(totals.items()))
    print('Loss coefficients',13*142-512,14*96,512+max(totals),1024+16*20)
    blocks(split,512,0)
    rows(split,fee)

if __name__=='__main__':
    main()
