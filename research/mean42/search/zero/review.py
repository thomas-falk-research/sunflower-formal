"""Check the saved prices with literal sets, independent of the Coq compression.
Every binary marking on every leaf is used, including isomorphic copies."""
from collections import Counter
from functools import cache
from itertools import permutations,product
from pathlib import Path
import json,sys
from retain16 import HERE,read16
sys.path.insert(0,str(HERE.parent/'nine'))
from retain import read
from replay import blocks,rows,key,cat

def raw(path=HERE/'prices.json'):
    data=json.loads(path.read_text())
    signatures=set()
    for H in cat():
        for m in H:
            Y=[1<<i for i in range(m.bit_length()) if m>>i&1]
            p=tuple(sum(m&n==x for n in H) for x in Y)
            z=tuple(next((n&~m for n in H if n&m==m-x),0) for x in Y)
            signatures.update(key(p,z,t) for t in product(range(3),repeat=3))
    assert len(signatures)==1780 and len(data['weights'])==3560
    tables=[dict(zip(sorted(signatures),data['weights'][i:])) for i in (0,1780)]
    book={(d,tuple(map(tuple,c))):v for d,c,v in data['slots']}
    assert len(book)==len(data['slots'])==168 and min(book.values())==0
    return tables,book

def literal(d,leaves,book,limit):
    total=tight=0
    maxima=Counter()
    spectra=Counter()
    corrupted=False
    for K in leaves:
        rows=[{i+1 for i in range(a.bit_length()) if a>>i&1} for a in K]
        pts=sorted(set().union(*rows))
        assert len(rows)==d and len(set(K))==d
        q=[sum(i in Y for Y in rows) for i in range(1,18)]
        assert sum(q)==3*d and max(q)<=6 and max(pts)<=17
        spectra[tuple(q.count(i) for i in range(7))]+=1
        terms=[]
        for Y in rows:
            prices={}
            for a in permutations(Y):
                p=tuple(sum(B&Y=={x} for B in rows) for x in a)
                z=tuple(next((next(iter(B-Y)) for B in rows if Y-B=={x}),0) for x in a)
                for t in product(range(2),repeat=3):
                    mask=sum(1<<(x-1) for x,v in zip(a,t) if v)
                    cost=book[d,key(p,z,t)]
                    assert prices.setdefault(mask,cost)==cost
            assert len(prices)==8
            if d==16:assert len(set(prices.values()))==1
            terms.append((sum(1<<(x-1) for x in Y),prices))
        worst=-1
        assert pts==list(range(1,len(pts)+1))
        for mask in range(1<<len(pts)):
            bill=sum(prices[mask&m] for m,prices in terms)
            assert bill<=limit
            worst=max(worst,bill)
            total+=1
            tight+=bill==limit
            if bill==limit and not corrupted:
                m,prices=terms[0]
                prices[m&mask]+=1
                assert sum(t[mask&y] for y,t in terms)>limit
                prices[m&mask]-=1
                corrupted=True
        maxima[worst]+=1
    assert corrupted
    if d==16:
        assert set(spectra)=={(4,2,1,0,6,4,0),(5,0,2,0,6,4,0),(7,0,0,0,6,0,4)}
        print('PASS spectra at 16',sorted(spectra.items()))
    print('PASS degree',d,'leaves',len(leaves),'binary markings',total,'tight',tight,
          'maxima',sorted(maxima.items()),'REJECT one-unit increase',flush=True)

if __name__=='__main__':
    weights,book=raw()
    literal(15,read()[2],book,2697)
    literal(16,read16(),book,528)
    blocks(weights,2400,0,378)
    @cache
    def slot(z,p,m):
        c=key(p,z,(1,)*m+(0,)*(3-m))
        return book.get((15,c),12400),book.get((16,c),12400)
    rows(weights,fees=(480,360,0),minimum=0,slot=slot)
