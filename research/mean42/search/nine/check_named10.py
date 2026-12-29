"""Read labelled assignments independently of the modelling package."""
from pathlib import Path
from collections import Counter
import json
from verify_runs import review
from retain import read

fixtures=[('nine',9,False,90,4300),('ten',10,False,240,4301),
          ('mixed',10,True,240,4302),('free',None,False,240,4303)]

def verify(doc,e,mixed,seconds,seed):
    review(doc,e,mixed,seconds,seed)
    catalogue=set()
    for K in read()[2]:
        triples=[{i for i in range(17) if a&(1<<i)} for a in K]
        assert all(len(t)==3 for t in triples)
        deg=[sum(i in t for t in triples) for i in range(17)]
        catalogue.add(tuple(sorted(deg)))
    assert len(catalogue)==6
    for step in doc['iterations']:
        if 'rows' not in step:continue
        rows=[{i for i in range(18) if a&(1<<i)} for a in step['rows']]
        exc=set(step['proposed'])
        charges=Counter()
        for x in exc:
            star=[r-{x} for r in rows if x in r]
            d=len(star)
            charges[d]+=1
            deg=sorted(sum(y in t for t in star) for y in range(18) if y!=x)
            assert sum(deg)==3*d
            if d==16:assert 3 not in deg
            if d==15:assert tuple(deg) in catalogue
        full=sum(r<=exc for r in rows)
        assert 12288+64*full<=sum([1334,1344,1360,1344][i-13]*n for i,n in charges.items())
        print('PASS actual named neighbour lists for proposed degrees',dict(sorted(charges.items())))

if __name__=='__main__':
    for name,*args in fixtures:
        print(name)
        verify(json.loads(Path('results/ten-'+name+'.json').read_text()),*args)
