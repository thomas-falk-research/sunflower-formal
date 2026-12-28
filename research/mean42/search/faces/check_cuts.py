"""Independent graph and candidate replay without OR-Tools or model imports."""
from pathlib import Path
from itertools import combinations
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / 'named'))
from family import snapshot
from audit import audit

if not __debug__:
    raise RuntimeError("enable assertions")

cases = [('d96',6,[0,0,0,6]),('d95',6,[0,0,1,5]),('d94a',6,[0,0,2,4]),
         ('d94b',6,[0,1,0,5]),('seven',7,None),('eight',8,None),('variable',None,None),
         ('rigid-six',6,None),('rigid-free',None,None)]


def witness(edges):
    # A five-edge cut needs at most one endpoint per edge on its smaller side.
    vertices = sorted(set().union(*edges))
    for k in range(1,len(vertices)//2+1):
        for side in combinations(vertices,k):
            if sum(len(e.intersection(side))==1 for e in edges)>4:
                return True
    return False


def replay(doc,e,hist,extra):
    assert doc['instance']==[18,69,[13,16],e,2899,None,None,None,False]
    assert doc['binary_rows']==3060 and doc['exceptional_histogram']==hist
    print(doc['status'],doc['elapsed'],flush=True)
    for it in doc['iterations']:
        if 'rows' not in it:
            continue
        rows = it['rows']
        rec = snapshot(rows,18)
        bad = audit(rows,18,rec,2899,allow_flowers=True)
        assert len(rows)==69 and all(13<=d<=16 for d in rec['d'].values())
        assert rec['M']==it['M'] and rec['exceptional']==tuple(it['actual'])
        proposed = set(it['proposed'])
        assert proposed<=set(range(18)) and (e is None or len(proposed)==e)
        ds = [rec['d'][x] for x in proposed]
        assert hist is None or hist==[ds.count(i) for i in range(13,17)]
        F = [{x for x in range(18) if 2**x & a} for a in rows]
        full = sum(A<=proposed for A in F)
        assert full+36<=7*len(ds)
        assert 1440+36*full<=sum(69*i-840+25*(i==13) for i in ds)
        if extra:
            assert len(ds)!=6 or (min(ds)==16 and full==0)
            for prices in [[360,150,150,78],[600,300,96,78],[600,360,300,76]]:
                assert 600*(276-14*18)+304*full<=sum(600*(d-14)+d*prices[d-13] for d in ds)
        cuts = it['cuts']
        assert bad==sum(v for k,v in cuts.items() if k.startswith('core'))
        assert len(set(it['actual'])-proposed)==cuts.get('obstruction',0)
        assert len(proposed-set(it['actual']))==cuts.get('split',0)
        broken = 0
        for x,y in combinations(range(18),2):
            edges = [A-{x,y} for A in F if {x,y}<=A]
            if len(edges)==6:
                assert all(sum(v in a for a in edges)==2 for v in set().union(*edges))
                assert any(len(set().union(*trio))==3 for trio in combinations(edges,3))
            if len(edges)>=5 and witness(edges):
                broken += 1
        assert broken==cuts.get('bipartite',0)
        print('M',rec['M'],'proposed',len(ds),'D',sum(ds),'full',full,'actual',len(it['actual']),
              'sunflowers',bad,'violating pair cuts',broken,flush=True)
        if not bad and proposed==set(it['actual']):
            audit(rows,18,rec,2899)
            print('SURVIVOR REQUIRES REVIEW', rows)


if __name__=='__main__':
    for tag,e,hist in cases:
        print(tag)
        replay(json.loads(Path('results/face-'+tag+'.json').read_text()),e,hist,tag.startswith("rigid"))
