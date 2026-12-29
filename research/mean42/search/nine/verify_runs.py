"""Cross-check exact named assignments, with literal roots and cell counts."""
from pathlib import Path
import json
import sys
from replay import five
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'eight'))
from review import replay

runs=[('eight',8,False,60,4290),('nine',9,False,180,4291),
      ('mixed',9,True,180,4292),('free',None,False,180,4293)]

def review(doc,e,mixed,seconds,seed):
    replay(doc,e,mixed,seconds,seed)
    for it in doc['iterations']:
        if 'rows' not in it:
            continue
        F=[{x for x in range(18) if v>>x&1} for v in it['rows']]
        exc=set(it['proposed'])
        d={x:sum(x in r for r in F) for x in exc}
        assert 4992+48*sum(r<=exc for r in F)<=sum([611,602,613,608][v-13] for v in d.values())
        bad=0
        for r in F:
            for x in exc&r:
                if d[x]!=16:
                    continue
                other=sorted(r-{x})
                root=tuple(next((next(iter(s-r))+1 for s in F if r-s=={y}),0) for y in other)
                cells=tuple(sum(s&r=={x,y} for s in F) for y in other)
                bad+=not five(root,cells)
        assert bad==it['cuts'].get('five',0)
        print('PASS independent five-pattern cut count',bad)

if __name__=='__main__':
    for name,*args in runs:
        print(name)
        review(json.loads(Path('results/nine-'+name+'.json').read_text()),*args)
