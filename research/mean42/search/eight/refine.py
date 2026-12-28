"""Specialize the checked proof sources to additional integer schedules.

Emit all files for inspection with --emit DIRECTORY. Each instance uses
only the original lemmas, independently of the two experimental books.
"""
from pathlib import Path
import re
from render import prices, render

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOF = ROOT/'proof'
# unit: (block shift, debit at 13,14,15,16, auxiliary solver limit)
RATES = {208:(34,40,40,26,26,1248), 358:(54,68,68,68,34,2148), 816:(408,186,186,186,68,4896)}
PARTS = ('Rates','Defs','Blocks','Check','Order','Book','Rows')


def name(u):
    return 'Price'+str(u)


def tables(u):
    return prices(f'refine-{u}.json',RATES[u])


def instance(u,folder):
    folder.mkdir(parents=True,exist_ok=True)
    target = name(u)
    shift,a,b,c,d,_ = RATES[u]
    changes = {1240:u,420:shift,422:a,303:b,200:c,110:d,440:4*d}
    # Replace only complete integer literals. The guard price remains 12400.
    def specialize(s):
        s = re.sub(r'\bMix(?=[A-Z])',target,s)
        return re.sub(r'\b[0-9]+\b',lambda m:str(changes.get(int(m[0]),m[0])),s)
    for part in PARTS:
        if part=='Rates':
            text = render(tables(u))
        else:
            text = specialize((PROOF/('Mix'+part+'.v')).read_text())
        (folder/(target+part+'.v')).write_text(text)
    bound = (PROOF/'Eight.v').read_text().split('Lemma mix_max')[0]
    assert bound.rstrip().endswith('Qed.')
    (folder/(target+'Bound.v')).write_text(specialize(bound))


if __name__=='__main__':
    import sys
    assert len(sys.argv)==3 and sys.argv[1]=='--emit'
    for u in RATES:
        instance(u,Path(sys.argv[2]))
