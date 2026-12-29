"""Instantiate the checked whole-link argument with other integer schedules.
No new search or pruning. Only the prices and the per-block offset vary."""
from pathlib import Path
import sys
import json
import re
from itertools import permutations
HERE=Path(__file__).resolve().parent
NINE=HERE.parent/'nine'
sys.path.insert(0,str(NINE))
from render import keys3,emit,index
from render15 import fee_table

NAMES=('A','B','C')
PARTS='Rates Fees Defs Order Audit Check Blocks Book Cost Rows Bound'.split()
def read(name):
    data=json.loads((HERE/(name+'.json')).read_text())
    assert data['unit']==600 and data['shift']==0
    keys=keys3()
    w=data['weights']
    assert len(keys)==1780 and len(w)==3560
    assert all(type(v) is int and -1800<=v<=600 for v in w)
    split=[dict(zip(keys,w[d:d+1780])) for d in (0,1780)]
    exc={}
    for z,p,v in data['root']:
        assert type(v) is int and 0<=v<=600
        for order in permutations(range(3)):
            k=(index(tuple(z[i] for i in order)),tuple(p[i] for i in order))
            assert exc.setdefault(k,v)==v
    return data,split,exc

def instance(name,out):
    data,split,exc=read(name)
    prefix='Mix'+name
    def put(part,src):
        src=src.replace('Star',prefix).replace('Fees15',prefix+'Fees').replace('Audit15',prefix+'Audit')
        (out/(prefix+part+'.v')).write_text(src)
    put('Rates',emit(split).replace('nine/render.py','range/instantiate.py'))
    put('Fees',fee_table(exc).replace('nine/render15.py','range/instantiate.py').replace('Z.max 16','Z.max 0'))
    a,b,c=data['fees']
    u=data['unit']
    o=data['offset']
    t=data['limit']
    def template(part):
        return (NINE/(part+'.v')).read_text()
    def change(s,sub):
        return re.sub(r'\b\d+\b',lambda m:str(sub.get(int(m[0]),int(m[0]))),s)
    for part in ('Check','Blocks','Order','Defs','Book','Rows','Cost','Audit'):
        src=template('Audit15' if part=='Audit' else 'Star'+part)
        if part=='Order':
            src=src.replace('(16<=charge','(0<=charge')
        if part=='Defs':
            src=src.replace('512*(Z.of_nat n-7)',f'{u}*(Z.of_nat n-7)-{o}')
        if part=='Book':
            src=src.replace('512*(Energy.deg F x-14)',f'{u}*(Energy.deg F x-14)-{2*o}')
        if part=='Rows':
            src=src.replace('-64','0').replace('(-16)','0')
        put(part,change(src,{142:a,96:b,20:c,848:t-u}))
    # Each split point loses 2o, one allowance per component. Move
    # that allowance onto every point, then subtract it from the losses.
    src=template('Ten').split('Lemma star_max')[0]
    src=src.replace('512*(Energy.deg F x-14)<=',f'512*(Energy.deg F x-14)-{2*o}<=')
    src=src.replace('+64*mass (full_rows F)',f'-{2*o}*mass (points F)')
    src=src.replace('14*mass X)<=',f'14*mass X)-{2*o}*mass X<=')
    src=src.replace('then 1360 else 1344.',f'then {t-2*o} else if (n=?14)%nat then {14*b-2*o} else {2*u+16*c-2*o}.')
    src=change(src,{512:u,142:a,96:b,20:c,848:t-u,1334:13*a-u-2*o})
    put('Bound',src.rstrip()+'\nPrint Assumptions star_bound.\n')

if __name__=='__main__':
    for name in sys.argv[1:] or NAMES:
        instance(name,HERE)
