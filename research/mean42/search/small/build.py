"""Add an extra payment when a split component has at most six rows."""
import json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'eleven'))
from expand import generate,PARTS

def read(name):
    data=json.loads((HERE/(name+'.json')).read_text())
    u=data['unit']
    a,b=data['constant']
    c,d=data['total']
    assert data['offset']==0 and a>=b>=0 and u==840 and data['extra']>0
    return data,[13*a-u,14*b,u+c,2*u+d]

def emit_one(name,folder):
    data,w=read(name)
    extra=data['extra']
    prefix='Short'+name
    generate(folder,prefix,data,w)
    def path(part):return folder/(prefix+part+'.v')
    def edit(part,old,new):
        p=path(part)
        s=p.read_text()
        assert s.count(old)==1
        p.write_text(s.replace(old,new))
    edit('Defs','840*(Z.of_nat n-7)-0.',f'840*(Z.of_nat n-7)+(if (n<=?6)%nat then {extra} else 0).')
    edit('Book','840*(Energy.deg F x-14)-0<=ext_account F x.',
         f'840*(Energy.deg F x-14)+(if (length (starF x F)=?13)%nat then {extra} else 0)<=ext_account F x.')
    edit('Book','unfold target_block in *. lia.',
         '''unfold target_block in *.
 destruct (Nat.leb_spec (length C) 6), (Nat.leb_spec (length D) 6),
   (Nat.eqb_spec (length C+length D) 13); lia.''')
    p=path('Bound')
    s=p.read_text().split('Theorem marked_bound')[0]
    assert s.endswith('Qed.\n\n')
    p.write_text(s+(HERE/'Sum.inc').read_text().replace('EXTRA',str(extra)))
    print(name,w,'split degree 13 extra',extra,flush=True)
if __name__=='__main__':
    for name in sys.argv[2:]:emit_one(name,Path(sys.argv[1]))
