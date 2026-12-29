"""Instantiate the same marked-neighbour proof with four integer fee vectors."""
from pathlib import Path
import json,re,sys
HERE=Path(__file__).resolve().parent
ZERO=HERE.parent/'zero'
sys.path.insert(0,str(ZERO))
from price import expand,render,emit

NAMES='DEFG'
PARTS='Rates Prices Defs Order Check Blocks Book Rows Audit Cost Bound'.split()

def read_data(letter):
    assert letter in NAMES
    data=json.loads((HERE/(letter+'.json')).read_text())
    a,b=data['constant']
    c,d=data['total']
    u=data['unit']
    t=-data['offset']
    assert min(a,b,c,d,t)>=0 and a>=b and 0<u<=2400
    w=[13*a-u-2*t,14*b-2*t,u+c-2*t,2*u+d-2*t]
    assert min(w)>0
    return data,w,24*u-36*t

def instance(letter,folder):
    data,w,bound=read_data(letter)
    generate(folder,'Band'+letter,data,w)
    print(letter,w,bound,flush=True)

def generate(folder,prefix,data,w):
    split,fees=expand(data)
    def output(part,s):
        (folder/(prefix+part+'.v')).write_text(s)
    output('Rates',emit(split).replace('nine/render.py','eleven/expand.py'))
    output('Prices',render(fees).replace('zero/price.py','eleven/expand.py'))
    sub={2400:data['unit'],378:-data['offset'],756:-2*data['offset'],
         480:data['constant'][0],360:data['constant'][1],2697:data['total'][0],
         528:data['total'][1],3084:w[0],4284:w[1],4341:w[2],4572:w[3]}
    for part in PARTS[2:]:
        name=('Slot' if part in ('Cost','Audit') else 'Eleven')+part
        s=(ZERO/(name+'.v')).read_text()
        s=s.replace('Eleven',prefix).replace('SlotPrices',prefix+'Prices').replace('SlotAudit',prefix+'Audit')
        s=s.replace('SlotCost',prefix+'Cost')
        s=re.sub(r'\b\d+\b',lambda m:str(sub.get(int(m[0]),int(m[0]))),s)
        output(part,s)

if __name__=='__main__':
    for letter in NAMES:instance(letter,Path(sys.argv[1]))
