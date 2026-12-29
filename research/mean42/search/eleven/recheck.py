"""Independent cost replay. Reuse the literal-set tester on all original leaves."""
from pathlib import Path
from functools import cache
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'zero'))
from review import raw,literal,read,read16,blocks,rows,key
from expand import NAMES,read_data

def run(name):
    data,w,target=read_data(name)
    print('Checking',name,w,target,flush=True)
    weights,book=raw(HERE/(name+'.json'))
    literal(15,read()[2],book,data['total'][0])
    literal(16,read16(),book,data['total'][1])
    blocks(weights,data['unit'],0,-data['offset'])
    @cache
    def slot(z,p,m):
        c=key(p,z,(1,)*m+(0,)*(3-m))
        return book.get((15,c),12400),book.get((16,c),12400)
    rows(weights,fees=(*data['constant'],0),minimum=0,slot=slot)

if __name__=='__main__':
    for n in NAMES:run(n)
