"""Independent checks on all literal links, marked components and row orders."""
from build import HERE,read
from functools import cache
from review import raw,literal,read as census,read16,blocks,rows,key

def run(name):
    data,weights=read(name)
    print('Checking',name,weights,data['extra'],flush=True)
    tables,book=raw(HERE/(name+'.json'))
    literal(15,census()[2],book,data['total'][0])
    literal(16,read16(),book,data['total'][1])
    blocks(tables,unit=data['unit'],shift=0,extra=data['extra'])
    @cache
    def slot(z,p,m):
        c=key(p,z,(1,)*m+(0,)*(3-m))
        return book.get((15,c),12400),book.get((16,c),12400)
    rows(tables,fees=(*data['constant'],0),minimum=0,slot=slot)

if __name__=='__main__':
    for n in 'HIJ':run(n)
