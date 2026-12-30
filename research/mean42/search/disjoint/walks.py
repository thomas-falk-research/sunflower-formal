import re
import subprocess,sys
from incidence import *
root=HERE.parents[3]
def starts():
    a=(root/'rust/tests/iota_five.rs').read_text().split('const IOTA5:')[1].split('];')[0]
    i5=[int(x,16) for x in re.findall('0x[0-9a-fA-F]+',a)]
    b=(root/'coq/Product.v').read_text().split('Definition iota4 : Family :=')[1].split(']].')[0]+']]'
    i4=[sum(1<<int(x) for x in s.split(';')) for s in re.findall(r'\[([0-9; ]+)\]',b)]
    assert (len(i4),len(i5))==(27,78)
    return i4,i5
def tasks():
    i4,i5=starts()
    for j,w in enumerate(choices()):
        f=seed(w)
        for e in [2,4]:
            yield ''.join(map(str,w)),(20-sum(w)+e,4,0,5,69000+e*100+j,4000),f
    for n in [9,10,11,12]:
        yield 'K30',(n,4,1,0,30100+n,10000),i4
    for n in [14,15,16,17]:
        yield 'K101',(n,5,1,0,10100+n,4000),i5 if n>=15 else []
        yield 'K101',(n,5,1,0,10200+n,4000),[]
if __name__=='__main__':
    for tag,args,f in tasks():
        data=' '.join(map(str,[*args,len(f),*f]))+'\n'
        v=list(map(int,subprocess.check_output([sys.argv[1]],input=data,text=True).split()))
        print(json.dumps(dict(tag=tag,args=args,start=len(f),size=len(v),rows=v)),flush=True)
