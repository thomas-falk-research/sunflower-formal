"""Construct and exhaustively check the finite sharpness example. Run from proof/."""
from itertools import combinations
from pathlib import Path
import re
from io import StringIO
if not __debug__:
    raise RuntimeError("enable assertions")
base=[15,30,43,71,51,83,53,101,89,105,54,102,90,106,29]
atlas=[7,11,21,26,28,38,41,44,49,50]
stars=[x+(y<<7) for x in (1,2) for y in atlas]
triangle=[3<<13,5<<13,6<<13]
partial=base+stars+[p+z for p in (68,40) for z in triangle]
def admissible(x,f):
    return x not in f and not any(x&y==x&z==y&z for y,z in combinations(f,2))
def additions(f):
    # Symmetry of coordinates beyond 15 reduces one-row extensions to four fresh labels.
    return [x for q in combinations(range(20),4) if admissible((x:=sum(1<<v for v in q)),f)]
extra=additions(partial)
assert extra==[p+z for p in (12,48,80) for z in triangle]
full=partial+extra
print('Additional masks',extra)
for f in [partial,full]:
    assert len(set(f))==len(f) and all(x.bit_count()==4 for x in f)
    cases=list(combinations(f,3))
    assert all(not x&y==x&z==y&z for x,y,z in cases)
    total=sum(bool(x&y) for x in f for y in f)
    print('Size',len(f),'triples',len(cases),'ordered meetings',total,'mean',total/len(f))
    pts=[1,2,4,8]
    s=[sum(x&15==p for x in f)for p in pts]
    m=[max(sum(x&y==p for x in f) for y in f if y&p)for p in pts]
    pairs=[sum(x&15==p+q for x in f)for p,q in combinations(pts,2)]
    labels=[[x&~15 for x in f if x&15==15-p]for p in pts]
    assert s==[10,10,3,3] and labels==[[16],[16],[32],[64]]
    assert pairs[:5]==[2]*5 and [v>=9 or w>=8 for v,w in zip(m,s)]==[True,True,False,False]
    print('Root 15','s',s,'peak',m,'pairs',pairs,'labels',labels,'meetings',sum(bool(x&15) for x in f))
print('One-row additions to 50',additions(full))
if Path('Sharp.v').exists():
    values=re.search(r'Definition witness := \[([0-9;]+)\]%N',Path('Sharp.v').read_text())[1]
    assert full==list(map(int,values.split(';')))
    print('Coq input matches')
else:
    print('Definition witness := ['+';'.join(map(str,full))+']%N.')
with StringIO() as out:
    print('row_index,mask,point_1,point_2,point_3,point_4,intersection_with_root_mask,meeting_count',file=out)
    meetings=0
    for i,x in enumerate(full):
        n=sum(bool(x&y) for y in full)
        meetings+=n
        print(i,x,*(j for j in range(16) if x>>j&1),x&15,n,sep=',',file=out)
    assert len(full)==50 and meetings==1640 and sum(bool(x&15) for x in full)==44
    assert out.getvalue()==Path('../results/Family50.csv').read_text()
    print('CSV input matches')
