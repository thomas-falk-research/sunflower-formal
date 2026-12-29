"""Enumerate each pair directly and compare with the entire previous ledger."""
from build import read
from itertools import product
from pathlib import Path
from math import factorial,prod
import csv,io,json,sys

def save(name,body):
    p=Path('results/short-'+name)
    if '--write' in sys.argv:p.write_text(body)
    assert p.read_text()==body

def rows(n):
    for a,b,c,x,y in product(range(5),range(7),range(13),range(5),range(7)):
        d=n-a-b-c
        z=12-3*(a+x)-2*(b+y)-c
        w=18-n-x-y-z
        if min(d,z,w)>=0:yield (a,b,c,d),(x,y,z,w)

def main():
    base=Path('results')
    old=json.loads((base/'eleven-coverage.json').read_text())
    previous={(tuple(h),tuple(s)):(n,t) for m in old['cases'] for h,s,n,_,_,t in m['profiles']}
    tests=json.loads((base/'range-coverage.json').read_text())['rules']
    tests+=list(old['rules'].values())+[[[3084,4284,4341,4572],43992]]
    rules={}
    for label in 'HIJ':
        data,w=read(label)
        rules[label]=[w,24*data['unit'],data['extra']]
    files=[io.StringIO() for _ in range(3)]
    before,after,excluded=[csv.writer(f,lineterminator='\n') for f in files]
    cols='e13 e14 e15 e16 s13 s14 s15 s16'.split()
    for out in (before,after):out.writerow(cols)
    excluded.writerow(cols+['named','margin_H','margin_I','margin_J'])
    cases=[]
    hit=[0]*3
    def score(v,w):return sum(x*y for x,y in zip(v,w))
    print('e previous removed_H removed_I removed_J remaining named_left')
    for e in range(19):
        counts=[0]*4
        named=0
        records=[]
        for h,s in rows(e):
            n,allowed=previous.pop((h,s))
            assert n==factorial(18)//prod(map(factorial,h+s))
            assert sum(h+s)==18 and sum((13+j%4)*v for j,v in enumerate(h+s))==276
            assert allowed==(e>=11 and all(score(h,w)>=t for w,t in tests))
            m=[score(h,w)-t-k*s[0] for w,t,k in rules.values()]
            ok=allowed and min(m)>=0
            if allowed:
                before.writerow(h+s)
                counts[next((j for j,v in enumerate(m) if v<0),3)]+=1
                for j,v in enumerate(m):hit[j]+=v<0
                if ok:
                    after.writerow(h+s)
                    named+=n
                else:excluded.writerow([*h,*s,n,*m])
            records.append([h,s,n,allowed,m,ok])
        print(e,sum(counts),*counts,named)
        cases.append(dict(e=e,previous=sum(counts),removed=counts[:-1],remaining=counts[-1],named_left=named,profiles=records))
    assert not previous and sum(len(m['profiles']) for m in cases)==4529
    assert sum(m['previous'] for m in cases)==1411
    assert [m['remaining'] for m in cases]==[0]*11+[121,281,304,257,191,122,61,19]
    print('individual failures',hit,'union',sum(sum(m['removed']) for m in cases))
    print('remaining',sum(m['remaining'] for m in cases))
    for p,f in zip(['prior.csv','remaining.csv','excluded.csv'],files):save(p,f.getvalue())
    save('coverage.json',json.dumps(dict(degrees=old['degrees'],rules=rules,
        fields=['exceptional','split','named_count','prior_survivor','margins','survivor'],cases=cases),
        separators=(',',':'))+'\n')
if __name__=='__main__':main()
