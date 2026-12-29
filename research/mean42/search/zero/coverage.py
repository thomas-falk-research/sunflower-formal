"""Exact histograms on 18 named support points with total incidence 276."""
import csv,io,json,sys
from math import factorial,prod
from itertools import product
from pathlib import Path

def save(name,s):
    p=Path('results/zero-'+name)
    if '--write' in sys.argv:p.write_text(s)
    assert p.read_text()==s

def enumerate_all():
    for a,b,c,x,y,z in product(range(5),range(7),range(13),range(5),range(7),range(13)):
        if 3*(a+x)+2*(b+y)+c+z!=12:continue
        n=18-a-b-c-x-y-z
        for d in range(n+1):
            yield (a,b,c,d,x,y,z,n-d)

def main():
    p=json.loads(Path('search/zero/prices.json').read_text())
    u=p['unit']
    delta=2*p['offset']
    t=24*u+18*delta
    fees=[p['constant'][0]*13,p['constant'][1]*14]+p['total']
    v=[w+u*(j-1)+delta for j,w in enumerate(fees)]
    assert v==[3084,4284,4341,4572] and t==43992
    old=json.loads(Path('results/range-coverage.json').read_text())
    original=set(enumerate_all())
    assert len(original)==4529
    with open('results/range-ten.csv') as f:
        ordered=[tuple(map(int,r)) for r in list(csv.reader(f))[1:]]
    removed={}
    cases=[]
    print('e total previous newly_excluded remaining named_remaining')
    for c in old['cases']:
        e=c['e']
        rows=[]
        killed=left=named=0
        for h,s,cap,m,ok,n in c['profiles']:
            r=tuple(h+s)
            original.remove(r)
            assert n==factorial(18)//prod(map(factorial,r)) and sum(h)==e
            assert sum(r)==18 and sum((13+i%4)*x for i,x in enumerate(r))==276
            assert m==[sum(x*y for x,y in zip(h,b))-a for b,a in old['rules']]
            assert ok==(cap>=0 and min(m)>=0)
            score=sum(x*y for x,y in zip(h,v))
            if ok and score<t:
                killed+=1
                removed[r]=(score,t-score,n)
            if ok and score>=t:
                named+=n
                left+=1
            rows.append([h,s,n,ok,score-t,ok and score>=t])
        assert killed+left==c['remaining']
        print(e,len(rows),c['remaining'],killed,left,named)
        cases.append(dict(e=e,previous=c['remaining'],removed=killed,remaining=left,
                          named_left=named,profiles=rows))
    assert not original and len(ordered)==20 and set(ordered)==set(removed)
    assert max(x for x,_,_ in removed.values())==43989
    assert sum(c['remaining'] for c in cases)==1433 and cases[11]['remaining']==156
    print('excluded',len(removed),'named',sum(n for _,_,n in removed.values()),
          'min deficit',min(y for _,y,_ in removed.values()))
    save('coverage.json',json.dumps(dict(degrees=[13,14,15,16],coefficients=v,target=t,
        fields=['exceptional','split','named_count','prior_survivor','margin','survivor'],
        cases=cases),separators=(',',':'))+'\n')
    out=io.StringIO()
    writer=csv.writer(out,lineterminator='\n')
    writer.writerow(['e13','e14','e15','e16','s13','s14','s15','s16','score','deficit','named'])
    writer.writerows(r+removed[r] for r in ordered)
    save('excluded.csv',out.getvalue())
    out=io.StringIO()
    writer=csv.writer(out,lineterminator='\n')
    writer.writerow(['e13','e14','e15','e16','s13','s14','s15','s16'])
    writer.writerows(h+s for h,s,n,old,m,ok in cases[11]['profiles'] if ok)
    save('eleven.csv',out.getvalue())

if __name__=='__main__':main()
