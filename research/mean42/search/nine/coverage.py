"""Intersect the exact inequality with every previous degree profile."""
from math import factorial, prod
import csv
import io
import json
from pathlib import Path
import sys

def save(name,data):
    path=Path('results/nine-'+name)
    if '--write' in sys.argv:
        path.write_text(data)
    assert path.read_text()==data

def main():
    base=json.loads(Path('results/refined-coverage.json').read_text())
    fees=json.loads(Path(__file__).with_name('tri.json').read_text())[-5:-1]
    loss=[208*(i-1)+(13+i)*w for i,w in enumerate(fees)]
    assert loss==[611,602,613,608] and 24*208>8*max(loss)
    out=io.StringIO()
    table=csv.writer(out,lineterminator='\n')
    table.writerow(['e13','e14','e15','e16','s13','s14','s15','s16','named_count',
                    'previous_cap','loss_sum','shortfall_at_zero','new_cap'])
    print('e  previous  removed  remaining  tighter  named_removed')
    cases=[]
    for old in base['cases']:
        count=tighter=removed=named=left=0
        profiles=[]
        e=old['e']
        for h,s,_,_,cap,ways in old['profiles']:
            assert sum(h)==e and sum(h+s)==18 and len(h)==len(s)==4
            assert sum((a+b)*(i+13) for i,(a,b) in enumerate(zip(h,s)))==276
            assert ways==factorial(18)//prod(map(factorial,h+s))
            bill=sum(a*b for a,b in zip(h,loss))
            limit=min(cap,(bill-4992)//48)
            profiles.append([h,s,cap,bill,limit,ways])
            if limit>=0:
                count+=1
                tighter+=limit<cap
                left+=ways
            elif cap>=0:
                removed+=1
                named+=ways
                table.writerow([*h,*s,ways,cap,bill,4992-bill,limit])
        assert count+removed==old['remaining']
        assert len({(tuple(a),tuple(b)) for a,b,*_ in profiles})==len(profiles)
        print(e,old['remaining'],removed,count,tighter,named)
        cases.append(dict(e=e,previous=old['remaining'],removed=removed,
                          remaining=count,tighter=tighter,named_removed=named,named_left=left,profiles=profiles))
    assert sum(len(d['profiles']) for d in cases)==4529
    assert sum(d['removed'] for d in cases)==cases[8]['removed']==291 and cases[8]['remaining']==0
    assert sum(d['remaining'] for d in cases)==2459
    gone=[h for h,s,c,*_ in cases[8]['profiles'] if c>=0]
    assert len(set(map(tuple,gone)))==39
    print('PASS e=8 removed',len(gone),'pairs in 39 histograms, mixed',
          sum(sum(x>0 for x in h)>1 for h in gone),'minimum shortfall',
          min(4992-b for h,s,c,b,*_ in cases[8]['profiles'] if c>=0))
    print('PASS 2459 remain, tightened cap',sum(d['tighter'] for d in cases))
    save('excluded.csv',out.getvalue())
    save('coverage.json',json.dumps(dict(degrees=[13,14,15,16],losses=loss,
        threshold=4992,full_coefficient=48,negative_cap='excluded',
        fields=['exceptional','split','previous_cap','loss_sum','new_cap','named_count'],
        cases=cases),separators=(',',':'))+'\n')

if __name__=='__main__':
    main()
