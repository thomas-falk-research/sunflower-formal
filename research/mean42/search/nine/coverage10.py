"""Intersect the exact inequality with every previous degree profile at the next threshold."""
from math import factorial, prod
import csv
import io
import json
from pathlib import Path
import sys

def save(name,data):
    path=Path('results/ten-'+name)
    if '--write' in sys.argv:
        path.write_text(data)
    assert path.read_text()==data

def main():
    base=json.loads(Path('results/nine-coverage.json').read_text())
    data=json.loads(Path(__file__).with_name('ten.json').read_text())
    a,b,c=data['fees']
    loss=[13*a-512,14*b,data['limit'],16*c+1024]
    assert loss==[1334,1344,1360,1344] and 24*512>9*max(loss)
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
            limit=min(cap,(bill-12288)//64)
            profiles.append([h,s,cap,bill,limit,ways])
            if limit>=0:
                count+=1
                tighter+=limit<cap
                left+=ways
            elif cap>=0:
                removed+=1
                named+=ways
                table.writerow([*h,*s,ways,cap,bill,12288-bill,limit])
        assert count+removed==old['remaining']
        assert len({(tuple(a),tuple(b)) for a,b,*_ in profiles})==len(profiles)
        print(e,old['remaining'],removed,count,tighter,named)
        cases.append(dict(e=e,previous=old['remaining'],removed=removed,
                          remaining=count,tighter=tighter,named_removed=named,named_left=left,profiles=profiles))
    assert sum(len(d['profiles']) for d in cases)==4529
    assert sum(d['removed'] for d in cases)==cases[9]['removed']==390 and cases[9]['remaining']==0
    assert sum(d['remaining'] for d in cases)==2069
    gone=[h for h,s,c,*_ in cases[9]['profiles'] if c>=0]
    histograms=len(set(map(tuple,gone)))
    print('PASS e=9 removed',len(gone),'pairs in',histograms,'histograms, mixed',
          sum(sum(x>0 for x in h)>1 for h in gone),'minimum shortfall',
          min(12288-b for h,s,c,b,*_ in cases[9]['profiles'] if c>=0))
    print('PASS 2069 remain, tightened cap',sum(d['tighter'] for d in cases))
    save('excluded.csv',out.getvalue())
    save('coverage.json',json.dumps(dict(degrees=[13,14,15,16],losses=loss,
        threshold=12288,full_coefficient=64,negative_cap='excluded',
        fields=['exceptional','split','previous_cap','loss_sum','new_cap','named_count'],
        cases=cases),separators=(',',':'))+'\n')

if __name__=='__main__':
    main()
