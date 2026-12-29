"""Intersect the four new integer rules with the entire previous ledger."""
import csv,io,json,sys
from pathlib import Path
from expand import NAMES,read_data

def save(suffix,text):
    path=Path('results/eleven-'+suffix)
    if '--write' in sys.argv:path.write_text(text)
    assert text==path.read_text()

def main():
    old=json.loads(Path('results/zero-coverage.json').read_text())
    rules=[read_data(n)[1:] for n in NAMES]
    columns=['e13','e14','e15','e16','s13','s14','s15','s16']
    killed=io.StringIO()
    writer=csv.writer(killed,lineterminator='\n')
    writer.writerow(columns+['named',*['margin_'+n for n in NAMES]])
    cases=[]
    print('e previous removed_D removed_E removed_F removed_G remaining named_left')
    for c in old['cases']:
        e=c['e']
        count=[0]*5
        left=0
        records=[]
        for h,s,n,_,_,old_ok in c['profiles']:
            margins=[sum(x*y for x,y in zip(h,w))-target for w,target in rules]
            if old_ok:
                j=next((i for i,x in enumerate(margins) if x<0),4)
                count[j]+=1
                if j<4:writer.writerow([*h,*s,n,*margins])
                else:left+=n
            records.append([h,s,n,old_ok,margins,old_ok and min(margins)>=0])
        assert c['remaining']==sum(count)
        print(e,c['remaining'],*count,left)
        cases.append(dict(e=e,previous=c['remaining'],removed=count[:-1],remaining=count[-1],named_left=left,profiles=records))
    assert sum(c['remaining'] for c in cases)==1411
    assert [(c['e'],sum(c['removed'])) for c in cases if any(c['removed'])]==[(11,17),(12,4),(13,1)]
    previous=[h+s for h,s,n,b,m,t in cases[11]['profiles'] if b]
    current=[h+s for h,s,n,b,m,t in cases[11]['profiles'] if t]
    assert len(current)==139 and len(set(tuple(h[:4]) for h in current))==45
    assert all(a<=1 and b<=5 and 1<=c<=9 and 1<=d<=7 for a,b,c,d,*s in current)
    with open('results/zero-eleven.csv') as f:
        assert previous==[list(map(int,r)) for r in list(csv.reader(f))[1:]]
    out=io.StringIO()
    writer=csv.writer(out,lineterminator='\n')
    writer.writerow(columns)
    writer.writerows(current)
    print('PASS 139 at eleven, 45 exceptional histograms. Total left 1411.')
    save('remaining.csv',out.getvalue())
    save('excluded.csv',killed.getvalue())
    save('coverage.json',json.dumps(dict(degrees=old['degrees'],rules=dict(zip(NAMES,rules)),
        fields=['exceptional','split','named_count','prior_survivor','margins','survivor'],cases=cases),
        separators=(',',':'))+'\n')
if __name__=='__main__':main()
