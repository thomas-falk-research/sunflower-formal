"""Exact intersection with the cumulative profile ledger, recording every exclusion."""
from pathlib import Path
from itertools import product
import sys,csv,io,json
from instantiate import read,NAMES

def save(name,s):
    p=Path('results/range-'+name)
    if '--write' in sys.argv:p.write_text(s)
    assert p.read_text()==s

def bills():
    out=[]
    for name in NAMES:
        d=read(name)[0]
        a,b,c=d['fees']
        v=d['unit']
        r=2*d['offset']
        out.append(([13*a-v-r,14*b-r,d['limit']-r,16*c+2*v-r],24*v-18*r))
    assert out==[([960,1680,1500,1200],14400),([330,1020,990,1120],10080),([960,1540,1692,1200],14400)]
    return out

def main():
    rules=bills()
    print('weights and threshold',rules)
    out=io.StringIO()
    writer=csv.writer(out,lineterminator='\n')
    writer.writerow(['e13','e14','e15','e16','s13','s14','s15','s16','named','A_margin','B_margin','C_margin'])
    old=json.loads(Path('results/ten-coverage.json').read_text())
    def margins(h):
        return [sum(a*b for a,b in zip(c,h))-t for c,t in rules]
    print('e previous removed_A removed_B removed_C remaining')
    cases=[]
    for case in old['cases']:
        e=case['e']
        count=[0]*4
        named=0
        profiles=[]
        for h,s,_,_,cap,ways in case['profiles']:
            m=margins(h)
            if cap>=0:
                j=next((i for i,v in enumerate(m) if v<0),3)
                count[j]+=1
                if j<3:writer.writerow([*h,*s,ways,*m])
                else:named+=ways
            profiles.append([h,s,cap,m,cap>=0 and min(m)>=0,ways])
        print(e,case['remaining'],*count)
        assert sum(count)==case['remaining']
        cases.append(dict(e=e,previous=case['remaining'],removed=count[:3],remaining=count[3],
                          named_left=named,profiles=profiles))
    assert sum(c['previous'] for c in cases)==2069
    print('remaining',sum(c['remaining'] for c in cases))
    left={(tuple(h),tuple(s)) for h,s,c,m,ok,n in cases[10]['profiles'] if ok}
    direct=[]
    for a,b,c in product(range(11),repeat=3):
        h=a,b,c,10-a-b-c
        if min(h)<0 or min(margins(h))<0:continue
        for x,y in product(range(9),repeat=2):
            z=12-3*(a+x)-2*(b+y)-c
            s=x,y,z,8-x-y-z
            if min(s)>=0:direct.append((h,s))
    assert left==set(direct) and len(left)==len(direct)==20
    print('PASS direct e=10 enumeration',len(left),'pairs',len({h for h,s in left}),'exceptional histograms')
    assert all(h[0]==0 and h[2]>0 and h[3]>0 for h,s in left)
    print('PASS all mixed, no exceptional degree 13')
    save('excluded.csv',out.getvalue())
    save('coverage.json',json.dumps(dict(degrees=[13,14,15,16],rules=rules,
        fields=['exceptional','split','previous_cap','margins','remaining','named_count'],cases=cases),
        separators=(',',':'))+'\n')
    out=io.StringIO()
    writer=csv.writer(out,lineterminator='\n')
    writer.writerow(['e13','e14','e15','e16','s13','s14','s15','s16'])
    writer.writerows(h+s for h,s in direct)
    save('ten.csv',out.getvalue())

if __name__=='__main__':main()
