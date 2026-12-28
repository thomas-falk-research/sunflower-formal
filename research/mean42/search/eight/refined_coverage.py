"""Exact intersection of the three ceilings with the previous 4529 cases."""
from collections import Counter
import csv
import io
import json
from math import factorial, prod
from pathlib import Path
import re
import sys
from refine import RATES, HERE, tables
from replay import check_blocks, check_rows


def loss(u):
    return [(i-1)*u + (i+13)*f for i,f in enumerate(RATES[u][1:5])]


def audit(u):
    b = tables(u)
    shift,*fees,_ = RATES[u]
    print('Unit',u,'debits',fees,'losses',loss(u))
    check_blocks(b,u,shift)
    check_rows(b,tuple(fees))


def store(name,text):
    path = Path('results/refined-'+name)
    if '--write' in sys.argv:
        path.write_text(text)
    assert path.read_text()==text


def main():
    before = json.loads(Path('results/eight-coverage.json').read_text())
    text = (HERE/'Refined.v').read_text()
    for u in RATES:
        assert f'{u}*t+{4*RATES[u][4]}*r<=score '+ ' '.join(map(str,loss(u)))+' h' in text
    listed = text.split('Definition excluded')[1].split('Definition short')[0]
    cert = [tuple(map(int,s.split(','))) for s in re.findall(r'\(([0-9,]+)\)',listed)]
    cases = []
    detail = io.StringIO()
    table = csv.writer(detail,lineterminator='\n')
    table.writerow(['e13','e14','e15','e16','s13','s14','s15','s16','named_count','previous_cap',
                    'shortfall_208','shortfall_358','shortfall_816','new_cap'])
    losses = [loss(u) for u in RATES]
    removed = Counter()
    total = tighter = deleted = named_left = 0
    print('e  previous  removed  remaining  tighter  named_removed')
    for case in before['cases']:
        e = case['e']
        profiles = []
        left = gone = changed = drop = labels = 0
        for h,s,old,sum0,cap,ways in case['profiles']:
            assert sum(h)==e and sum(h+s)==18
            assert sum((a+b)*(i+13) for i,(a,b) in enumerate(zip(h,s)))==276
            assert ways==factorial(18)//prod(map(factorial,h+s))
            assert sum0==sum(x*y for x,y in zip(before['losses'],h))
            assert cap==min(old,(sum0-29760)//440)
            gaps = [24*u-sum(x*y for x,y in zip(h,vec)) for u,vec in zip(RATES,losses)]
            full = min([cap]+[(-g)//(4*RATES[u][4]) for g,u in zip(gaps,RATES)])
            profiles.append([h,s,cap,gaps,full,ways])
            if full>=0:
                left+=1
                changed+=full<cap
                labels+=ways
            elif cap>=0:
                assert max(gaps)>0
                table.writerow([*h,*s,ways,cap,*gaps,full])
                gone+=1
                drop+=ways
                removed[tuple(h)]+=1
        assert left+gone==case['remaining']
        assert len({(tuple(a),tuple(b)) for a,b,*_ in profiles})==len(profiles)
        print(e,case['remaining'],gone,left,changed,drop)
        cases.append(dict(e=e,previous=case['remaining'],removed=gone,remaining=left,
                          tighter=changed,named_removed=drop,named_left=labels,profiles=profiles))
        total+=left
        tighter+=changed
        deleted+=drop
        named_left+=labels
    assert sorted(removed)==cert and len(cert)==22
    assert sum(len(c['profiles']) for c in cases)==4529 and total==2750
    assert cases[8]['removed']==63 and cases[9]['removed']==1 and cases[8]['remaining']==291
    print('PASS Coq list and 22 newly excluded histograms coincide')
    print('Histogram and profile count',sorted(removed.items()))
    print('PASS additional exclusions',sum(removed.values()),'named removed',deleted,
          'remaining',total,'named left',named_left,'full-row cap tightened',tighter)
    store('excluded.csv',detail.getvalue())
    store('coverage.json',json.dumps(dict(degrees=[13,14,15,16],units=list(RATES),
          losses=losses,full_coefficients=[4*t[4] for t in RATES.values()],
          fields=['exceptional','split','previous_cap','shortfalls_at_zero','new_cap','named_count'],
          negative_cap='excluded',cases=cases),separators=(',',':'))+'\n')


if __name__=='__main__':
    if '--rates' in sys.argv:
        for u in RATES:
            audit(u)
    else:
        main()
