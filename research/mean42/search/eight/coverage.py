"""Exact losses, profile coverage and named counts, independently of the fitter."""
from collections import Counter
import csv
import io
from itertools import product
import json
from math import factorial, prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('enable assertions')


def inventory():
    # Start from degree counts on both classes. Compute all legal deficits
    # before looking at the coverage record from the previous proof.
    choices = {}
    for a,b,c in product(range(5),range(7),range(13)):
        deficit = 3*a+2*b+c
        if deficit<=12:
            for d in range(19-a-b-c):
                choices.setdefault((a+b+c+d,deficit),[]).append((a,b,c,d))
    return choices


def save(path,text):
    if '--write' in sys.argv:
        path.write_text(text)
    assert path.read_text()==text


def check():
    source = json.loads(Path('results/seven-coverage.json').read_text())
    costs = tuple(1240*(d-14)+d*t for d,t in enumerate((422,303,200,110),13))
    assert costs==(4246,4242,4240,4240)
    print('exception losses',costs,'target',1240*(276-14*18),'gap',29760-7*max(costs))
    choices = inventory()
    detail = []
    focus = io.StringIO()
    table = csv.writer(focus,lineterminator='\n')
    table.writerow(['e13','e14','e15','e16','s13','s14','s15','s16','named_count',
                    'previous_full_limit','loss_sum','shortfall_at_zero','full_limit'])
    report = Counter()
    for e,case in enumerate(source['cases']):
        assert case['e']==e
        previous = {(tuple(a),tuple(b)):cap for a,b,cap in case['profiles']}
        rows = []
        named = remaining = improved = tightened = removed = 0
        for deficit in range(13):
            for h in choices.get((e,deficit),[]):
                for s in choices.get((18-e,12-deficit),[]):
                    old = previous.pop((h,s))
                    ways = factorial(18)//prod(map(factorial,h+s))
                    loss = sum(x*y for x,y in zip(h,costs))
                    limit = (loss-29760)//440
                    assert 29760+440*limit<=loss<29760+440*(limit+1)
                    cap = min(old,limit)
                    named += ways
                    if old>=0:
                        improved += cap<old
                        tightened += 0<=cap<old
                        if e==7:
                            table.writerow([*h,*s,ways,old,loss,29760-loss,cap])
                            report[h] += 1
                            assert cap<0
                    if cap>=0:
                        remaining += ways
                    elif old>=0:
                        removed += ways
                    rows.append([h,s,old,loss,cap,ways])
        assert not previous and len(rows)==len(case['profiles'])
        left = sum(r[4]>=0 for r in rows)
        assert (e>=8)==bool(left)
        if e==8:
            assert max(r[4] for r in rows)==9
        detail.append(dict(e=e,profiles=rows,old_remaining=case['remaining'],remaining=left,
                           tightened_among_remaining=tightened,named=named,named_left=remaining,
                           named_removed=removed))
        print(e,len(rows),case['remaining'],left,tightened,remaining)
        assert improved==case['remaining']-left+tightened
    assert len(report)==19 and sum(report.values())==199
    assert sum(len(c['profiles']) for c in detail)==4529
    assert sum(c['remaining'] for c in detail)==2814
    print('At seven exceptions, degree histograms, old profile counts and new shortfalls')
    for h,count in sorted(report.items()):
        print(h,count,29760-sum(x*y for x,y in zip(h,costs)))
    print('PASS seven exceptions',sum(report.values()),'excluded, including',
          sum(report.values())-report[0,0,0,7],'with at least one degree below 16')
    print('Seven labels removed',detail[7]['named_removed'])
    print('PASS all counts 4529 profiles, 2814 remaining, named left',sum(c['named_left'] for c in detail))
    print('Tighter full-row caps among remaining',sum(c['tightened_among_remaining'] for c in detail))
    save(Path('results/eight-seven.csv'),focus.getvalue())
    save(Path('results/eight-coverage.json'),json.dumps(dict(
        degrees=[13,14,15,16],losses=costs,
        fields=['exceptional','split','previous_full_limit','loss_sum','full_limit','named_count'],
        negative_limit='excluded',cases=detail),separators=(',',':'))+'\n')


if __name__=='__main__':
    check()
