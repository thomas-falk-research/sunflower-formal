"""Cross the previous exact profile ledger with the new necessary condition."""
from math import factorial, prod
from graphs import CASES, HERE, ROOT
import csv, io, json, sys

def save(name,text):
    p=ROOT/'results'/('graph-'+name+'.csv')
    if '--write' in sys.argv:
        p.write_text(text)
    assert p.read_text()==text

def main():
    rates=json.loads((HERE/'stamp.json').read_text())
    prior=json.loads((ROOT/'results/short-coverage.json').read_text())
    w=rates['weights']
    lower=24*rates['unit']+36*rates['offset']
    assert lower==25992 and w==[2341,2340,2346,2340]
    with CASES.open() as f:
        cols,*lines=csv.reader(f)
    old=[tuple(map(int,row)) for row in lines]
    assert len(old)==len(set(old))==1356
    named={tuple(h+s):n for case in prior['cases'] for h,s,n,_,_,ok in case['profiles'] if ok}
    assert list(named)==old
    other=json.loads((HERE/'low.json').read_text())
    v=other['weights']
    extra=24*other['unit']+36*other['offset']
    assert extra==28584 and v==[1388,2788,2399,2388]
    out,remain=io.StringIO(),io.StringIO()
    low=io.StringIO()
    additional=csv.writer(low,lineterminator='\n')
    excluded,remaining=csv.writer(out,lineterminator='\n'),csv.writer(remain,lineterminator='\n')
    excluded.writerow(cols+['named','score','shortfall'])
    additional.writerow(cols+['named','score','shortfall'])
    remaining.writerow(cols)
    print('uniform lower',lower,'maximum at eleven',11*max(w),'gap',lower-11*max(w))
    print('e previous excluded remaining named_excluded named_remaining')
    for e in range(11,19):
        rows=[r for r in old if sum(r[:4])==e]
        amounts=[0,0]
        counts=[0,0]
        gaps=[]
        for h in rows:
            assert sum(h)==18 and sum((13+j%4)*x for j,x in enumerate(h))==276
            assert min(h)>=0 and named[h]==factorial(18)//prod(map(factorial,h))
            score=sum(a*b for a,b in zip(h,w))
            other_score=sum(a*b for a,b in zip(h,v))
            keep=score>=lower and other_score>=extra
            assert (score>=lower)==(e>11)
            amounts[keep]+=named[h]
            counts[keep]+=1
            if keep:
                remaining.writerow(h)
            elif score>=lower:
                additional.writerow([*h,named[h],other_score,extra-other_score])
            else:
                assert other_score<extra
                gaps.append(lower-score)
                excluded.writerow([*h,named[h],score,lower-score])
        print(e,len(rows),*counts,*amounts)
        if e==11:
            hist=set(r[:4] for r in rows)
            assert len(hist)==45 and len(gaps)==121 and all(a[2] and a[3] for a in hist)
            print('eleven histograms',len(hist),'shortfalls',min(gaps),max(gaps))
    save('excluded',out.getvalue())
    save('low-excluded',low.getvalue())
    assert len(low.getvalue().splitlines())==107
    save('remaining',remain.getvalue())
    assert len(remain.getvalue().splitlines())==1130
    print('remaining',1129)
if __name__=='__main__':main()
