"""Check raw run accounting and the independently computed arithmetic cuts."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json,csv
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'results'

def audit(path,cut,profiles):
    head,*rows,end=map(json.loads,path.read_text().splitlines())
    assert head['workers']==1 and head['seed']==4269 and head['seconds']==25 and head['floor']==2899
    assert len(head['model'])==64 and len(rows)==len(profiles)==121
    assert end['total_seconds']>0 and end['maxrss_KiB']>0
    if not cut:
        assert head['variables']==16909 and head['constraints']==8023 and len(head['inputs'])==8
        for name,digest in head['inputs'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest()==digest
    counts=Counter()
    for i,(r,h) in enumerate(zip(rows,profiles)):
        assert r['case']==i and tuple(r['profile'])==h
        assert sum(h[:4])==11 and sum(h[4:])==7
        assert sum(k*(13+j%4) for j,k in enumerate(h))==276
        assert sum(x*y for x,y in zip(h,(2341,2340,2346,2340)))<25992
        if cut:
            assert r['status']=='INFEASIBLE'
            info=r
        else:
            assert r['status']=='RELAXATION_UNKNOWN'
            info,=r['steps']
            assert info['status']=='UNKNOWN'
        assert info['wall']>0 and info['deterministic']>=0 and min(info['conflicts'],info['branches'])>=0
        counts[r['status']]+=1
    print(path.name,sorted(counts.items()),end)
    return head

def main():
    with (OUT/'graph-excluded.csv').open() as f:
        profiles=[tuple(map(int,r[:8])) for r in list(csv.reader(f))[1:]]
    raw=audit(OUT/'graph-probes.jsonl',False,profiles)
    cut=audit(OUT/'graph-cuts.jsonl',True,profiles)
    assert cut['base']==raw['model']!=cut['model']
    print('PASS matching base models, complete named profile coverage and input hashes')
if __name__=='__main__':main()
