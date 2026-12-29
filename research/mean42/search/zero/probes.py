"""Labelled regression tests for the twenty prior timeouts. Coq proves the cut."""
from pathlib import Path
import csv,hashlib,json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'nine'))
from check_named10 import verify

def labelled(index,degrees,prior):
    from ten_search import Tall
    p=Tall(18,69,(13,16),10,2899)
    p.install(True)
    for x,d in enumerate(degrees):
        p.m.add(p.val[x,]==d)
        p.m.add(p.bad[x]==int(x<10))
    digest=lambda:hashlib.sha256(str(p.m.proto).encode()).hexdigest()
    assert digest()==prior['model_sha256']
    h=[sum(p.conjunction([v,p.one[x,][d]]) for x,v in enumerate(p.bad)) for d in range(13,17)]
    p.m.add(43992<=sum(a*b for a,b in zip(h,[3084,4284,4341,4572])))
    assert not p.m.validate()
    return p,digest()

def run():
    out=Path('results/zero-probes.json')
    create='--search' in sys.argv or '--write' in sys.argv
    if '--search' in sys.argv:out=Path('results/rerun-zero-probes.json')
    records=[] if create else json.loads(out.read_text())
    with open('results/range-ten.csv') as f:
        data=list(csv.reader(f))[1:]
    assert len(data)==20
    for i,row in enumerate(data):
        degrees=[13+j%4 for j,c in enumerate(row) for _ in range(int(c))]
        prior=json.loads(Path(f'results/range-{i:02d}.json').read_text())
        assert prior['ordered_degrees']==degrees and prior['status']=='RELAXATION_UNKNOWN'
        if create or '--models' in sys.argv:
            p,digest=labelled(i,degrees,prior)
            if create:
                doc,sol=p.run(60,5,seed=4400+i)
                assert sol is None
                doc.update(exceptional_histogram=None,saturated_search=False,mixed=True,
                           ordered_degrees=degrees,previous=prior['model_sha256'])
                records.append(json.loads(json.dumps(doc)))
            assert digest==records[i]['model_sha256']
        r=records[i]
        assert r['ordered_degrees']==degrees and r['previous']==prior['model_sha256']
        verify(r,10,True,60,4400+i)
        assert r['status']=='RELAXATION_INFEASIBLE' and r['binary_rows']==3060
        assert len(r['iterations'])==1 and r['iterations'][0]['cp']=='INFEASIBLE'
        print(i,r['status'],flush=True)
    assert len(records)==20
    if create:out.write_text(json.dumps(records,indent=1)+'\n')

if __name__=='__main__':run()
