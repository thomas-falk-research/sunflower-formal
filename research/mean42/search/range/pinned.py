"""Label all 20 remaining pairs at ten. Solver runs are optional."""
import sys
import csv
import hashlib
import json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'nine'))
from check_named10 import verify

def cases():
    with Path('results/range-ten.csv').open() as f:
        header,*rows=csv.reader(f)
    assert len(rows)==20 and len(header)==8
    for row in rows:
        counts=list(map(int,row))
        assert len(counts)==8 and sum(counts[:4])==10 and sum(counts[4:])==8
        yield [13+j%4 for j,c in enumerate(counts) for _ in range(c)]

def process(index,degrees):
    seconds,seed=60,4400+index
    run='--write' in sys.argv or '--search' in sys.argv
    path=Path('results')/(('rerun-' if '--search' in sys.argv else '')+f'range-{index:02d}.json')
    if run or '--models' in sys.argv:
        from ten_search import Tall
        p=Tall(18,69,(13,16),10,2899)
        p.install(True)
        for x,d in enumerate(degrees):
            p.m.add(p.val[x,]==d)
            p.m.add(p.bad[x]==int(x<10))
        assert not p.m.validate()
        digest=hashlib.sha256(str(p.m.proto).encode()).hexdigest()
        if run:
            doc,solution=p.run(seconds,5,seed=seed)
            doc.update(exceptional_histogram=None,saturated_search=False,mixed=True,ordered_degrees=degrees)
            path.write_text(json.dumps(doc,indent=1)+'\n')
            if solution:print('SURVIVOR REQUIRES REVIEW',solution,flush=True)
    doc=json.loads(path.read_text())
    assert doc['ordered_degrees']==degrees
    if run or '--models' in sys.argv:assert digest==doc['model_sha256']
    print(index,flush=True)
    verify(doc,10,True,seconds,seed)
    for it in doc['iterations']:
        if 'rows' in it:
            assert it['proposed']==list(range(10))
            assert [sum((a>>x)&1 for a in it['rows']) for x in range(18)]==degrees
    return doc['status']

if __name__=='__main__':
    from collections import Counter
    print('status counts',dict(Counter(process(i,d) for i,d in enumerate(cases()))))
