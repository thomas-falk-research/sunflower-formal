"""Optional labelled threshold probes using the whole-star budget.
The additional neighbourhood cuts are proved separately in NamedDegrees
and Neighbours16. They are independent of the loss bound used here."""
from pathlib import Path
import sys
import json
import hashlib
from check_named10 import fixtures,verify
from named_run import FiveModel,members

class Tall(FiveModel):
    def install(self,mixed):
        super().install(mixed)
        h=[sum(self.conjunction([v,self.one[x,][d]]) for x,v in enumerate(self.bad))
           for d in range(13,17)]
        full=sum(self.conjunction([v]+[self.bad[x] for x in members(a)]) for a,v in self.row.items())
        self.m.add(sum(h)==sum(self.bad))
        self.m.add(12288+64*full<=sum(a*b for a,b in zip(h,[1334,1344,1360,1344])))
        self.m.add(12288+64*full<=1360*sum(self.bad))
        hist=set()
        for line in Path('results/nine-numeric15.txt').read_text().splitlines():
            if not line.startswith('L '):continue
            K=list(map(int,line.split()[1:]))
            assert max(K)<2**17
            q=[sum(a>>j&1 for a in K) for j in range(17)]
            hist.add(tuple(q.count(i) for i in range(7)))
        assert len(hist)==6
        for x,v in enumerate(self.bad):
            self.m.add_allowed_assignments([self.hist[x,i] for i in range(7)],sorted(hist)
                ).only_enforce_if([v,self.one[x,][15]])
            # In every one of the five patterns, positive pair degree is
            # 1 + its pair count + the two other replacement indicators.
            self.m.add(self.hist[x,3]==0).only_enforce_if([v,self.one[x,][16]])
        assert not self.m.validate()

def run(name,e,mixed,seconds,seed):
    p=Tall(18,69,(13,16),e,2899)
    p.install(mixed)
    digest=hashlib.sha256(str(p.m.proto).encode()).hexdigest()
    path=Path('results')/(('rerun-' if '--search' in sys.argv else '')+'ten-'+name+'.json')
    if '--search' in sys.argv or '--write' in sys.argv:
        doc,sol=p.run(seconds,5,seed=seed)
        doc.update(exceptional_histogram=None,saturated_search=False,mixed=mixed)
        path.write_text(json.dumps(doc,indent=1)+'\n')
        if sol:
            print('SURVIVOR REQUIRES REVIEW',sol)
    doc=json.loads(path.read_text())
    assert digest==doc['model_sha256']
    verify(doc,e,mixed,seconds,seed)

if __name__=='__main__':
    for case in fixtures:
        print(case[0],flush=True)
        run(*case)
