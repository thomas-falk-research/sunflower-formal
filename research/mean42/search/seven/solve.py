"""Residual threshold searches. Run with --search, or replay with exact input checks."""
from pathlib import Path
from itertools import combinations
import hashlib
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'faces'))
from model_cut import Strengthened
from saturated import triangles
from family import members
from examine import cases, check

if not __debug__:
    raise RuntimeError('enable assertions')


class Residual(Strengthened):
    def separate(self, rows, proposed):
        cuts = super().separate(rows,proposed)
        # The same named pair and triple variables as in M. In actual
        # exceptional links the disjoint part has size at most eight.
        for R in rows:
            for x in members(R):
                if x not in proposed:
                    continue
                star = [a for a in rows if a >> x & 1]
                if sum(a & R == (1<<x) for a in star)<=8:
                    continue
                y = members(R ^ (1<<x))
                k = sum(self.val[tuple(sorted((x,i)))] for i in y) + 1
                k -= sum(self.val[tuple(sorted((x,i,j)))] for i,j in combinations(y,2))
                self.m.add(k+8>=self.val[x,]).only_enforce_if([self.row[R],self.bad[x]])
                cuts['peak'] = cuts.get('peak',0)+1
        return cuts

    def residual(self):
        self.use_peak = True
        triangles(self)
        self.budget(None)
        self.m.add(sum(self.bad)>=7)
        # Price bound for saturated exceptions. Recover saturation and full
        # rows directly from the labelled bits, independently of earlier cuts.
        all_high = self.conjunction([~self.conjunction([v,~self.one[x,][16]])
                                     for x,v in enumerate(self.bad)])
        full = sum(self.conjunction([v]+[self.bad[x] for x in members(a)]) for a,v in self.row.items())
        self.m.add(24000+496*full<=3984*sum(self.bad)).only_enforce_if(all_high)
        assert not self.m.validate()


def trial(tag,e,saturated,seconds,seed,run):
    p = Residual(18,69,(13,16),e,2899)
    p.residual()
    if saturated:
        for x,v in enumerate(p.bad):
            p.m.add_implication(v,p.one[x,][16])
    assert not p.m.validate()
    path = Path('results')/(('rerun-' if run else '')+'seven-'+tag+'.json')
    digest = hashlib.sha256(str(p.m.proto).encode()).hexdigest()
    if run:
        doc,solution = p.run(seconds,5,seed=seed)
        doc['exceptional_histogram'] = None
        doc['saturated_search'] = saturated
        path.write_text(json.dumps(doc,indent=1)+'\n')
        if solution:
            print('SURVIVOR REQUIRES REVIEW',tag,solution)
    doc = json.loads(path.read_text())
    assert digest==doc['model_sha256']
    check(doc,e,saturated,seconds,seed)


if __name__=='__main__':
    for fixture in cases:
        print(fixture[0],flush=True)
        trial(*fixture,'--search' in sys.argv)
