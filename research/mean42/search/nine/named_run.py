"""Optional 3,060-row separation with the new inequality and local tables."""
import sys
import hashlib
from itertools import product
import json
from pathlib import Path
from verify_runs import runs, review
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'eight'))
from labelled import Extended, members
from shapes16 import canonical, FOUND

class FiveModel(Extended):
    def install(self, mixed):
        super().install(mixed)
        h = [sum(self.conjunction([v,self.one[x,][d]]) for x,v in enumerate(self.bad))
             for d in range(13,17)]
        full = sum(self.conjunction([v]+[self.bad[x] for x in members(a)])
                   for a,v in self.row.items())
        self.m.add(sum(h)==sum(self.bad))
        self.m.add(4992+48*full <= sum(a*b for a,b in zip(h,[611,602,613,608])))
        self.m.add(4992+48*full <= 613*sum(self.bad))
        assert not self.m.validate()

    def separate(self, rows, proposed):
        cuts=super().separate(rows,proposed)
        def idx(*ys):
            return tuple(sorted(ys))
        for x in proposed:
            star=[a for a in rows if a>>x&1]
            if len(star)!=16:
                continue
            for a in star:
                other=members(a^(1<<x))
                forced=[next((s for s in star if s&a==a^(1<<y)),0) for y in other]
                labels=tuple(s & ~a for s in forced)
                hits=tuple(sum(s&a==(1<<x)+(1<<y) for s in star) for y in other)
                def possible(u):
                    q,z=canonical(labels,u)
                    return (z,q) in FOUND
                if possible(hits):
                    continue
                guards=[self.bad[x],self.one[x,][16],self.row[a]]
                # Absence is a unit triple multiplicity, presence names the row.
                for y,s in zip(other,forced):
                    guards.append(self.row[s] if s else self.one[tuple(members(a^(1<<y)))][1])
                allowed=[u for u in product(range(4),repeat=3) if possible(u)]
                if not allowed:
                    self.m.add_bool_or([~g for g in guards])
                else:
                    variables=[]
                    for y in other:
                        cell=self.m.new_int_var(0,3,f'cell {a} {x} {y}')
                        size=1+self.val[idx(x,y)]-sum(self.val[idx(x,y,z)] for z in other if y!=z)
                        self.m.add(cell==size).only_enforce_if(guards)
                        variables.append(cell)
                    self.m.add_allowed_assignments(variables,allowed).only_enforce_if(guards)
                cuts['five']=cuts.get('five',0)+1
        assert not self.m.validate()
        return cuts

def run(tag,e,mixed,seconds,seed):
    p=FiveModel(18,69,(13,16),e,2899)
    p.install(mixed)
    digest=hashlib.sha256(str(p.m.proto).encode()).hexdigest()
    search='--search' in sys.argv or '--write' in sys.argv
    path=Path('results')/(('rerun-' if '--search' in sys.argv else '')+'nine-'+tag+'.json')
    if search:
        doc,sol=p.run(seconds,5,seed=seed)
        doc.update(exceptional_histogram=None,saturated_search=False,mixed=mixed)
        path.write_text(json.dumps(doc,indent=1)+'\n')
        if sol:
            print('SURVIVOR REQUIRES REVIEW',sol)
    doc=json.loads(path.read_text())
    assert digest==doc['model_sha256']
    review(doc,e,mixed,seconds,seed)

if __name__=='__main__':
    for fixture in runs:
        print(fixture[0],flush=True)
        run(*fixture)
