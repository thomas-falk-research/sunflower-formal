"""Optional labelled threshold runs with the proved budget and local separation."""
import hashlib
import json
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'seven'))
from solve import Residual
from family import members
from review import runs, replay


class Extended(Residual):
    def install(self, mixed):
        self.residual()
        h = {d:sum(self.conjunction([v,self.one[x,][d]]) for x,v in enumerate(self.bad))
             for d in range(13,17)}
        full = sum(self.conjunction([v]+[self.bad[x] for x in members(a)])
                   for a,v in self.row.items())
        self.m.add(29760+440*full <= 4246*h[13]+4242*h[14]+4240*(h[15]+h[16]))
        if mixed:
            self.m.add(sum(h[d] for d in (13,14,15))>=1)
        assert not self.m.validate()

    def separate(self, rows, proposed):
        cuts = super().separate(rows,proposed)
        def sub(*xs):
            return tuple(sorted(xs))
        def add(name, condition, guards):
            self.m.add(condition).only_enforce_if(guards)
            cuts[name] = cuts.get(name,0)+1
        for R in rows:
            pts = members(R)
            z = {x:next((S for S in rows if R^S and R & S==R^(1<<x)),None) for x in pts}
            for x in pts:
                d = sum((S>>x)&1 for S in rows)
                if d<15:
                    continue
                ys = [y for y in pts if y!=x]
                # Count literal exact intersections in the current assignment.
                # Encode the resulting cut using the named q and r variables.
                hits = {a:sum(R&S==(1<<x)+(1<<a) for S in rows) for a in ys}
                p = {a:self.val[sub(x,a)]+1-sum(self.val[sub(x,a,b)] for b in ys if b!=a)
                     for a in ys}
                guards = [self.row[R],self.one[x,][d]]
                for a in ys:
                    if (a in proposed or hits[a]<2 or not z[a] or not z[x]
                        or (z[a]&~R)==(z[x]&~R)):
                        continue
                    trigger = guards+[~self.bad[a],self.row[z[a]],self.row[z[x]]]
                    if d==16:
                        add('extension16',p[a]<=1,trigger)
                    else:
                        for b in ys:
                            if a!=b and b not in proposed:
                                add('extension15',p[a]<=1,trigger+[~self.bad[b]])
                if d==16:
                    for a,b in combinations(ys,2):
                        c, = set(ys)-{a,b}
                        if z[a] and z[b] and not z[c] and hits[a]+hits[b]>5:
                            # Each singleton-cell size is at most three. A sum
                            # above five therefore requires the forbidden twins.
                            add('twins',p[a]+p[b]<=5,guards+[self.row[z[a]],self.row[z[b]],
                                self.one[sub(x,a,b)][1]])
        return cuts


def run(tag,e,mixed,seconds,seed,search):
    p = Extended(18,69,(13,16),e,2899)
    p.install(mixed)
    path = Path('results')/(('rerun-' if search else '')+'eight-'+tag+'.json')
    digest = hashlib.sha256(str(p.m.proto).encode()).hexdigest()
    if search:
        doc,sol = p.run(seconds,5,seed=seed)
        doc.update(exceptional_histogram=None,saturated_search=False,mixed=mixed)
        path.write_text(json.dumps(doc,indent=1)+'\n')
        if sol:
            print('SURVIVOR REQUIRES REVIEW',sol)
    doc = json.loads(path.read_text())
    assert digest==doc['model_sha256']
    replay(doc,e,mixed,seconds,seed)


if __name__=='__main__':
    for fixture in runs:
        print(fixture[0],flush=True)
        run(*fixture,'--search' in sys.argv)
