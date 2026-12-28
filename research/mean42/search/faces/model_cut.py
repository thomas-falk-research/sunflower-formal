"""Optional CP-SAT searches. Use --search to regenerate, otherwise replay."""
from itertools import combinations
from pathlib import Path
import hashlib
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'named'))
from model import Problem
from family import mask, members
from saturated import triangles
from check_cuts import replay, cases

if not __debug__:
    raise RuntimeError('enable assertions')


def partition(g):
    """Find a bipartite five-edge subset by graph colouring."""
    for five in combinations(g,5):
        sides = {}
        adj = {}
        for edge in five:
            i,j = members(edge)
            adj.setdefault(i, []).append(j)
            adj.setdefault(j, []).append(i)
        for i in adj:
            if i in sides:
                continue
            sides[i] = 1
            pending = [i]
            while pending:
                y = pending.pop()
                for z in adj[y]:
                    if z not in sides:
                        sides[z] = 1-sides[y]
                        pending.append(z)
        if all(sides[i]!=sides[j] for i in adj for j in adj[i]):
            return mask(i for i in sides if sides[i])
    return None


class Strengthened(Problem):
    def graph_cuts(self, rows):
        count = 0
        chosen = set(rows)
        for x,y in combinations(range(self.n),2):
            pair = mask((x,y))
            g = [a ^ pair for a in self.index[x,y] if a in chosen]
            side = partition(g)
            if side is not None:
                self.m.add(sum(self.row[a] for a in self.index[x,y]
                               if (a & side).bit_count()==1)<=4)
                count += 1
        return count

    def separate(self, rows, proposed):
        cuts = super().separate(rows,proposed)
        n = self.graph_cuts(rows)
        if n:
            cuts['bipartite'] = n
        return cuts

    def conjunction(self, inputs):
        z = self.m.new_bool_var('')
        self.m.add_bool_and(inputs).only_enforce_if(z)
        self.m.add(sum(inputs) <= len(inputs)-1+z)
        return z

    def budget(self, hist):
        assert self.fixture[:3]==(18,69,(13,16))
        h = {d:sum(self.conjunction([b,self.one[x,][d]]) for x,b in enumerate(self.bad))
             for d in range(13,17)}
        if hist:
            for d,c in enumerate(hist,13):
                self.m.add(h[d]==c)
        full = sum(self.conjunction([v]+[self.bad[x] for x in members(a)]) for a,v in self.row.items())
        deficit = sum((16-d)*h[d] for d in h)
        self.m.add(36+full <= 7*sum(self.bad))
        self.m.add(1440+69*deficit+36*full <= 264*sum(self.bad)+25*h[13])

        if self.use_peak:
            for loss in [(4080,2100,2850,2448),(7200,4200,2040,2448),(7200,5040,5100,2416)]:
                self.m.add(14400+304*full<=sum(loss[d-13]*h[d] for d in h))
            six = self.m.new_bool_var('exactly_six')
            self.m.add(sum(self.bad)==6).only_enforce_if(six)
            self.m.add(sum(self.bad)!=6).only_enforce_if(~six)
            self.m.add(h[16]==6).only_enforce_if(six)
            self.m.add(full==0).only_enforce_if(six)


def build(e,hist,use_peak=False):
    p = Strengthened(18,69,(13,16),e,2899)
    triangles(p)
    p.use_peak = use_peak
    p.budget(hist)
    assert not p.m.validate()
    return p


def trial(tag,e,hist,fresh):
    extra = tag.startswith("rigid")
    p = build(e,hist,extra)
    path = Path('results/face-'+tag+'.json')
    digest = hashlib.sha256(str(p.m.proto).encode()).hexdigest()
    if fresh and ('--peak-only' not in sys.argv or extra):
        doc,solution = p.run(180 if extra else 80,4)
        doc['exceptional_histogram'] = hist
        path.write_text(json.dumps(doc,indent=1)+'\n')
        if solution:
            print('SURVIVOR REQUIRES REVIEW',tag,solution)
    doc = json.loads(path.read_text())
    assert digest==doc['model_sha256']
    replay(doc,e,hist,extra)


if __name__=='__main__':
    for tag,e,hist in cases:
        print(tag,flush=True)
        trial(tag,e,hist,'--search' in sys.argv)
