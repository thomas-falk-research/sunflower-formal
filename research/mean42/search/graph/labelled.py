"""Shared completion types on the original labelled four-set selectors."""
from graphs import HERE, ROOT, TYPES, NAMES, ID, profiles, spectra, transform
import sys, hashlib, resource, time, json
from pathlib import Path
from itertools import combinations
sys.path.insert(0,str(HERE.parent/'named'))
from model import Problem, cp, ortools
from family import snapshot, mask
from audit import audit

def chart(m, names, q, rows):
    """Choose one rooted edge of the graph, or the empty code.
    Every injection back to the named support acts on all edges together.
    """
    n = len(names)
    assert n >= 6
    def var(k):
        return m.new_int_var(0,k-1,'')
    t, orbit = var(len(TYPES)), var(len(NAMES))
    labels = [var(n) for _ in range(6)]
    m.add_all_different(labels)
    m.add(labels[0] < labels[1])
    slots = [var(6) for _ in range(12)]
    live = [m.new_bool_var('') for _ in range(6)]
    table = []
    for j,g in enumerate(TYPES):
        table.append([j, ID[j], len(g)] + [v for i in range(6) for v in
                     (g[i] if i < len(g) else (0,0))] + [int(i<len(g)) for i in range(6)])
    m.add_allowed_assignments([t,orbit,q]+slots+live,table)
    grid = [rows[frozenset((a,b))] if a!=b else 0 for a in names for b in names]
    for k,on in enumerate(live):
        a,b,index = var(n),var(n),var(n*n)
        m.add_element(slots[2*k],labels,a)
        m.add_element(slots[2*k+1],labels,b)
        m.add(index == n*a+b)
        m.add_element(index,grid,on)
    return t, orbit, labels

class GraphModel(Problem):
    def install(self, band=False):
        self.charts = {}
        m = self.m
        counts = [[] for _ in range(self.n)]
        for i,j in combinations(range(self.n),2):
            names = tuple(k for k in range(self.n) if k not in (i,j))
            rows = {frozenset(p):self.row[mask((i,j)+p)] for p in combinations(names,2)}
            t,orbit,labels = chart(m,names,self.val[i,j],rows)
            self.charts[i,j] = (t,orbit,names,labels)
            if band:
                flags = [m.new_bool_var('') for _ in NAMES]
                m.add_exactly_one(flags)
                m.add(orbit == sum(i*b for i,b in enumerate(flags)))
                for x in (i,j):
                    counts[x].append(flags)
        if band:
            assert self.n==18 and self.fixture[2]==(13,16)
            data = spectra()
            for x,b in enumerate(self.bad):
                hist = [m.new_int_var(0,17,'') for _ in NAMES]
                for a,col in zip(hist,zip(*counts[x])):
                    m.add(a == sum(col))
                for d,allowed in data.items():
                    m.add_allowed_assignments(hist,allowed).only_enforce_if([b,self.one[x,][d]])
        assert not m.validate()

    def readback(self,s):
        rows = tuple(a for a,v in self.row.items() if s.value(v))
        proposed = tuple(i for i,b in enumerate(self.bad) if s.value(b))
        r = snapshot(rows,self.n)
        assert s.value(self.meet)==r['M']
        for p,v in self.val.items():
            j = r['d'][p[0]] if len(p)==1 else r['q' if len(p)==2 else 'r'][p]
            assert s.value(v)==j and s.value(self.one[p][j])
        for (x,j),v in self.hist.items():
            assert s.value(v)==len(r['hist'][x][j])
        for (i,j),(t,o,names,labels) in self.charts.items():
            assignment = [names[s.value(v)] for v in labels]
            g = transform(s.value(t),assignment)
            actual = {frozenset(k for k in names if a>>k&1) for a in rows if a>>i&1 and a>>j&1}
            assert g==actual and ID[s.value(t)]==s.value(o)
        defects = audit(rows,self.n,r,self.fixture[4],allow_flowers=True)
        cuts = self.separate(rows,proposed)
        assert defects == sum(n for k,n in cuts.items() if k.startswith('core'))
        return dict(rows=rows,proposed=proposed,M=r['M'],actual=r['exceptional'],cuts=cuts)

    def probe(self,seconds,seed):
        start = time.monotonic()
        steps = []
        while True:
            s = cp.CpSolver()
            s.parameters.num_workers = 1
            s.parameters.random_seed = seed
            remaining = seconds-(time.monotonic()-start)
            if remaining<=0:
                return 'LIMIT',steps
            s.parameters.max_time_in_seconds = remaining
            status = s.solve(self.m)
            assert status != cp.MODEL_INVALID
            step = dict(status=s.status_name(status),branches=s.num_branches,conflicts=s.num_conflicts,
                        wall=round(s.wall_time,4),deterministic=s.response_proto.deterministic_time)
            steps.append(step)
            if status not in (cp.OPTIMAL,cp.FEASIBLE):
                return 'RELAXATION_'+step['status'],steps
            step.update(self.readback(s))
            if not step['cuts']:
                return 'WITNESS',steps

def experiment(path,seconds=25):
    start = time.monotonic()
    p = GraphModel(18,69,(13,16),11,2899,named=tuple(range(11)))
    p.install(band=True)
    m = p.m
    def sha(data):
        return hashlib.sha256(data).hexdigest()
    sources = [Path(__file__),HERE/'graphs.py',HERE.parent/'small/PairTypes.v',HERE.parent/'zero/RepData.v',
               ROOT/'results/short-remaining.csv']+[HERE.parent/'named'/(s+'.py') for s in ('model','family','audit')]
    seed = 4269
    with path.open('x') as f:
        def emit(**record):
            print(json.dumps(record,separators=(',',':')),file=f,flush=True)
        emit(inputs={str(q.resolve().relative_to(ROOT)):sha(q.read_bytes()) for q in sources},
             model=sha(str(m.proto).encode()),variables=len(m.proto.variables),constraints=len(m.proto.constraints),
             python=sys.version.split()[0],ortools=ortools.__version__,seed=seed,seconds=seconds,workers=1,floor=2899)
        for i,h in enumerate(profiles()):
            m.clear_assumptions()
            degs = [13+j%4 for j,count in enumerate(h) for _ in range(count)]
            m.add_assumptions([p.one[x,][d] for x,d in enumerate(degs)])
            status,steps = p.probe(seconds,seed)
            emit(case=i,profile=h,status=status,steps=steps)
            print(i,h,status,flush=True)
            if status=='WITNESS':
                return
        emit(total_seconds=round(time.monotonic()-start,3),maxrss_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

if __name__=='__main__':
    experiment(Path(sys.argv[1]))
