"""Replay the profile split on the same labelled selectors with graph_score."""
from pathlib import Path
import hashlib, json, resource, sys, time
from labelled import GraphModel, cp, ortools
from graphs import HERE, profiles

def run(path):
    start=time.monotonic()
    p=GraphModel(18,69,(13,16),11,2899,named=tuple(range(11)))
    p.install(band=True)
    m=p.m
    digest=lambda: hashlib.sha256(str(m.proto).encode()).hexdigest()
    before=digest()
    w=json.loads((HERE/'stamp.json').read_text())['weights']
    assert w==[2341,2340,2346,2340]
    m.add(sum(w[d-13]*p.one[x,][d] for x in range(11) for d in range(13,17))>=25992)
    after=digest()
    with path.open('x') as f:
        def emit(**record):
            print(json.dumps(record,separators=(',',':')),file=f,flush=True)
        emit(base=before,model=after,python=sys.version.split()[0],ortools=ortools.__version__,
             workers=1,seed=4269,seconds=25,floor=2899)
        for j,h in enumerate(profiles()):
            q=m.clone()
            degrees=[13+i%4 for i,k in enumerate(h) for _ in range(k)]
            for x,d in enumerate(degrees):
                q.add(p.one[x,][d]==1)
            solver=cp.CpSolver()
            solver.parameters.num_workers=1
            solver.parameters.random_seed=4269
            solver.parameters.max_time_in_seconds=25
            status=solver.solve(q)
            emit(case=j,profile=h,status=solver.status_name(status),wall=round(solver.wall_time,4),
                 branches=solver.num_branches,conflicts=solver.num_conflicts,
                 deterministic=solver.response_proto.deterministic_time)
            assert status==cp.INFEASIBLE
        emit(total_seconds=round(time.monotonic()-start,3),maxrss_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':
    run(Path(sys.argv[1]))
