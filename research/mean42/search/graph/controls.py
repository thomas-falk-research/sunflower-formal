"""Exact controls for the CP model. Run with OR-Tools installed."""
from labelled import GraphModel, chart, cp, snapshot, transform, combinations
from pathlib import Path
import importlib.util
from graphs import HERE, TYPES, ID
import time,resource

def fixed():
    spec = importlib.util.spec_from_file_location('base',HERE.parent/'named/controls.py')
    base = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(base)
    for name,rows in base.fixtures().items():
        n = max(8,max(rows).bit_length())
        r = snapshot(rows,n)
        p = GraphModel(n,len(rows),(0,len(rows)),fixed=rows,named=r['exceptional'],floor=r['M'])
        p.install()
        status,steps = p.probe(45,4269)
        assert status=='WITNESS' and set(steps[0]['rows'])==set(rows)
        print('PASS',name,n,r['M'],len(p.charts),flush=True)
        if name=='crossed':
            # Choose a real edge and force a nonedge at its place in the
            # graph. Both rows still contribute the original fixed q.
            pair = next(e for e in p.charts if len(r['graph'][e])==2)
            t,orbit,names,labels = p.charts[pair]
            a,b = next((i,j) for i,j in combinations(range(n-2),2)
                       if (1<<names[i])+(1<<names[j]) not in r['graph'][pair])
            p.m.add(labels[0]==a)
            p.m.add(labels[1]==b)
            assert p.probe(45,4269)[0]=='RELAXATION_INFEASIBLE'
            print('REJECT fixed graph with the right q and wrong edge')
    p = GraphModel(12,3,(0,1),fixed=[15,240,3840],named=())
    p.install()
    status,steps = p.probe(45,4269)
    assert status=='RELAXATION_INFEASIBLE' and steps[0]['cuts']=={'core0':1}
    print('REJECT empty-core sunflower by separation')

def six():
    # Every graph on six vertices containing 01 with degree at most two.
    pts = tuple(range(6))
    edges = list(combinations(pts,2))
    m = cp.CpModel()
    flags = {frozenset(e):m.new_bool_var('') for e in edges}
    q = m.new_int_var(0,6,'')
    m.add(q==sum(flags.values()))
    t,o,labels = chart(m,pts,q,flags)
    m.add(labels[0]==0)
    m.add(labels[1]==1)
    s = cp.CpSolver()
    s.parameters.num_workers = 1
    seen = set()
    yes = no = 0
    for k in range(6):
        for H in combinations(edges[1:],k):
            g = {frozenset(e) for e in (edges[0],)+H}
            if any(sum(i in e for e in g)>2 for i in pts):
                continue
            bad = any(len(set.union(set(),*C))==6 for C in combinations(g,3))
            m.clear_assumptions()
            m.add_assumptions([v if e in g else ~v for e,v in flags.items()])
            status = s.solve(m)
            if bad:
                assert status==cp.INFEASIBLE
                no+=1
            else:
                assert status==cp.OPTIMAL and s.value(o)==ID[s.value(t)]
                assert g==transform(s.value(t),[s.value(v) for v in labels])
                seen.add(s.value(t))
                yes+=1
    assert seen==set(range(1,len(TYPES))) and yes==287
    print('PASS rooted graphs',yes,'codes',len(seen),'REJECT disjoint triples',no)

if __name__=='__main__':
    start = time.monotonic()
    six()
    fixed()
    print('seconds',round(time.monotonic()-start,3),'maxrss KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
