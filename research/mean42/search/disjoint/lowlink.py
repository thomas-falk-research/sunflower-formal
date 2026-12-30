"""Search for triple links at peak <=6. This is a diagnostic, not a proof."""
from itertools import combinations
from ortools.sat.python import cp_model
from incidence import sunflower, atoms
import sys,json
graphs={4:[[3,5,6,24],[3,5,10,12],[3,5,10,20],[3,5,24,40]],
        5:[[3,5,6,24,40],[3,5,10,20,24]],
        6:[[3,5,6,24,40,48]]}
def trial(d,n,maxq,edges=(),initial=False):
    # Point at one maximum, order only within interchangeable blocks.
    if not initial and (maxq+d-13)*3*d-maxq*(d-13)*n < d*(2*d-20):
        return dict(d=d,n=n,maxq=maxq,status="moment",edges=edges)
    m=cp_model.CpModel()
    pts=[1<<i for i in range(n)]
    fixed=[1+a+b for block in (pts[1:4],pts[4:7]) for a,b in combinations(block,2)] if maxq==6 else [1+2*v for v in edges]
    masks=[sum(u) for u in combinations(pts,3) if not fixed or 1 not in u or sum(u) in fixed]
    x={u:m.new_bool_var(str(u)) for u in masks}
    for a in fixed:m.add(x[a]==1)
    m.add(sum(x.values())==d)
    deg={a:sum(x[t] for t in masks if a&t) for a in pts}
    m.add(deg[1]==maxq)
    for a in pts:
        m.add(deg[a]>=d-13)
        m.add(deg[a]<=maxq)
    for block in ([pts[1:4],pts[4:7],pts[7:]] if maxq==6 else [pts[max(edges).bit_length()+1:]] if edges else [pts]):
        for a,b in zip(block,block[1:]):m.add(deg[a]>=deg[b])
    if maxq==6:m.add(deg[2]>=deg[16])
    q={}
    for a,b in combinations(pts,2):
        if initial:
            m.add(sum(x[t] for t in masks if a&t and b&t)<=2)
            continue
        q[a+b]=m.new_int_var(0,2,'')
        m.add(sum(x[t] for t in masks if a&t and b&t)==q[a+b])
    # Each used point has at least 2*degree-6 repeated neighbours
    # when its completion graph is on <=6 nonisolated points.
    for a in pts:
        if not initial and maxq>=5:
            repeated=[]
            for b in pts:
                if a==b:continue
                r=m.new_bool_var('')
                m.add(q[a+b]==2).only_enforce_if(r)
                m.add(q[a+b]<=1).only_enforce_if(~r)
                repeated.append(r)
            m.add(sum(repeated)>=2*deg[a]-6)
    for a in masks:
        m.add(sum(x[t] for t in masks if not a&t)<=6).only_enforce_if(x[a])
        if not initial:m.add(sum(deg[b] for b in atoms(a))>=d-7+sum(q[c+e] for c,e in combinations(atoms(a),2))).only_enforce_if(x[a])
        m.add(sum(deg[b] for b in atoms(a))>=2*(d-6)-8).only_enforce_if(x[a])
    # Separate exact forbiddens by their common point or empty core.
    for i,a in enumerate(masks):
        for j in range(i+1,len(masks)):
            b=masks[j]
            if (a&b).bit_count()>1:continue
            for c in masks[j+1:]:
                if sunflower(a,b,c):m.add_bool_or([~x[a],~x[b],~x[c]])
    s=cp_model.CpSolver()
    s.parameters.random_seed=69
    s.parameters.num_search_workers=1
    s.parameters.max_deterministic_time=10
    status=s.solve(m)
    rows=[t for t in masks if s.value(x[t])] if status in (cp_model.FEASIBLE,cp_model.OPTIMAL) else []
    return dict(d=d,n=n,maxq=maxq,status=s.status_name(status),edges=edges,rows=rows,branches=s.num_branches)
if __name__=='__main__':
    initial='--initial' in sys.argv
    for d in (18,17,16):
        for n in range((d+1)//2,min(13 if initial else 3*d,3*d//(d-13))+1):
            for maxq in range((3*d+n-1)//n,7):
                for E in (graphs[maxq] if maxq in (4,5) and not initial else [[]]):
                    out=trial(d,n,maxq,E,initial)
                    if initial:del out['edges']
                    print(json.dumps(out),flush=True)
