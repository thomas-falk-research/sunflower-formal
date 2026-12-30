"""Try again after rejecting fixed projections. Cuts here are exploratory."""
import re
from incidence import *
from itertools import permutations
from collections import Counter
from functools import cache
from columns import uncovered, solve
def graphs():
    for row in re.findall(r'\[([0-9;]+)\]%N',(HERE/'../small/PairTypes.v').read_text()):
        yield tuple(map(int,row.split(';')))

def projections():
    # Assign some of the graph vertices to visible points, retaining
    # multiplicities, including the empty projected edge.
    out=set()
    for G in graphs():
        V=list(atoms(union(G)))
        for r in range(len(V)+1):
            for perm in permutations(V,r):
                out.add(tuple(sorted(sum(1<<i for i,a in enumerate(perm) if e&a) for e in G)))
    return out
SIG=projections()
def failed_types(T):
    for p,q in combinations(atoms(union(T)),2):
        group=tuple(sorted(t for t in T if t&(p|q)==p|q))
        if not group:continue
        pts=list(atoms(union(group)^(p|q)))
        if len(pts)>6 or tuple(sorted(sum(1<<i for i,a in enumerate(pts) if t&a) for t in group)) not in SIG:
            yield group
def retry(w):
    f=seed(w)
    T=extend(f)
    m=cp_model.CpModel()
    x={t:m.new_int_var(0,capacity(t),'') for t in T}
    for row,b in limits(f,T):m.add(sum(x[t] for t in row)<=b)
    m.add(sum(x.values())==64)
    @cache
    def has(t,k):
        z=m.new_bool_var('')
        m.add(x[t]>=k).only_enforce_if(z)
        m.add(x[t]<k).only_enforce_if(~z)
        return z
    @cache
    def hostile(a):
        return [b for b in T if b!=a and any(sunflower(a,b,r) for r in f)]
    def remove(G):
        z=Counter(G)-Counter(f)
        assert z
        m.add_bool_or([~has(t,k) for t,k in z.items()])
    charged=set()
    for step in range(8):
        s=cp_model.CpSolver()
        s.parameters.num_search_workers=1
        s.parameters.random_seed=69
        s.parameters.linearization_level=2
        s.parameters.symmetry_level=0
        s.parameters.max_deterministic_time=1
        status=s.solve(m)
        rec=dict(name=''.join(map(str,w)),step=step,status=s.status_name(status))
        if status not in [cp_model.OPTIMAL,cp_model.FEASIBLE]:
            yield rec
            break
        extra=[t for t in T for _ in range(s.value(x[t]))]
        A=f+tuple(extra)
        rec['extra']=extra
        failed=list(failed_types(A))
        for g in failed:remove(g)
        rec['types']=len(failed)
        loads=0
        for a in sorted(set(extra)-charged):
            nb=hostile(a)
            if not nb:continue
            charged.add(a)
            for b in ([0] if a.bit_count()==4 else list(atoms(union(f)))):
                t=[z for z in nb if not b or z&b]
                if not t:continue
                y=6*(4-a.bit_count())
                loads+=sum(s.value(x[z]) for z in t)>y
                m.add(sum(x[z] for z in t)<=y).only_enforce_if(has(a,1))
        rec['loads']=loads
        # If at most one exterior part is nonempty, an uncovered
        # triple can never gain a point appearing exactly twice.
        triples=set()
        for i,j,k in uncovered(extra):
            v=extra[i],extra[j],extra[k]
            if sum(e.bit_count()==4 for e in v)>=2:triples.add(v)
        for g in sorted(triples):remove(g)
        rec['triples']=len(triples)
        if not (failed or loads or triples):
            rec['columns']=solve(A,limit=0.4)
            if rec['columns']['status']=='INFEASIBLE':remove(A)
            else:
                yield rec
                break
        yield rec
if __name__=='__main__':
    for w in choices():
        for rec in retry(w):
            print(json.dumps(rec,separators=(',',':')),flush=True)
