"""Exact exterior-column feasibility for fixed ordered internal traces.

Assign at most one fresh point per unfilled slot. Equal slot labels
constitute a single point column. Distinct columns may have identical
supports. The first-occurrence order of new labels breaks label symmetry.
"""
from itertools import combinations
from functools import cache
from incidence import HERE, cp_model, union, sunflower, capacity
import json
BASE=HERE.parents[1]/'results'

def uncovered(T):
    return [p for p in combinations(range(len(T)),3) if sunflower(*(T[i] for i in p))]

def solve(T,k=4,stable=False,symmetry=True,limit=1):
    m=cp_model.CpModel()
    sizes=[k-a.bit_count() for a in T]
    assert min(sizes)>=0
    top=sum(sizes)
    rows=[]
    hi=-1
    used=0
    for size in sizes:
        row=[]
        for j in range(size):
            x=m.new_int_var(0,top-1,'')
            if j:m.add(row[-1]<x)
            if symmetry:
                # Only the order of columns is fixed. Slots of the same
                # row are sorted, so old labels precede the new ones.
                m.add(x<=hi+1)
                cur=m.new_int_var(0,used,'')
                m.add_max_equality(cur,[hi,x])
                hi=cur
            row.append(x)
            used+=1
        rows.append(row)
    def eq(a,b):
        return indicator(min(a.index,b.index),max(a.index,b.index))
    # Reconstruct variables from their indices in the reification cache.
    @cache
    def indicator(i,j):
        a=m.get_int_var_from_proto_index(i)
        b=m.get_int_var_from_proto_index(j)
        z=m.new_bool_var('')
        m.add(a==b).only_enforce_if(z)
        m.add(a!=b).only_enforce_if(~z)
        return z
    for i,j in combinations(range(len(T)),2):
        if T[i]==T[j]:
            m.add_bool_or([~eq(x,y) for x,y in zip(rows[i],rows[j])])
        if stable and not T[i]&T[j]:
            m.add_bool_or([eq(x,y) for x in rows[i] for y in rows[j]])
    problems=uncovered(T)
    for i,j,l in problems:
        choices=[]
        for a,b,c in [(i,j,l),(j,l,i),(l,i,j)]:
            for x in rows[a]:
                for y in rows[b]:
                    if not rows[c]:
                        choices.append(eq(x,y))
                    else:
                        flag=m.new_bool_var('')
                        m.add_bool_and([eq(x,y)]+[~eq(x,z) for z in rows[c]]).only_enforce_if(flag)
                        choices.append(flag)
        if not choices:
            return dict(status='literal',triple=[i,j,l],uncovered=len(problems))
        m.add_bool_or(choices)
    s=cp_model.CpSolver()
    s.parameters.num_search_workers=1
    s.parameters.random_seed=69
    s.parameters.max_deterministic_time=limit
    t=s.solve(m)
    ans=dict(status=s.status_name(t),uncovered=len(problems),slots=top)
    if t in [cp_model.FEASIBLE,cp_model.OPTIMAL]:
        v=union(T).bit_length()
        out=[u+sum(1<<(v+s.value(x)) for x in row) for u,row in zip(T,rows)]
        assert len(set(out))==len(out) and not uncovered(out)
        assert all(a.bit_count()==k for a in out)
        assert not stable or all(a&b for a,b in combinations(out,2))
        ans['rows']=out
    return ans

def read_jsonl(name):
    return [json.loads(s) for s in (BASE/name).read_text().splitlines()]

def run():
    walks=read_jsonl('disjoint-walks.jsonl')
    for data in json.loads((BASE/'disjoint-prices.json').read_text()):
        f=data['f']
        w=data['name']
        u=union(f)
        v=max((r['rows'] for r in walks if r['tag']==w),key=len)
        control=[r&u for r in v]
        for mode,rows in [('seed',f),('walk',control),('capacity',f+data['primal'][:64])]:
            yield dict(name=w,mode=mode,T=rows,**solve(rows))
        # One extra trace on the best walk, keeping its other traces fixed.
        from incidence import extend
        candidates=[t for t in extend(f) if control.count(t)<capacity(t)]
        candidates.sort(key=lambda t:(t.bit_count(),t))
        for t in candidates[:12]:
            yield dict(name=w,mode='plus',T=control+[t],**solve(control+[t],limit=0.2))
if __name__=='__main__':
    for record in run():print(json.dumps(record,separators=(',',':')),flush=True)
