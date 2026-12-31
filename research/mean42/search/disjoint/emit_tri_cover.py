"""Give Coq explicit maps for all sequential triangle support choices."""
from collections import Counter
from itertools import combinations, permutations
from emit_quad import read, Emitter, SCOPE, seq, save, earlier, points
from triangle_check import maps, key, plant


def subsets(n, m):
    return sorted((s for j in range(4) for s in combinations(range(n,m),j)),
                  key=lambda s: tuple(i not in s for i in range(n,m)))


def supports(n, m, k):
    if k==0:
        yield ()
        return
    for s in subsets(n,m):
        end=m+3-len(s)
        for t in supports(n,end,k-1):
            yield (s+tuple(range(m,end)),)+t


def visible(e, data):
    generators = list(maps(e.f, e.n))
    moves = {}
    for ts in sorted({tuple(r[0]) for r in data}):
        todo=[ts]
        moves[tuple(sorted(ts))] = (ts,ts,tuple(range(e.n)))
        for group in todo:
            p = moves[tuple(sorted(group))][2]
            for transform in generators:
                target = tuple(map(transform,group))
                v = tuple(sorted(target))
                if v in moves:
                    continue
                u = tuple(transform(1<<i).bit_length()-1 for i in p)
                moves[v]=(ts,target,u)
                todo.append(target)
    return moves


def order(parts):
    return sorted(set().union(*parts),key=lambda i:tuple(j for j,s in enumerate(parts) if i in s))


def reject(name,b):
    def hint(tag,index):
        return tag+sum(x << (4+4*i) for i,x in enumerate(index))
    for ijk in combinations(range(len(b)),3):
        a,c,d=(b[i] for i in ijk)
        if a & c == a & d == c & d:
            return hint(0,ijk)
    for ids in combinations(range(len(b)),5):
        if any(sum(bool(b[i] & b[j]) for j in ids)!=3 for i in ids):
            continue
        for p in permutations(ids[1:]):
            h=ids[:1]+p
            w=tuple((b[h[i]] & b[h[i-1]]).bit_count() for i in range(5))
            if all(w) and earlier(name,w):
                return hint(1,h)
    raise ValueError(name,b)


def generate(name,data):
    e = Emitter(name)
    k = 3 if name=='11111' else 2
    cells=sorted((t for t in e.live if t.bit_count()==2),key=lambda q:sorted(points(q)))
    lookup={(tuple(ts),key(s)):(j,s) for j,(ts,s,_,_) in enumerate(data)}
    moves=visible(e,data)
    perms={}
    hints=[]
    for group in combinations(cells,k):
        ts,target,p=moves[tuple(sorted(group))]
        for parts in supports(e.n,e.n,k):
            aligned=tuple(parts[group.index(t)] for t in target)
            pair=lookup.get((ts,key(aligned)))
            if pair is None:
                hints.append(reject(name,e.f+tuple(plant(group,parts))))
                continue
            idx,source=pair
            by_col=dict(zip(order(source),order(aligned),strict=True))
            change=p+tuple(by_col[i] for i in sorted(by_col))
            assert sorted(change)==list(range(len(change)))
            pid=perms.setdefault(change,len(perms))
            hints.append(2+(idx<<4)+(pid<<14))
    print(name,len(hints),'groups',len(perms),'maps',Counter(i%16 for i in hints),flush=True)
    def lines(items):
        return 'concat [\n'+';\n'.join(seq(items[j:j+20]) for j in range(0,len(items),20))+'].'
    code = [f'Require Export TriangleCover TriPrice{name}.',SCOPE,
            f'Definition tri_maps{name} : Family := '+lines(list(map(seq,perms))),
            f'Definition tri_steps{name} : list N := '+lines([str(i)+'%N' for i in hints])]
    test = f'check_tri base{name} {k} (result4 base{name} bids{name}tri) tri_maps{name} tri_steps{name}=true'
    code += [f'Lemma tri_pass{name} : {test}.',f'Proof. exact (eq_refl true <: {test}). Qed.',
             f'Theorem limit{name} : triangle_limit base{name} {k}.',
             f'Proof. refine (finish_tri _ _ _ _ _ _ tri_pass{name} triangles{name}). vm_compute. reflexivity. Qed.']
    save('TriLimit'+name,code)


if __name__=='__main__':
    for name, data in read('triangles').items():
        generate(name,data)
