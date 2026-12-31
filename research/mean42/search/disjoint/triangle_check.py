"""Replay exterior triangle exclusions, including all mutual overlaps."""
from collections import Counter
from itertools import combinations, permutations, product
import gzip
import json
from bundle_check import mask, price
from verify_prices import BASE, points, good, generate, score, shape, rejects

if not __debug__:
    raise RuntimeError('assertions required')


def maps(f, n):
    signature = [tuple(i for i,s in enumerate(f) if s >> x & 1) for x in range(n)]
    for i,j in combinations(range(n),2):
        if signature[i]==signature[j]:
            def swap(x, i=i, j=j):
                return mask(j if u==i else i if u==j else u for u in points(x))
            assert set(map(swap,f))==set(f)
            yield swap
    for perm in permutations(range(5)):
        after = [tuple(sorted(perm[i] for i in s)) for s in signature]
        if Counter(signature) != Counter(after):
            continue
        p = [next(j for j,r in enumerate(signature) if r==s and
                  signature[:j].count(r)==after[:i].count(s)) for i,s in enumerate(after)]
        assert sorted(p)==list(range(n))
        def move(x, p=p):
            return mask(p[i] for i in points(x))
        assert set(map(move, f))==set(f)
        yield move


def key(subsets):
    # Exterior columns with the same incidence lists are interchangeable.
    return tuple(sorted(tuple(i for i,s in enumerate(subsets) if x in s)
                        for x in set().union(*subsets)))


def plant(ts, subsets):
    return [t | mask(e) for t,s in zip(ts,subsets) for e in combinations(s,2)]


def eligible(name, f, planted):
    rows = tuple(map(points, f+tuple(planted)))
    assert len(rows)==len(set(rows)) and all(len(r)==4 for r in rows)
    if not all(good(*part) for part in combinations(rows,3)):
        return False
    return all(not (w:=shape(part)) or score(w)>=score(name) for part in combinations(rows,5))


def audit(name, records):
    seeds, traces = generate(name)
    f = tuple(map(mask,seeds))
    live = set(map(mask,traces))
    n = max(f).bit_length()
    k = 3 if name=='11111' else 2
    cells = sorted(t for t in live if t.bit_count()==2)
    if name != '11212':
        assert all(any(t & s == t for s in f) for t in cells)
    perms = list(maps(f,n))
    unseen = set(combinations(cells,k))
    checked = skipped = tests = pivots = 0
    chosen = {tuple(r[0]) for r in records}
    for ts in sorted(chosen):
        assert ts in unseen
        todo = [ts]
        unseen.remove(ts)
        for edge in todo:
            for p in perms:
                nxt = tuple(sorted(map(p,edge)))
                if nxt in unseen:
                    unseen.remove(nxt)
                    todo.append(nxt)
        allsets = list(combinations(range(n,n+3*k),3))
        # Fix the first three exterior points, then use every three-subset
        # on the remaining triangles, including a copy of the first set.
        reps = {}
        for tail in product(allsets,repeat=k-1):
            parts = (allsets[0],)+tail
            reps.setdefault(key(parts),parts)
        for cols in reps:
            bits = tuple(tuple(n+j for j,c in enumerate(cols) if i in c) for i in range(k))
            if not eligible(name, f, plant(ts,bits)):
                skipped += 1
                continue
            [(subsets, cuts, final)] = [(s,c,r) for t,s,c,r in records
                                         if tuple(t)==ts and key(s)==cols]
            assert all(len(s)==len(set(s))==3 and min(s)>=n for s in subsets)
            g = plant(ts,subsets)
            assert eligible(name,f,g)
            support = max(g).bit_length()
            banned = set()
            for q,record in cuts:
                assert q not in banned and q not in g and q >> support == 0
                assert q & ((1<<n)-1) in live and q.bit_count()<=4
                pivot = q | (((1 << (4-q.bit_count()))-1) << support)
                tests += price(name,f,live,n,g+[pivot],record)
                banned.add(q)
                pivots += 1
            tests += price(name,f,live,n,g,final,banned.__contains__)
            if banned:
                rejects(lambda: price(name,f,live,n,g,final))
            checked += 1
    assert not unseen and checked==len(records)
    print(name, 'width-two cells', len(cells), 'selected', k, 'orbits', len(chosen),
          'incompatible', skipped, 'priced', checked, 'prior cuts', pivots, 'tests', tests, flush=True)


if __name__=='__main__':
    book = json.loads(gzip.decompress((BASE/'disjoint-triangles.json.gz').read_bytes()))
    assert set(book)=={'11111','11112','11212'}
    for name, records in book.items():
        audit(name,records)
    rejects(lambda: audit('11212',[r for r in book['11212'] if r[0] != book['11212'][0][0]]))
    print('PASS all triangle identifications, missing orbit and omitted pivot controls')
