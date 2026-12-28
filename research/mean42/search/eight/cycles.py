"""Independent lexicographic search for the supplemental five-cycle test."""
from collections import Counter
from itertools import combinations, product
from roots import choices, valid

CYCLE = (7,21,35,25,41)


def literal(F):
    return [frozenset(i for i in range(y.bit_length()) if y>>i & 1) for y in F]


def obstruction(family):
    for B,C in combinations(family,2):
        if B.isdisjoint(C) and any(Y & B and Y & C for Y in family):
            return True
    return False


def classify(r,i,j):
    jobs = ([(3,(1,2))]*r + [(3,(1,))]*i + [(3,(2,))]*j + [(3,())]*(11-r-i-j))
    stats = Counter()
    def rec(T,k,index,last):
        stats['nodes'] += 1
        if index==len(jobs):
            stats['leaves'] += 1
            sets = literal(T)
            assert len(set(T))==16 and valid(sets) and not obstruction(sets)
            root = sets[-5]
            assert root=={0,1,2}
            # Check the equivalent two-block conclusion at every leaf.
            assert all(bool(A&B)==(bool(A&root)==bool(B&root)) for A,B in combinations(sets,2))
            return
        same = index>0 and jobs[index]==jobs[index-1]
        for row,x,m in choices(jobs[index],k,64):
            if same and row<=last:
                continue
            stats['offers'] += 1
            if x in T or any(x&a==x&b==a&b for a,b in combinations(T,2)):
                continue
            rec((x,)+T,m,index+1,row)
    rec(CYCLE,6,0,())
    return stats


def run():
    if not __debug__:
        raise RuntimeError('enable assertions')
    totals = Counter()
    for r,i,j in product(range(2),range(4),range(4)):
        if r+i+j>=3:
            totals.update(classify(r,i,j))
            totals['roots'] += 1
    print('PASS C5 lexicographic independent enumeration',dict(totals))
    assert totals['roots']==23 and totals['leaves']>0
    # Keep all other hypotheses, changing one feature at a time. A common
    # additional point turns each witness into a regular rank-four star.
    examples = [(15,CYCLE+(3200,2688,1664,3136,2624,1600,448,200,52,50)),
                (16,(7,11,13,49,81,3328,2816,1792,3200,2688,1664,448,416,28,26,22))]
    for size,F in examples:
        L = literal(F)
        G = [A|{49} for A in L]
        assert len(set(L))==size and all(len(A)==3 for A in L)
        assert valid(L) and valid(G) and obstruction(L)
        assert all(sum(not (A&B) for B in L)<=8 for A in L)
        edges = [A-{0} for A in L if 0 in A]
        assert len(edges)==5
        ds = sorted(sum(x in A for A in edges) for x in set.union(set(),*edges))
        assert ds==([2]*5 if size==15 else [1,1,2,2,2,2])
        print('REJECT overgeneralization, link size',size,'completion degrees',ds,'masks',sorted(F))


if __name__=='__main__':
    run()
