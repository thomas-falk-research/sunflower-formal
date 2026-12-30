"""Cross-check pair and forced-overlap counts for the complete and shorter pools."""
from itertools import combinations, permutations, combinations_with_replacement
from functools import cache
from mincheck import generate, records, score, good
from joint_check import cases

if not __debug__:
    raise RuntimeError('assertions required')

def tally(name,F,T):
    @cache
    def legal(x,y,w):
        # Cache by the two lists of intersection widths. For each retained
        # triple, use a symmetric matrix and try all orders starting at x.
        for i,j,k in combinations(range(5),3):
            old=[i,j,k]
            if sum(x[h]>0 for h in old)+(w>0)!=2:continue
            if sum(y[h]>0 for h in old)+(w>0)!=2:continue
            M=[[0,w]+[x[h] for h in old],[w,0]+[y[h] for h in old]]
            M.extend([x[h],y[h]]+[len(F[h]&F[g]) if h!=g else 0 for g in old] for h in old)
            if any(sum(bool(z) for z in r)!=2 for r in M):continue
            labels=[]
            for order in permutations(range(1,5)):
                p=(0,)+order
                s=''.join(str(M[p[h]][p[h-1]]) for h in range(5))
                if '0' not in s:
                    labels.extend(s[h:]+s[:h] for h in range(5))
            assert labels
            if score(min(labels))<score(name):return False
        return True
    sig={t:tuple(len(t&r) for r in F) for t in T}
    conflict=extra=0
    for a,b in combinations_with_replacement(T,2):
        c=len(a&b)
        for h in range(5-max(len(a),len(b))):
            if h+c==4:continue
            if not h and any(not good(a,b,r) for r in F):continue
            if legal(sig[a],sig[b],c+h):
                if h:extra+=1 if a==b else 2
                break
        else:
            conflict+=1
    return len(T),conflict,extra

if __name__=='__main__':
    for book,limit in [('joint7',4),('narrow7',3)]:
        data=records(book)
        assert len(data)==7 and {d['name'] for d in data}==cases
        for d in data:
            name=d['name']
            G,T=generate(name)
            values=tally(name,G,[q for q in T if len(q)<=limit])
            assert values==(d['pool'],d['conflicts'],d['need_extra']), (name,values)
            print(book,name,*values,flush=True)
