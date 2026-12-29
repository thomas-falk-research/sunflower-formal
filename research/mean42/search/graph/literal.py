"""Independent exact checks on original sets, outside the Coq chart compression."""
from functools import cache
from itertools import permutations, product, combinations
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'zero'))
from retain16 import read16
sys.path.insert(0,str(HERE.parent/'nine'))
from retain import read
from replay import cat, five

LOW='--low' in sys.argv
D=json.loads((HERE/('low.json' if LOW else 'stamp.json')).read_text())
unit,offset=D['unit'],D['offset']
a13,a14=D['constant']
v15,v16=D['total']
assert [unit,offset,a13,a14,v15,v16]==([1200,-6,200,200,1211,0] if LOW else [1092,-6,265,168,1266,168])
assert D['weights']==[13*a13-unit-12,14*a14-12,unit+v15-12,2*unit+v16-12]
P={(m,tuple(map(tuple,k)),f):v for m,k,f,v in D['prices']}
if not __debug__:
    raise RuntimeError("enable assertions")
assert len(P)==len(D['prices'])==7523
@cache
def value(m,p,z,t,w,fresh):
    def permute(order):
        names={0:0}
        return tuple((p[i],t[i],names.setdefault(z[i],j),w[i]) for j,i in enumerate(order,1))
    k=min(permute(order) for order in permutations(range(3)))
    if m=='split':
        alt=P.get((m,k,1),-12400)
        return alt if fresh else P.get((m,k,0),alt)
    return P.get((m,k,0),-12400)

def local(m,families):
    count=tight=0
    least=10**8
    for K in families:
        F=[{i+1 for i in range(a.bit_length()) if a>>i&1} for a in K]
        pts=sorted(set().union(*F))
        assert pts==list(range(1,len(pts)+1))
        split=m=='split'
        limit=unit*(len(K)-7)+offset if split else -D['total'][int(m)-15]
        dom=range(3 if split else 2)
        terms=[]
        for T in F:
            a=sorted(T)
            p=tuple(sum(U&T=={i} for U in F) for i in a)
            repl=[[next(iter(U-T)) for U in F if T-U=={i}] for i in a]
            assert all(len(v)<=1 for v in repl)
            z=tuple(v[0] if v else 0 for v in repl)
            positions=sorted(set(a+list(z))-{0})
            book={}
            for v in product(dom,repeat=len(positions)):
                marks=dict(zip(positions,v))
                t=tuple(marks[x] for x in a)
                w=tuple(int(x!=0 and (marks[x]==0 if split else marks[x]==1)) for x in z)
                price=value(m,p,z,t,w,False)
                assert price!=-12400
                if split:
                    cells=[U-T for U in F if len(U&T)==1 and marks[next(iter(U&T))]==0]
                    if not cells or set.intersection(*cells)-set(z):
                        price=min(price,value(m,p,z,t,w,True))
                book[v]=price
            terms.append((tuple(x-1 for x in positions),book))
        for c in product(dom,repeat=len(pts)):
            payment=sum(book[tuple(c[j] for j in ix)] for ix,book in terms)
            assert payment>=limit,(m,K,c,payment,limit)
            least=min(least,payment-limit)
            count+=1
            tight+=payment==limit
    assert least==0 and tight>0
    print('PASS',m,len(families),'charts, markings',count,'minimum slack',least,'tight',tight,flush=True)

def rows():
    points=range(4)
    edges=tuple(combinations(points,2))
    delete=lambda a,i:a[:i]+a[i+1:]
    total=tight=disagreement=words=0
    for z in product(range(5),repeat=4):
        if any(x>max(z[:i],default=0)+1 for i,x in enumerate(z)):
            continue
        words+=1
        other=[delete(z,i) for i in points]
        colors=[(0,)+b for b in product(range(2),repeat=max(z))]
        stamp=[tuple(c[x] for x in z) for c in colors]
        flags=[[delete(w,i) for w in stamp] for i in points]
        fresh=[bool(x) and x not in other[i] for i,x in enumerate(z)]
        @cache
        def incidence(i,cells,m,n):
            a=other[i]
            if i<m:
                t=delete((0,)*m+(1,)*(n-m)+(2,)*(4-n),i)
                return tuple(value('split',cells,a,t,w,fresh[i]) for w in flags[i])
            t=(1,)*m+(0,)*(3-m)
            bad=any(z[i] and z[j] and z[i]!=z[j] and cells[j]>1 for j in range(m))
            k=1+sum(map(bool,a))+sum(cells)
            cap=min(k-int(bad),6 if bad and m>=2 else 7 if bad or not five(a,cells) else 8)
            if i<n:
                return tuple(value('16',cells,a,t,w,False) if cap>=8 else -12400 for w in flags[i])
            if cap<7:
                return (-a13 if cap<6 else -a14,)*len(colors)
            return tuple(max(-a14,value('15',cells,a,t,w,False)) for w in flags[i])
        for v in product(range(4),repeat=6):
            cells=[tuple(j for j,e in zip(v,edges) if i in e) for i in points]
            k=[1+sum(map(bool,a))+sum(p) for p,a in zip(cells,other)]
            if min(k)<3:
                continue
            for m in range(1,5):
                if any(j<m and z[i] and z[j] and z[i]!=z[j] and u>1 for u,(i,j) in zip(v,edges)):
                    break
                if min(k[m:],default=5)<5:
                    continue
                bonus=12400 if m==3 and z[3] and sum(cells[3])>4 else 0
                for n in range(m,5):
                    fees=[incidence(i,cells[i],m,n) for i in points]
                    merged=sum(map(max,fees))
                    total+=len(stamp)
                    if merged<bonus:
                        continue
                    disagreement+=merged>bonus
                    for w,parts in zip(stamp,zip(*fees)):
                        amount=sum(parts)
                        assert amount<=bonus,(z,w,v,m,n,parts)
                        tight+=amount==bonus
        incidence.cache_clear()
    assert words==52 and tight and disagreement
    print('PASS',words,'partitions,',total,'marked row checks, tight',tight)
    print('REJECT independent replacement marks at',disagreement,'unmarked configurations')

if __name__=='__main__':
    local('split',cat())
    local('16',read16())
    local('15',read()[2])
    rows()
