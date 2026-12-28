"""Exact integer checks on the simultaneous-colour certificate and mock data."""
from collections import Counter
from itertools import product, permutations
from pathlib import Path
import json
from colours import signature, load_colours, render_colours
from ledger import cat
from verify import bits, support

if not __debug__:
    raise RuntimeError('enable assertions')

BOOK = load_colours()
PENALTY = (540,430,333,250)


def pointed(h,s,order,mask):
    counts=[]
    labels=[]
    for y in order:
        counts.append(sum(int(r&s==y) for r in h))
        replacements=[r&~s for r in h if r&s==s-y]
        assert len(replacements)<=1
        labels.append(next(iter(replacements),0))
    return signature(tuple(counts),tuple(labels),tuple(bool(y&mask) for y in order))


def check_blocks():
    least=10**6
    checked=0
    for h in cat():
        pts=list(bits(support(h)))
        for flags in product([0,1],repeat=len(pts)):
            mask=sum(x*f for x,f in zip(pts,flags))
            cost=0
            for s in h:
                forms={pointed(h,s,o,mask) for o in permutations(bits(s))}
                assert len(forms)==1
                cost+=BOOK[forms.pop()]
            least=min(least,cost-1000*len(h))
            checked+=1
    assert least>=-7141 and len(BOOK)==566
    print('PASS',checked,'coloured catalogue blocks, minimum cost minus 1000r',least)


def positions(z,p):
    a,b,c,d,e,f=p
    counts=((a,b,c),(a,d,e),(b,d,f),(c,e,f))
    outside=tuple(z[:i]+z[i+1:] for i in range(4))
    k=tuple(1+sum(q)+sum(map(bool,u)) for q,u in zip(counts,outside))
    return counts,outside,k


def colour_rows():
    # Build the table by raw positions. Check even out-of-catalogue signatures.
    totals=Counter()
    high=Counter({m:-100000 for m in range(5)})
    def table(u,bad):
        return {q:BOOK.get(signature(q,u,bad),-6000) for q in product(range(4),repeat=3)}
    for z in product(range(5),repeat=4):
        if any(t>max(z[:j],default=0)+1 for j,t in enumerate(z)):
            continue
        tabs={(i,m):table(z[:i]+z[i+1:],tuple(j>=m for j in range(4) if j!=i))
              for m in range(1,5) for i in range(m)}
        for p in product(range(4),repeat=6):
            counts,_,k=positions(z,p)
            if min(k)<3:
                continue
            for m in range(5):
                if any(t<5 for t in k[m:]):
                    continue
                if any(z[i] and z[j] and z[i]!=z[j] and counts[i][j-1]>1
                       for i in range(m) for j in range(i+1,m)):
                    continue
                price=sum(tabs[i,m][counts[i]] for i in range(m))
                price-=sum(PENALTY[min(v,8)-5] for v in k[m:])
                totals[m]+=1
                high[m]=max(high[m],price)
    assert all(totals[m]>0 and high[m]<=0 for m in range(5))
    assert sum(totals.values())>212992
    print('PASS rows by number of split positions',sorted(totals.items()))
    print('PASS maximum costs by number of split positions',sorted(high.items()))
    loss=[d*(1000+PENALTY[d-13])-14282 for d in range(13,17)]
    assert max(loss)==5738 and 5738*3<4000*69-14282*18<=5738*4
    print('PASS degree losses',loss,'and 18924 >',5738*3)


def mock(repair=False):
    """Recount costs and signature demand independently of the sparse MILP."""
    data=json.loads(Path(__file__).with_name('mock-assembly.json').read_text())
    assert data['degree']==16
    if repair:
        # Hold the other slot counts fixed. Solve the two remaining integer
        # constraints exactly, with enough pairs for the positive codegrees.
        choices=[(a,16-a) for a in range(17) if not a%5 and not (16-a)%6
                 and a//5+(16-a)//6<=6]
        assert choices==[(10,6)]
        data['records'][-2][0],data['records'][-1][0]=choices[0]
    blockslots,rowslots=Counter(),Counter()
    halves,needed=Counter(),Counter()
    histogram,pairs=Counter({16:4}),Counter()
    meetings=rows=missing=0
    cross=Counter()
    for n,record in data['records']:
        assert type(n) is int and n>0
        tag,*terms=record
        if tag=='block':
            j,marked=terms
            h=cat()[j]
            assert len(set(marked))==len(marked) and set(marked)<=set(bits(support(h)))
            halves[len(h),len(marked)]+=n
            for s in h:
                blockslots[pointed(h,s,tuple(bits(s)),sum(marked))]+=n
        elif tag=='pair':
            (a,x),(b,y)=terms
            assert 13<=a+b<=16 and x+y<=4
            needed[a,x]+=n
            needed[b,y]+=n
            meetings+=n*2*a*b
            histogram[a+b]+=n
        else:
            assert tag=='row'
            z,p,m=terms
            z=tuple(z)
            assert len(z)==4 and 1<=m<=4 and all(0<=v<=3 for v in p)
            counts,u,k=positions(z,p)
            assert min(k)>=3 and all(0<=16-t<=8 for t in k[m:])
            for i in range(4):
                for j in range(i+1,4):
                    q=counts[i][j-1]
                    force={z[b] for a,b in ((i,j),(j,i)) if a<m and z[b]}
                    others=[z[r] for r in range(4) if r not in (i,j)]
                    assert len(force)<2 or q<=1
                    assert all(q+others.count(v)<=2 for v in force)
                    codegree=1+q+sum(map(bool,others))
                    if i>=m:
                        pairs[codegree]+=n
                    elif j>=m:
                        cross[codegree]+=n
            for i in range(m):
                bad=tuple(j>=m for j in range(4) if j!=i)
                rowslots[signature(counts[i],u[i],bad)]+=n
            meetings+=n*(1+sum(p)+sum(map(bool,z))+sum(16-t for t in k[m:]))
            rows+=n
            missing+=n*(4-m)
    assert blockslots==rowslots and halves==needed
    assert histogram=={15:12,16:6} and (rows,missing)==(69,64)
    assert cross=={5:160} and sum(blockslots.values())==212
    if repair:
        assert pairs=={5:10,6:6} and meetings==2903
        assert all(t%q==0 for q,t in pairs.items())
        assert sum(t//q for q,t in pairs.items())==3
        directed=2*(pairs[6]//6)
        possible=[b for b in range(4) if (48-6*b)%5==0]
        assert possible==[3] and directed==2 and directed<4*min(possible)
        print('PASS adjusted profile reaches 2903 and passes pair integrality.')
        print('REJECT as a family: two directed six-neighbours, at least twelve required.')
        return
    assert meetings==2899
    assert sum(blockslots.values())==212 and pairs=={5:6,6:10}
    assert all(t%q!=0 for q,t in pairs.items())
    print('PASS mock assembly reaches 2899 and balances all 212 split incidences.')
    print('REJECT as a family: pair hits',dict(pairs),'are not divisible by their codegrees.')


if __name__=='__main__':
    assert Path('proof/ColourRates.v').read_text()==render_colours(BOOK)
    check_blocks()
    colour_rows()
    mock()
    mock(repair=True)
