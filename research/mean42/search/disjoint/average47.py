"""Replay the equality cases in the weighted bound without Coq's root ordering."""
import argparse
import ast
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from ceiling import profiles, build
from root49 import bases, cover, patterns, labels
from check_root49 import bits, check_record, leaves, sig

if not __debug__:
    raise RuntimeError('assertions required')

PAIRS=list(combinations(range(4),2))
LEDGER=Path(__file__).resolve().parents[2]/'results/disjoint-average47.json'


def ties():
    for z,m,p in profiles(build()):
        h=sum(map(bool,z))
        n=1+h+sum(p)
        if n+40<48:
            continue
        k=[1+h-bool(z[i])+sum(x for e,x in zip(PAIRS,p) if i in e) for i in range(4)]
        assert max(k[:m],default=0)<=10
        a,b,c,d=z
        special=(m==2 and c and d and c!=d and (a or b) and (a==b or not(a and b))
                 and not ({a,b}&{c,d}) and p[:5]==(2,)*5)
        cap=[max(8,r) if i<m else 3 if special else 6 if r>=10 else 7 for i,r in enumerate(k)]
        assert n+sum(cap)<=48
        if n+sum(cap)==48:
            yield z,m,p,cap


def check(coq):
    entries=list(ties())
    q=[list(z)+[m]+list(p) for z,m,p,_ in entries]
    assert len(q)==len(set(map(tuple,q)))==29
    if coq:
        output=coq.read_text().split('=')[1].split(': list')[0]
        assert sorted(ast.literal_eval(output.strip().replace(';',',')))==sorted(q)
        print('All 29 equality records agree with the Coq projection')
    # First m labels are marked. Coq reverses the four root positions.
    # Keep the original order, so the side being covered is point 3.
    plans=sorted({(tuple([8]*m+[0]*(3-m)+[cap[-1]]) if m<4 else (8,)*4,
                  p,sum(map(bool,z))) for z,m,p,cap in entries})
    counts=Counter()
    out=[]
    for s,p,h in plans:
        records=[]
        for z in labels(h):
            counts['labelings']+=1
            for f in bases(s,p,z):
                assert s[3]<8
                traces=tuple(patterns(s,f,3))
                assert all(len(t)>=2 for t in traces)
                cost,chosen=cover(traces,f,3)
                assert cost<s[3] and len(chosen)<=4
                cut=dict(kind='cover',point=3,cost=cost,pairs=[sorted(v) for v in chosen])
                records.append(dict(rows=sorted(sorted(a) for a in f),cut=cut))
        counts['bases']+=len(records)
        # The independent replay uses masks, individual rows and all
        # exterior triples on the used points plus three new points.
        # Run the mask search from the marked side. Translate its
        # input and the stored signatures by the same permutation.
        def flip(i):
            return 3-i if i<4 else i
        rev=tuple(p[PAIRS.index(tuple(sorted((flip(x),flip(y)))))] for x,y in PAIRS)
        saved=set()
        for r in records:
            check_record(s,p,h,r)
            saved.add(sig([bits([flip(i) for i in row]) for row in r['rows']]))
        assert saved==set(leaves(s[::-1],rev,h,counts)),(s,p,h)
        counts['distinct signatures']+=len(saved)
        out.append(dict(thresholds=list(s),pairs=list(p),triples=h,records=records))
        print('plan',s,p,h,'bases',len(records),'signatures',len(saved),flush=True)
    print('Ties by mark count',sorted(Counter(m for z,m,p,cap in entries).items()))
    print('Projected plans',len(plans),'independent checks',counts)
    return dict(ties=sorted(q),plans=out)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coq',type=Path,help='coqc output of PrintAverage47.v')
    parser.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    data=check(args.coq)
    if args.emit:
        LEDGER.write_text(json.dumps(data,separators=(',',':'))+'\n')
    else:
        assert json.loads(LEDGER.read_text())==data
