"""Search for final strict prices at the maximum size of the AB group."""
from pathlib import Path
import gzip
import json
import sys
from offer_search import Search, prepare, full
from find_bundles import strict
from verify_prices import BASE

# This ordering comes from the seven-row search. It affects only discovery.
PROMISING = (3,97,131,259,289,321,386,515)


def solve_case(pr, g):
    b = pr.f+tuple(g)
    AB = b[0] | b[1]

    def pool(h):
        return {q for q in pr.pool(h) if q & AB}

    live = pool(b)
    solve = prepare(b,live)
    cuts = {}
    if len(g)>5 and solve()[0]>=68.99999:
        def order(q):
            return (len(g)==6 and q in PROMISING, sum(not q&r for r in b), -q.bit_count(), -q)
        for q in sorted(live,key=order,reverse=True):
            h = b+(full(b,q),)
            rec = strict(h,pool(h))
            if rec:
                cuts[q] = rec
                if solve(cuts)[0]<68.99999:
                    break
        for q in list(cuts):
            if solve(set(cuts)-{q})[0]<68.99999:
                del cuts[q]
    final = strict(b,live-set(cuts))
    assert final or len(g)==5
    return g,list(cuts.items()),final


def main():
    pr = Search('11212')
    data = json.loads(gzip.decompress((BASE/'disjoint-heavy-descent.json.gz').read_bytes()))
    out = {}
    for m in ['7','6','5']:
        cases = [solve_case(pr,g) for g,r in data[m] if r is None]
        out[m] = cases
        print(m,len(cases),sum(len(c) for _,c,_ in cases),
              sum(r is None for _,_,r in cases),flush=True)
    Path(sys.argv[1]).write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))


if __name__=='__main__':
    main()
