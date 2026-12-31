"""Discover prices for two or three exterior triangles in width-two cells."""
from itertools import combinations, product
from pathlib import Path
import gzip
import json
import sys
from offer_search import Search, prepare, full
from find_bundles import strict


def supports(k, start):
    # A column records a nonempty subset of the k triangles. Multiplicities
    # of all nonsingleton columns determine the singleton multiplicities.
    kinds = [i for i in range(1, 1<<k) if i.bit_count() > 1]
    for counts in product(range(4), repeat=len(kinds)):
        sizes = [3 - sum(v for u,v in zip(kinds,counts) if u >> i & 1) for i in range(k)]
        if min(sizes) < 0:
            continue
        cols = [u for u,v in zip(kinds,counts) for _ in range(v)]
        cols += [1 << i for i,x in enumerate(sizes) for _ in range(x)]
        yield [[j for j,u in enumerate(sorted(cols),start) if u >> i & 1] for i in range(k)]


def handle(pr, b):
    pool = pr.pool(b)
    price = strict(b,pool)
    if price:
        return [], price
    # Find candidate traces to exclude. Each positive branch uses the
    # unmodified domain. Minimize the required exclusions by restoring terms.
    solve = prepare(b,pool)
    tests = {}
    for t in sorted(pool,key=lambda v:(sum(not v&r for r in b),-v.bit_count(),-v),reverse=True):
        if t.bit_count() < 3:
            continue
        plus = b+(full(b,t),)
        r = strict(plus,pr.pool(plus))
        if not r:
            continue
        tests[t] = r
        if solve(tests)[0] < 68.99999:
            break
    for t in list(tests):
        if solve(set(tests)-{t})[0] < 68.99999:
            del tests[t]
    final = strict(b,pool-set(tests))
    assert final
    return list(tests.items()), final


def main():
    out = {}
    for name,work in [('11212', [(3,36),(36,68),(36,72)]),('11112',[(3,6),(3,12)]),
                      ('11111',[(3,6,12),(3,6,24)])]:
        pr=Search(name)
        rows=[]
        for ts in work:
            for parts in supports(len(ts),pr.n):
                b=pr.f
                for t,sub in zip(ts,parts):
                    for i,j in combinations(sub,2):
                        q=t | (1<<i) | (1<<j)
                        if pr.permitted(b)(q):
                            b=b+(q,)
                if len(b)<5+len(ts)*3:
                    continue
                cuts, price=handle(pr,b)
                rows.append((ts,parts,cuts,price))
            print(name, ts, len(rows), sum(len(r[2]) for r in rows), flush=True)
        out[name]=rows
    Path(sys.argv[1]).write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))


if __name__=='__main__':
    main()
