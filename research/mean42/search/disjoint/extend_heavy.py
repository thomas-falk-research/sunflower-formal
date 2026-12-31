"""Generate descending prices after simultaneous five-subset tests."""
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys
from offer_search import Search, full
from find_bundles import strict
from verify_prices import BASE


def pattern(group):
    # A deleted row may leave a gap in the numbering of outside points.
    def normalize(rows):
        d = {}
        visible = []
        for t in rows:
            if t < 8192:
                visible.append(t)
            else:
                d.setdefault(t >> 13, []).append(t % 8192)
        return tuple(sorted(visible)), tuple(sorted(tuple(sorted(v)) for v in d.values()))
    return min(normalize(group),normalize([t ^ 12 if t & 12 in (4,8) else t for t in group]))


def main():
    f = Search('11212')
    data = json.loads(gzip.decompress((BASE/'disjoint-heavy11212.json.gz').read_bytes()))
    levels = {5:{pattern(g):tuple(g) for g,r in data if not r}}
    AB = f.f[0] | f.f[1]
    core = [t for t in f.live if not t & AB]
    m = 5
    while levels[m]:
        child = {}
        for g in levels[m].values():
            n = max(g).bit_length()
            for t in core:
                for q in ([t] if t.bit_count()==4 else [t+(1<<i) for i in range(13,n+1)]):
                    if q in g:
                        continue
                    h = g+(q,)
                    if all(pattern(s) in levels[m] for s in combinations(h,m)):
                        child[pattern(h)] = h
        levels[m+1] = child
        m += 1
        print('Subsets',m,len(child),flush=True)
    out = {}
    allowed = set()
    for i in range(m-1,4,-1):
        kept = set()
        out[i] = []
        for key,g in levels[i].items():
            b = f.f+g
            pool = {q for q in f.pool(b) if q & AB or pattern(g+(full(b,q),)) in allowed}
            rec = strict(b,pool)
            out[i].append((g,rec))
            if rec is None:
                kept.add(key)
        print('Descend',i,'remaining',len(kept),flush=True)
        allowed = kept
    Path(sys.argv[1]).write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))


if __name__=='__main__':
    main()
