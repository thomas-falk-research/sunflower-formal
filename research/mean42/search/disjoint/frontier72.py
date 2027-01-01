"""External search at order 72, reusing the order-independent overlap table."""
import argparse
import gzip
import json
from multiprocessing import Pool

from frontier73 import OUT as PREVIOUS, PAIRS, catalogue, extend, maps_to_base, mask, partition

if not __debug__:
    raise RuntimeError("assertions required")

OUT = PREVIOUS.with_name('disjoint-frontier72.json.gz')


def lock(rows, shapes):
    trials = []
    for (m, s, p, _), _, records in shapes:
        for signature, i, _, _ in records:
            if i < 4:
                continue
            a = next(j for j, v in enumerate(s) if v >= 7)
            b = 3
            c, d = sorted(set(range(4))-{a, b})
            demand = p[PAIRS.index((c, d))]
            load = demand+s[c]+s[d]
            count = 0
            for x, y, t, _, (high, short, tiny, clique) in rows:
                if (len(catalogue[x]), len(catalogue[y])) != (s[a], s[b]):
                    continue
                if (high < load+72-m or short < load or tiny < demand
                        or clique < max(s[c], s[d])):
                    continue
                n = len(set().union(*catalogue[x]))
                fresh = iter(range(n, n+len(t)))
                names = [v if v < n else next(fresh) for v in t]
                g = tuple(map(mask, catalogue[x]))
                h = tuple(mask(names[u] for u in w) for w in catalogue[y])
                assert not maps_to_base(signature, g, h, a, b)
                count += 1
            trials.append(count)
    print('Shared-label tests', trials)
    assert trials == [1, 9, 9, 9, 3]


def emit():
    rows = json.loads(gzip.decompress(PREVIOUS.read_bytes()))['rows']
    tasks = list(partition(rows, 72))
    with Pool(2) as pool:
        shapes = pool.map(extend, tasks, chunksize=1)
    lock(rows, shapes)
    print('Signatures', sum(len(t) for _, _, t in shapes))
    OUT.write_bytes(gzip.compress(json.dumps(shapes, separators=(',', ':')).encode(), mtime=0))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true', required=True)
    parser.parse_args()
    emit()
