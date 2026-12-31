"""Search the 11212 class missing the first two seeds. Optional HiGHS discovery."""
from pathlib import Path
import gzip
import json
import sys
import time
from offer_search import Search, prepare, charge, union


def orbit_key(g):
    # Fix the seed incidence classes and sort exterior points by their
    # nonempty lists of incident traces. A repetition in a list is allowed.
    def normalized(h):
        visible = tuple(sorted(t for t in h if t < 8192))
        hidden = tuple(sorted(tuple(sorted(t % 8192 for t in h if t >> i & 1))
                              for i in range(13, union(h).bit_length())))
        return visible, hidden
    return min(normalized(g), normalized([t ^ 12 if t & 12 in (4, 8) else t for t in g]))


def groups(pr, want):
    core = sorted(t for t in pr.live if not t & (pr.f[0] | pr.f[1]))
    assert len(core) == 21 and all(t.bit_count() >= 3 for t in core)
    seen = set()

    def extend(b, start, left):
        if not left:
            key = orbit_key(b[5:])
            if key not in seen:
                seen.add(key)
                yield b
            return
        n = union(b).bit_length()
        test = pr.permitted(b)
        for z in range(start, len(core)):
            t = core[z]
            for q in ([t] if t.bit_count() == 4 else [t+(1 << j) for j in range(pr.n, n+1)]):
                if z == start and len(b) > 5 and q <= b[-1]:
                    continue
                if test(q):
                    yield from extend(b+(q,), z, left-1)
    yield from extend(pr.f, 0, want)


def main():
    start = time.monotonic()
    pr = Search('11212')
    data = []
    for i, b in enumerate(groups(pr, 5)):
        pool = pr.pool(b)
        result = prepare(b, pool)()
        rec = charge(b, pool, result) if result[0] < 68.99999 else None
        data.append([b[5:], rec])
        if i % 200 == 0:
            print(i, 'priced', sum(bool(r) for _,r in data), 'elapsed', round(time.monotonic()-start,2), flush=True)
    print('Total and remaining', len(data), sum(r is None for _,r in data))
    Path(sys.argv[1]).write_bytes(gzip.compress(json.dumps(data,separators=(',', ':')).encode(),mtime=0))


if __name__ == '__main__':
    main()
