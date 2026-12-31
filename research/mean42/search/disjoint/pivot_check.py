"""Integer replay after descent_check. At each level no larger group is left."""
from bundle_check import mask,price
from verify_prices import generate,rejects
from descent_check import read

if not __debug__:
    raise RuntimeError('assertions required')


def verify(m, cases, prior):
    seeds, traces = generate('11212')
    f = tuple(map(mask,seeds))
    T = set(map(mask,traces))
    AB = f[0] | f[1]
    left = {tuple(g) for g,r in prior if r is None}
    assert len(left)==len(cases)
    tests = cuts = open_cases = 0
    for g, pivots, rec in cases:
        assert tuple(g) in left and len(g)==m
        left.remove(tuple(g))
        if rec is None:
            assert m==5 and not pivots
            open_cases += 1
            continue
        support = max(g).bit_length()
        # A new row missing both seeds would give m+1 members in
        # this class. That possibility was eliminated at the prior level.
        def larger(q):
            return not q & AB
        banned = set()
        for q, cert in pivots:
            assert q not in banned and q not in g and q & AB
            assert q & 8191 in T and q.bit_count()<=4 and q >> support==0
            x = q | (((1 << (4-q.bit_count()))-1) << support)
            tests += price('11212',f,T,13,g+[x],cert,larger)
            banned.add(q)
            cuts += 1
        tests += price('11212',f,T,13,g,rec,lambda q: larger(q) or q in banned)
        if pivots:
            rejects(lambda: price('11212',f,T,13,g,rec,larger))
    assert not left
    print('Maximum',m,'groups',len(cases),'additional cuts',cuts,
          'projections',tests,'remaining',open_cases,flush=True)
    return open_cases


def check():
    book = read('-descent')
    results = read('-pivots')
    assert set(results)=={'7','6','5'} and all(r for _,r in book['8'])
    for m in (7,6,5):
        cases = results[str(m)]
        rejects(lambda: verify(m,cases[1:],book[str(m)]))
        left = verify(m,cases,book[str(m)])
        assert left==0 or m==5
    print('PASS maximum group prices, missing cases and omitted pivot controls')


if __name__=='__main__':
    check()
