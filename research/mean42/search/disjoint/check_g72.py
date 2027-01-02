"""Independent finite checks for the two order-73 branches."""
from collections import Counter
from itertools import combinations_with_replacement, product

from check_threshold9 import clean
from g76 import largest
from g78 import orbit

if not __debug__:
    raise RuntimeError('assertions required')


def frames():
    ids = range(8)
    nbr = [{(i+d) % 8 for d in (-1, 1, 4)} for i in ids]
    maximal = []
    for bits in product((False, True), repeat=8):
        selected = {i for i in ids if bits[i]}
        if any(nbr[i] & selected for i in selected):
            continue
        if all(nbr[i] & selected for i in set(ids)-selected):
            maximal.append(selected)
            for i in ids:
                assert int(selected == nbr[i]) == bits[i-1]+bits[i]+bits[(i+1) % 8]-1
    assert len(maximal) == len(nbr) and all(n in maximal for n in nbr)
    print('Checked 256 masks, maximal independent sets are the eight neighborhoods')
    cases = Counter()
    for t in combinations_with_replacement(ids, 3):
        extra = [t.count(i) for i in ids]
        s = [8+extra[i-1]+extra[i]+extra[(i+1) % 8] for i in ids]
        assert sum(s) == 73 and all(sum(s[j] for j in nbr[i]) == 27+extra[i] for i in ids)
        eligible = {i for i in ids if s[i] >= 9 and extra[i] <= 1
                    and min(extra[i-2], extra[(i+2) % 8]) == 0}
        forced = {i: {j for j in eligible if (j-i) % 8 in (2, 6) and s[i]+s[j] >= 19}
                  for i in eligible}
        big = any(s[i]+s[j] >= 21 for i in forced for j in forced[i])
        double = any(len(js) == 2 for js in forced.values())
        assert big or double, t
        cases[big, double] += 1
    assert sum(cases.values()) == 120
    print('All 120 ordered surplus patterns by big and double bonds', sorted(cases.items()))


def groups():
    for n, k in [(73, 27), (72, 26), (71, 26), (70, 26), (69, 25)]:
        profiles, survivors = set(), set()
        for s in product(range(k, 35), repeat=5):
            if sum(s) != 2*n:
                continue
            p = tuple(n-s[i-1]-s[(i+1) % 5] for i in range(5))
            assert min(p) > 0 and sum(p) == n
            assert tuple(p[i-2]+p[(i+2) % 5] for i in range(5)) == s
            profiles.add(p)
            if not clean(p, k) and largest(p, k) is not None:
                survivors.add(p)
        reps = {min(orbit(p)) for p in survivors}
        assert survivors == set().union(*(orbit(p) for p in reps))
        if n == 73:
            assert len(profiles) == 1190 and not survivors
        print('Order', n, 'floor', k, 'ordered', len(profiles), 'survivors', len(survivors),
              'surviving classes', len(reps))


if __name__ == '__main__':
    frames()
    groups()
