"""Independent profile and price checks of the score-47 reduction."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

from check_root49 import canon, PAIRS
from g74 import input_rows, counts_at
from check_window69 import replay

if not __debug__:
    raise RuntimeError('assertions required')


def read_shapes():
    text = Path(__file__).with_name('TopPair47.v').read_text().split('Definition shapes47 := [')[1].split('].')[0]
    data = [(tuple(map(int, s.split(';'))), tuple(map(int, p.split())))
            for s, p in re.findall(r'\(\[([0-9;]+)\],cnt ([0-9 ]+)\)', text)]
    assert data == sorted(set(data)) and len(data) == 123
    for s, p in data:
        assert len(s) == 4 and len(p) == 6 and list(s) == sorted(s)
        assert s[2]+s[3] <= 18 and (s[2] < 9 or s[0]+s[1]+p[0] < 15)
        assert 0 <= 46-sum(s)-sum(p) <= 4
    return data


def classify():
    data = read_shapes()
    cases = Counter()
    passes = Counter()
    # Check all six choices of the two groups, leaving the order of
    # their complement free. Recompute the actual cost maxima first.
    for *_, s, p, z in counts_at(47, input_rows(47)):
        for a, b in combinations(range(4), 2):
            if min(s[a], s[b]) < 9:
                continue
            c, d = sorted(set(range(4))-{a, b})
            load = s[c]+s[d]+p[PAIRS.index((c, d))]
            cost = 14-2*(s[a]+s[b]-18)
            if load > cost:
                assert 72-47+load >= 34+20-s[a]-s[b]
                passes[tuple(sorted((s[a], s[b])))] += 1
                break
        else:
            cases[canon(s, p, z)[:2]] += 1
    assert sorted(cases) == data
    assert sum(passes.values()) == 174938 and sum(cases.values()) == 1162
    print('Paired exclusions by first suitable pair', sorted(passes.items()))
    print('Score 47 records', sum(passes.values())+sum(cases.values()),
          'remaining', sum(cases.values()), 'shapes', len(cases))
    print('Shapes by largest two sizes', sorted(Counter(s[-2:] for s, p in data).items()))


if __name__ == '__main__':
    replay()
    classify()
