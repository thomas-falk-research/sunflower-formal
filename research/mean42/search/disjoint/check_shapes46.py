"""Replay the score-46 reduction as finite sets."""
import gzip
import json
import re
from collections import Counter
from pathlib import Path

from check_frontier73 import DATA, PAIRS, canon
from g74 import counts_at, input_rows

if not __debug__:
    raise RuntimeError('assertions required')

HERE = Path(__file__).resolve().parent


def read_shapes(name):
    code = (HERE/(name+'.v')).read_text()
    shapes = [(tuple(map(int, s.split(';'))), tuple(map(int, p.split())))
              for s, p in re.findall(r'\(\[([0-9;]+)\],cnt ([0-9 ]+)\)', code)]
    assert len(set(shapes)) == len(shapes)
    if name != 'FinalSearch46':
        assert sorted(shapes) == shapes
    return set(shapes)


def test_counts():
    expected = read_shapes('TopPair46')
    assert len(expected) == 86
    first = Counter()
    cuts = Counter()
    for *_, s, p, z in counts_at(46, input_rows(46)):
        for a, b in PAIRS:
            x, y = sorted((s[a], s[b]))
            c, d = sorted(set(range(4))-{a, b})
            v = p[PAIRS.index((c, d))]
            load = s[c]+s[d]+v
            if ((x >= 9 and load >= 51-2*(x+y)) or
                    (x >= 7 and ((x+y == 17 and load >= 15 and v > 0) or (x+y == 18 and load >= 14)))):
                cuts[x, y] += 1
                break
        else:
            first[canon(s, p, z)[:2]] += 1
    assert set(first) == expected and sum(first.values()) == 784
    assert sum(cuts.values())+sum(first.values()) == 350235
    print('Score 46 first cuts', sorted(cuts.items()), 'remaining records', sum(first.values()),
          'shapes', len(first))
    rejected = Counter()
    left = {}
    for (s, p), count in first.items():
        a, b, c, d = s
        assert a <= b <= c <= d <= 10
        if c >= 7 and 17 <= c+d <= 19 and sum(s)+p[0] >= 31 and (c+d != 17 or p[0]):
            rejected[c, d] += 1
        else:
            left[s, p] = count
    prior = json.loads(gzip.decompress(DATA.with_name('disjoint-frontier72.json.gz').read_bytes()))
    ext = {(tuple(s), tuple(p)): len(sig) for (m, s, p, _), _, sig in prior if m == 46}
    assert len(ext) == 80 and len(set(first) & ext.keys()) == 55
    assert len(left) == 46 and set(left) <= ext.keys()
    print('Matched ticket exclusions by pair', sorted(rejected.items()))
    print('Remaining records', sum(left.values()), 'shapes', len(left),
          'earlier exterior signatures', sum(ext[q] for q in left))
    return left, ext


if __name__ == '__main__':
    test_counts()
