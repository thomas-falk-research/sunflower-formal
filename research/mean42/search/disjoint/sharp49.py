"""Check the equality example directly and try every one-row extension."""
import argparse
import ast
from collections import Counter
from itertools import combinations
from pathlib import Path

from tickets import catalogue

if not __debug__:
    raise RuntimeError('assertions required')


def family():
    root=frozenset(range(4))
    rows=[root]
    for x in range(4):
        rows.append(root-{x}|{4 if x in (0,3) else 5})
    for a,b,u in ((1,2,5),(0,3,4)):
        rows.extend(frozenset((a,b,u,t)) for t in (6,7))
    for x in range(4):
        offset=8 if x in (0,3) else 14
        for t in catalogue[71]:
            rows.append(frozenset([x]+[offset+i for i in t]))
    return rows


def sunflower(a,b,c):
    return a&b==a&c==b&c


def verify(file):
    rows=family()
    assert all(len(a)==4 for a in rows) and len(set(rows))==len(rows)==49
    assert set().union(*rows)==set(range(20))
    if file:
        output=file.read_text().split('=')[1].split(':')[0]
        data=ast.literal_eval(output.strip().replace(';',','))
        assert len(data)==49 and all(len(t)==4 for t in data)
        assert set(map(frozenset,data))==set(rows)
        print('All rows agree with the Coq witness up to order')
    tested=0
    for a,b,c in combinations(rows,3):
        assert not sunflower(a,b,c)
        tested+=1
    hist=Counter(sum(not a.isdisjoint(b) for b in rows) for a in rows)
    assert hist=={26:40,28:4,39:4,49:1}
    print('Triple checks',tested,'meetings',sorted(hist.items()))
    assert tested==18424
    for w in range(64):
        side={i for i in range(6) if w>>i&1}
        assert any(t<=side or t.isdisjoint(side) for t in catalogue[71])
    print('Every two-coloring of the six points has a monochromatic triple')
    # Only the intersection with the current support matters. Up to four
    # unused labels may be new, and one fresh representative suffices per trace.
    pairs=[(a,b,a&b) for a,b in combinations(rows,2)]
    trials=Counter()
    for n in range(5):
        for t in combinations(range(20),n):
            z=frozenset(t)|frozenset(range(20,24-n))
            assert len(z)==4
            if z in rows:
                continue
            assert any(a&z==b&z==core for a,b,core in pairs),z
            trials['disjoint' if z.isdisjoint(rows[0]) else 'meeting']+=1
    assert trials=={'disjoint':2517,'meeting':3630}
    print('One-row extensions rejected by direct sunflower tests',trials)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coq',type=Path)
    verify(parser.parse_args().coq)
