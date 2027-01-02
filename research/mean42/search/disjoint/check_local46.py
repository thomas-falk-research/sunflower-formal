"""Replay orders 73 and 72 using local covers for every exterior signature."""
import argparse
import ast
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import gzip
import json

from check_frontier73 import DATA, check_exterior, check_pairs, profiles

if not __debug__:
    raise RuntimeError('assertions required')


def read_bases():
    source = Path(__file__).with_name('LocalBases46.v').read_text()
    raw = source.split('list (nat*Family) := ')[1].split('].')[0]+']'
    bases = ast.literal_eval(raw.replace(';', ','))
    assert [(n, len(b)) for n, b in bases] == [(10, 8), (7, 5), (8, 6)]
    return [(n, tuple(frozenset(t) for t in b)) for n, b in bases]


def valid(n, rows):
    assert all(len(r) == 4 and 0 in r and len(r & set(range(4))) >= 2 for r in rows)
    assert all(r <= set(range(n)) for r in rows)
    assert len(set(rows)) == len(rows)
    assert all(not (x & y == x & z == y & z) for x, y, z in combinations(rows, 3))
    if sum({0, 4} <= r for r in rows) < 2:
        return False
    # Use actual three-element tails with up to three fresh points.
    for tail in combinations(range(4, n+3), 3):
        w = frozenset(tail) | {0}
        if 4 in w or {5, 6} <= w:
            continue
        if not any(x & w == y & w == x & y for x, y in combinations(rows, 2)):
            return False
    return True


def witness(f, q, bases):
    m, s, p, _ = q
    assert m == 46
    support = sorted(set().union(*f)-set(range(4)))
    for index, (n, rows) in enumerate(bases, 1):
        if len(support) < n-4:
            continue
        for root in permutations(range(4)):
            if s[root[0]] <= 6:
                continue
            for ext in permutations(support, n-4):
                label = root+ext
                if all(frozenset(label[i] for i in r) in f for r in rows):
                    assert len(set(label)) == n and s[label[0]] == 7
                    print('Local', index, s, p, 'names', label)
                    return index
    raise AssertionError('no local obstruction')


def run(path):
    bases = read_bases()
    for n, rows in bases:
        assert valid(n, rows)
        shorter = [valid(n, rows[:i]+rows[i+1:]) for i in range(len(rows))]
        assert not any(shorter)
    print('Verified three local obstructions and rejected all 19 single-row deletions')
    prev = json.loads(gzip.decompress(DATA.read_bytes()))
    costs = check_pairs(prev['rows'])
    for order, shapes, expected in [
            (73, prev['shapes'], (64, 7234, 4, 0)),
            (72, json.loads(gzip.decompress(DATA.with_name('disjoint-frontier72.json.gz').read_bytes())),
             (97, 16834, 5, 0))]:
        seen = Counter()

        def match(f, q, _):
            seen[witness(f, q, bases)] += 1
            return 0

        print('Order', order)
        pending = profiles(path, costs, order=order)
        check_exterior(shapes, pending, costs, match, expected)
        assert seen == {1: 75-order, 2: 1, 3: 1}
        print('Order', order, 'all signatures locally covered', expected[1]+expected[2],
              'including mixed covers', sorted(seen.items()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coq', type=Path, required=True)
    run(parser.parse_args().coq)
