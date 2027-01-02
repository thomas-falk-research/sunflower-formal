"""Emit the order-74 pair certificates. All placements and costs are rechecked in Coq."""
from collections import Counter, defaultdict
import gzip
from itertools import combinations
import json
from pathlib import Path
import sys

from demands47 import SIZES
from frontier73 import OUT, aut, catalogue, mask, price

if not __debug__:
    raise RuntimeError('assertions required')


def listing(v):
    return '['+';'.join(map(str, v))+']'


def ticket(i, j, t):
    n = len(set().union(*catalogue[i]))
    assert len(t) == 6 and n == (7 if i in (59, 67) else 6)
    t = [x if x < n else 7 for x in t]
    names = [a if a < 7 else 7+k for k, a in enumerate(t)]
    g = tuple(map(mask, catalogue[i]))
    h = tuple(mask(names[x] for x in r) for r in catalogue[j])
    points = sorted(set(range(n)) | set(names))
    pairs = [(a, b, a & b) for a in g for b in h]
    tickets = []
    for size in range(1, 5):
        for r in combinations(points, size):
            w = mask(r)
            if not any(w & a == w & b == z for a, b, z in pairs):
                if not any(w & v == v for v in tickets):
                    tickets.append(w)
    small = len(g)+len(h) == 17
    if all(z for _, _, z in pairs):
        options = [('Rare73', 4, 4)]
    else:
        options = [('All73', 4, 41+small), ('Short73', 3, 14+small), ('Tiny73', 2, int(small))]
    for name, size, bound in options:
        cover = [x for x in tickets if x.bit_count() <= size]
        if sum(price(x, g+h) for x in cover) < bound:
            return name, '('+listing(t)+','+name+','+listing(str(v)+'%N' for v in cover)+')'
    raise AssertionError((i, j, t))


def render():
    plans = defaultdict(list)
    counts = Counter()
    for i, j, t, _, _ in json.loads(gzip.decompress(OUT.read_bytes()))['rows']:
        if (len(catalogue[i]), len(catalogue[j])) not in SIZES:
            continue
        k, term = ticket(i, j, t)
        counts[k] += 1
        plans[i, j].append(term)
    assert len(plans) == 15 and sum(map(len, plans.values())) == 3926
    print('Generated plans', sorted(counts.items()))
    yield '(** Generated with orbit73.py. Recheck all partial identifications and every trace. *)'
    yield 'From Coq Require Import List NArith.\nRequire Export PairOrbit73.\nImport ListNotations. Local Open Scope nat_scope.'
    for i in sorted({x for k in plans for x in k}):
        yield f'Definition autos73_{i} : list line73 := '+listing(listing(p[:-1]) for p in aut(i))+'.'
    for (i, j), rows in sorted(plans.items()):
        tag = f'73_{i}_{j}'
        yield f'Definition plans{tag} : list plan73_type := [\n '+ ';\n '.join(rows)+'].'
        yield f'Lemma orbits{tag} : orbit_check73 {i} {j} autos73_{i} autos73_{j} plans{tag}=true.'
        yield 'Proof. vm_compute;reflexivity. Qed.'
        yield f'Lemma finite{tag} : forallb (check_plan73 {i} {j}) plans{tag}=true.'
        yield 'Proof. vm_compute;reflexivity. Qed.'


if __name__ == '__main__':
    file = Path(__file__).with_name('OrbitData73.v')
    data = '\n'.join(render())+'\n'
    if sys.argv[1:] == ['--emit']:
        file.write_text(data)
    else:
        assert not sys.argv[1:] and file.read_text() == data
