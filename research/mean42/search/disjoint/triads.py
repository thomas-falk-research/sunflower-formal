"""Count width-three projection sunflowers whose exterior equality is forced."""
from itertools import combinations
from collections import Counter
import csv
import sys
from verify_prices import original, good, generate, shape, score
from joint_check import possible

if not __debug__:
    raise RuntimeError("assertions required")

NAMES = ('11111', '11112', '11113', '11122', '11212', '12122')


def sample(name):
    f, raw = generate(name)
    gone = original(name)
    triples = [q for q in raw if len(q) == 3 and q not in gone]
    contact = {}
    for a, b in combinations(triples, 2):
        contact[frozenset([a, b])] = frozenset(i for i, s in enumerate(f) if not good(s, a, b))
    stats = Counter()
    examples = {}
    for a, b, c in combinations(triples, 3):
        if good(a, b, c):
            continue
        pairs = list(combinations((a, b, c), 2))
        witnesses = [contact[frozenset(p)] for p in pairs]
        if sum(map(bool, witnesses)) < 2:
            continue
        if any(possible(name, *p) is None for p in pairs):
            continue
        tag = 'one_seed' if set.intersection(*map(set, witnesses)) else 'multiple_seeds'
        stats[tag] += 1
        if tag not in examples or (len(a & b) < 2 and len(examples[tag][0] & examples[tag][1]) == 2):
            examples[tag] = (a, b, c)
    return f, len(raw) - len(gone), triples, contact, stats, examples


def check_example(name, f, abc):
    # All three pairs really can occur separately with the five seeds.
    for a, b in combinations(abc, 2):
        h = possible(name, a, b)
        rows = f + (a | {16}, b | {17-h})
        assert len(set(rows)) == 7 and all(good(*r) for r in combinations(rows, 3))
        assert all(not (s := shape(r)) or score(s) >= score(name)
                   for r in combinations(rows, 5))
    # These five partitions exhaust the equality types of three slots.
    for lab in [(0,0,0), (0,0,1), (0,1,0), (0,1,1), (0,1,2)]:
        rows = f + tuple(a | {16 + z} for a, z in zip(abc, lab))
        assert any(not good(*r) for r in combinations(rows, 3))


def main():
    w = csv.writer(sys.stdout, lineterminator='\n')
    w.writerow(['type', 'pool', 'width3', 'forced_by_one_seed', 'need_multiple_seeds',
                'total', 'example_masks'])
    for name in NAMES:
        f, n, triples, adj, stats, examples = sample(name)
        for abc in examples.values():
            check_example(name, f, abc)
        which = examples.get('multiple_seeds', examples.get('one_seed', ()))
        w.writerow([name, n, len(triples), stats['one_seed'], stats['multiple_seeds'],
                    stats.total(), ' '.join(str(sum(1<<i for i in r)) for r in which)])
        sys.stdout.flush()


if __name__ == '__main__':
    main()
