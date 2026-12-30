"""Ordinary sets and a direct pair count, independent of column saturation."""
from itertools import combinations, product
from tickets import catalogue

if not __debug__:
    raise RuntimeError("assertions required")


def check_columns():
    failed = set()
    scores = {}
    for i, K in enumerate(catalogue):
        if len(K) < 8:
            continue
        support = set().union(*K)
        fresh = set(range(max(support) + 1, max(support) + 4))
        count = best = 0
        for B in K:
            thin = [A for A in K if len(A & B) <= 1]
            assert thin
            if set.intersection(*map(set, thin)):
                failed.add(i)
            # E consists of the three available points in e. All labels
            # outside the singleton support are interchangeable here.
            for v in combinations((support - B) | fresh, 3):
                E = set(v)
                total = 0
                for q in combinations(E, 2):
                    Q = set(q)
                    choices = sum(all((set(p) | Q) & t for t in K)
                                  for p in combinations(B, 2))
                    used = sum(t & E == Q for t in K)
                    assert used <= 3
                    total += min(3 - used, choices)
                count += 1
                best = max(best, total)
        scores[i] = best
        assert len(K) + best + 2 < 19
        print('Tag', i, 'size', len(K), 'tests', count, 'grid upper', best,
              'disjoint degree upper', len(K) + best + 2)
    assert scores == {67: 6, 68: 5, 69: 6, 70: 4, 71: 3}
    # Strengthening the one-label test to the entire size-eight layer fails.
    assert failed == {67, 69}
    print('Failed stronger one-label test', sorted(failed))


def canonical(w):
    return min(a[k:] + a[:k] for k in range(5) for a in (w, w[::-1]))


def check_sides():
    feasible = [w for w in product((1, 2, 3), repeat=5)
                if all(w[i] + w[i-1] <= 4 for i in range(5))]
    shapes = set(map(canonical, feasible))
    excluded = {(2, 2, 2, 2, 2), (1, 1, 3, 1, 3), (1, 2, 2, 1, 3), (1, 2, 2, 2, 2)}
    remaining = shapes - excluded
    assert len(shapes) == 12 and len(remaining) == 8
    for a, b, c, d, e in feasible:
        w = canonical((a, b, c, d, e))
        if c == 3 and max(a, e) < 3 and min(a, e) == 1:
            assert w in remaining
        if 3 not in w and w in excluded:
            assert a == b == 2 or d == e == 2
        if w == (1, 2, 2, 2, 2):
            assert sum(3 * ((b == 2) + (d == 2)) for a,b,c,d,e in
                       [(w[i:] + w[:i]) for i in range(5)]) == 24
    print('Feasible', len(feasible), 'orbits', len(shapes), 'sufficient choices',
          *(''.join(map(str,w)) for w in sorted(remaining)))
    good = bad = 0
    for u in product(range(2), repeat=5):
        if any(u[i] and u[i-2] for i in range(5)):
            continue
        good += 1
        counts = [u[i] * u[i-1] for i in range(5)]
        assert sum(u) <= 1 + sum(counts)
        if sum(u) > 1 + sum(counts[1:]):
            bad += 1
    assert good == 11 and bad == 1
    assert 5 * 18 - 69 <= 24 < 5 * 19 - 69 == 26
    print('Masks', good, 'failures without wraparound', bad,
          'load floor at degree 18 and 19', 21, 26, 'against 24')


if __name__ == '__main__':
    check_columns()
    check_sides()
