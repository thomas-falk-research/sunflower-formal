"""Literal transversal counts for the three residual seven-triple systems."""
from itertools import combinations
from tickets import candidates, catalogue, cov

if not __debug__:
    raise RuntimeError("assertions required")


def degree(C):
    return max((sum(x in t for t in C) for x in set().union(*C)), default=0)


def check():
    for i, loss, plain, forced, ceiling in [(59, 1, 2, 3, 30),
                                             (60, 3, 1, 3, 32),
                                             (65, 1, 2, 3, 30)]:
        A = catalogue[i]
        X = set().union(*A)
        small = [t for t in A if not t & {5, 6}]
        S = set().union(*small)
        assert small and not cov(small, 1)
        projections = [set(v) for r in [1, 2] for v in combinations(X, r)
                       if set(v) & S and all(not (a & b == a & set(v) == b & set(v))
                                             for a, b in combinations(A, 2))]
        assert len(projections) == loss
        assert all(len(p) == 2 and any(p <= t for t in A) for p in projections)
        pairs = cov(small, 2)
        free = [p for p in pairs if all(p & t for t in A if t <= S | {5})]
        assert (len(free), len(pairs) - len(free)) == (plain, forced)
        worst = {}
        count = 0
        unmarked = []
        for d in range(13, 17):
            worst[d] = 0
            for j, B in enumerate(catalogue):
                if not 0 <= d - 7 - len(B) <= loss:
                    continue
                bills, coarse = [], []
                for q, y, r, n in candidates(j):
                    if r < 2:
                        continue
                    C = [p for p in cov(B, r) if not p & q]
                    assert n == len(C) and not any(
                        not p & q for l in range(r) for p in cov(B, l))
                    cost = d * (1 + len(q)) - y
                    unit = plain * n + forced * degree(C)
                    # Try every position for label 5 in B, including absent.
                    literal = max(sum(all(t & p or (5 in t and z in u)
                                          for t in A if t <= S | {5})
                                      for p in pairs for u in C)
                                  for z in set().union(*B) | {-1})
                    assert literal == unit
                    bills.append(cost + (unit if r == 2 else 0))
                    coarse.append(cost + (len(pairs) * n if r == 2 else 0))
                assert min(bills) < 35
                count += 1
                worst[d] = max(worst[d], min(bills))
                if min(coarse) >= 35:
                    unmarked.append((d, j, min(coarse)))
        print('Tag', i, 'projection loss', loss, 'cover counts', plain, forced,
              'tests', count, 'worst by degree', worst)
        print('Without marked point', len(unmarked), 'failures, first', unmarked[:1])
        assert max(worst.values()) == ceiling and unmarked


if __name__ == '__main__':
    check()
