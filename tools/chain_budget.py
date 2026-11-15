#!/usr/bin/env python3
"""Exact experiments for an UNPROVED additive greedy-link budget.

No upper bound for arbitrary sunflower-free families is asserted. The circuit
represents the repository's Abbott--Hanson--Sauer substitution tower, avoiding
enumeration of its 10**((3**depth-1)//2) members. All counts use integers.
Run `python3 tools/chain_budget.py --depth 4 --self-test`.
"""

import argparse
from fractions import Fraction
from itertools import combinations
import json


SEED = (
    (0, 1, 2), (0, 1, 3), (0, 2, 4), (1, 3, 4), (2, 3, 4),
    (1, 2, 5), (0, 3, 5), (2, 3, 5), (0, 4, 5), (1, 4, 5),
)


class Tower:
    """Condition a sum/product circuit on inclusion of selected points.

    Leaves have disjoint point labels. A node chooses one seed triple and
    independently chooses one member of each of those three child families.
    Distinct seed triples give disjoint families, so addition counts exactly.
    """

    def __init__(self, depth, start=0):
        self.depth = depth
        self.start = start
        self.required = False
        self.children = [] if depth == 0 else [
            Tower(depth - 1, start + i * 6 ** (depth - 1)) for i in range(6)
        ]

    def include(self, point):
        assert self.start <= point < self.start + 6 ** self.depth
        self.required = True
        if self.children:
            width = 6 ** (self.depth - 1)
            self.children[(point - self.start) // width].include(point)

    def counts(self):
        """Return count and inclusion counts for every as-yet unselected point."""
        if not self.children:
            return 1, {} if self.required else {self.start: 1}
        child_counts = [child.counts() for child in self.children]
        required = {i for i, child in enumerate(self.children) if child.required}
        total = 0
        multipliers = [0] * 6
        for triple in SEED:
            if not required.issubset(triple):
                continue
            a, b, c = triple
            na, nb, nc = [child_counts[i][0] for i in triple]
            total += na * nb * nc
            multipliers[a] += nb * nc
            multipliers[b] += na * nc
            multipliers[c] += na * nb
        marginals = {
            point: count * multipliers[i]
            for i, (_, counts) in enumerate(child_counts)
            for point, count in counts.items()
            if count * multipliers[i]
        }
        return total, marginals


def circuit_chain(depth):
    tower = Tower(depth)
    initial = 10 ** ((3 ** depth - 1) // 2)
    rows = []
    previous_degree = initial
    for _ in range(3 ** depth):
        count, degrees = tower.counts()
        assert count == previous_degree and degrees
        # Deterministic tie rule: least point label.
        point = max(degrees, key=lambda p: (degrees[p], -p))
        degree = degrees[point]
        assert 0 < degree <= count
        rows.append((count, degree, point))
        tower.include(point)
        previous_degree = degree
    count, degrees = tower.counts()
    assert count == 1 and not degrees
    product = Fraction(1)
    for count, degree, _ in rows:
        product *= Fraction(count, degree)
    assert product == initial
    return rows


def predicted_ratios(depth):
    """Independent closed recurrence proved in the accompanying research note."""
    if depth == 0:
        return [Fraction(1)]
    child = predicted_ratios(depth - 1)
    return [ratio for factor in (Fraction(2), Fraction(5, 2), Fraction(2))
            for ratio in [factor * child[0], *child[1:]]]


def explicit_tower(depth, start=0):
    """Independent materialized construction, limited to depth <= 2."""
    assert 0 <= depth <= 2
    if depth == 0:
        return [1 << start]
    children = [explicit_tower(depth - 1, start + i * 6 ** (depth - 1))
                for i in range(6)]
    return [a | b | c for i, j, k in SEED
            for a in children[i] for b in children[j] for c in children[k]]


def explicit_chain(family):
    rows = []
    while family != [0]:
        support = 0
        for member in family:
            support |= member
        degrees = {p: sum(bool(a & (1 << p)) for a in family)
                   for p in range(support.bit_length()) if support & (1 << p)}
        point = max(degrees, key=lambda p: (degrees[p], -p))
        rows.append((len(family), degrees[point], point))
        bit = 1 << point
        family = [a ^ bit for a in family if a & bit]
    return rows


def no_sunflower(family):
    return all(not (a & b == a & c == b & c)
               for a, b, c in combinations(family, 3))


def self_test():
    comparisons = 0
    for depth in range(3):
        family = explicit_tower(depth)
        assert len(set(family)) == len(family)
        assert all(a.bit_count() == 3 ** depth for a in family)
        assert circuit_chain(depth) == explicit_chain(family)
        # Check ALL conditioned subsets of up to three points at depth 1,
        # and every singleton/pair at depth 2, with an independent bit test.
        for size in range(1 + (3 if depth == 1 else 2 if depth == 2 else 1)):
            for points in combinations(range(6 ** depth), size):
                node = Tower(depth)
                mask = sum(1 << p for p in points)
                for point in points:
                    node.include(point)
                expected_family = [a for a in family if a & mask == mask]
                expected = {
                    p: sum(bool(a & (1 << p)) for a in expected_family)
                    for p in range(6 ** depth) if p not in points
                }
                expected = {p: count for p, count in expected.items() if count}
                count, degrees = node.counts()
                assert count == len(expected_family) and degrees == expected
                comparisons += 1
    assert no_sunflower(explicit_tower(1))
    # Negative controls exercise the sunflower detector separately.
    assert not no_sunflower([1, 2, 4])
    assert not no_sunflower([3, 5, 9])
    print(json.dumps({"self_test": "passed", "conditioned_differential_cases": comparisons}))


def exhaustive_graphs(ground=6):
    """Every nonempty 3-sunflower-free graph on six labelled points."""
    edges = [sum(1 << p for p in pair) for pair in combinations(range(ground), 2)]
    accepted = 0
    worst = Fraction(0)
    witness = None
    for bits in range(1, 1 << len(edges)):
        family = [edge for i, edge in enumerate(edges) if bits & (1 << i)]
        if not no_sunflower(family):
            continue
        accepted += 1
        average = sum((Fraction(n, d) for n, d, _ in explicit_chain(family)), Fraction(0)) / 2
        if average > worst:
            worst, witness = average, family
    return {"ground": ground, "uniformity": 2, "families_checked": (1 << len(edges)) - 1,
            "sunflower_free": accepted, "max_average_loss": str(worst), "witness": witness}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--graphs", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.depth <= 5:
        parser.error("depth must be between 1 and 5 (bounded research experiment)")
    if args.self_test:
        self_test()
    for depth in range(1, args.depth + 1):
        rows = circuit_chain(depth)
        ratios = [Fraction(n, d) for n, d, _ in rows]
        average = sum(ratios, Fraction(0)) / len(rows)
        assert ratios == predicted_ratios(depth)
        assert average == Fraction(9, 2) - Fraction(7, 2) * Fraction(2, 3) ** depth
        assert max(ratios) == Fraction(5, 2) * 2 ** (depth - 1)
        print(json.dumps({"depth": depth, "uniformity": 3 ** depth,
                          "ground": 6 ** depth, "members": rows[0][0],
                          "max_loss": str(max(ratios)), "average_loss": str(average),
                          "average_loss_decimal": float(average),
                          "chain": [{"size": n, "degree": d, "point": p} for n, d, p in rows]}))
    if args.graphs:
        print(json.dumps({"exhaustive_graphs": exhaustive_graphs()}))


if __name__ == "__main__":
    main()
