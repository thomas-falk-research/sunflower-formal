# Two large singleton groups at order 76

## Status at 86fc3e35

**Update.** [The proof of the bound of 75](Bound75.md) now includes the
transport step described below. The following records the earlier split.

The [unconditional Coq bound](Bound76.md) is 76. Two results point
toward 75.

* [Trace76.uncovered76](Trace76.v) forces a 49-meeting root and two
  singleton groups evading three cover tests in any counterexample of
  size 76.
* [OrbitSound49.all_matchings49](OrbitSound49.v) proves that every
  partial identification between the two six-point models reaches a
  representative with a valid cover in a finite bit-mask calculation.

The following argument explains why the two results should be
incompatible. The remaining Coq obligation at this checkpoint is
transport between the two representations. In particular **no
unconditional bound of 75 is claimed here**.

## A 49-meeting root is necessary

Assume there are 76 distinct four-sets with no three-petal sunflower,
including one with empty core. If no member meets 49 rows (itself
included), [meeting49](Meeting49.md) gives a maximum of 48. The
disjointness graph then has minimum degree 28. Its total degree is at
least 2,204 by [average47](Average47.md).

The [degree calculation](Floor76.v) leaves four units of excess on an
eight-position frame. The two opposite common neighborhoods in the
completion argument each have size at least eight. On a maximum full
frame with excess S, the [upper charge](Charge76.v) on the whole
graph is at most 24 + 6 S ≤ 48. Required excess is at least
2,204 − 76 × 28 = 76. Thus no full frame exists. This forces
[five groups](Groups76.v). The [path and capacity test](Prices76.v)
rejects every profile. [Order76.forced_root76](Order76.v) follows.

This argument depends on the size of the family. The unrestricted
[49-row equality example](Sharp49.md) rules out a universal bound of 48.

## Load on the other rows

Write R = {a,b,c,d}. Let A denote the triples left after deleting a
from rows meeting R exactly at a. Define B, C, D in the same way.
These are intersecting sunflower-free triple systems. Write H for
the rows disjoint from R and V for all rows avoiding a and b.
The rows of V meeting R have traces {c}, {d}, or {c,d}.

[TopPair49.v](TopPair49.v) and [TwoSizes49.v](TwoSizes49.v) put a root
meeting 49 rows in an order with |C| ≥ 6 and the following bounds.
There are no prior wedge, fan or square exclusions in this computation.

| Group sizes | Required meetings in V | Labeled records at 49 before overlap tests |
| --- | ---: | ---: |
| 9, 9 | 18 | 123 |
| 9, 10 | 15 | 2,810 |
| 10, 10 | 14 | 30,155 |

At order 76, |H| = 27 and |V| ≥ 41. The tests use only |H| ≥ 26 and
|V| ≥ 40. Those two weaker inequalities hold already at order 75
**if** a 49-meeting root exists.

## Counting covers

Let S be the union of the supports of A and B. A row of V is
constrained by its trace w on S. For each triple x of A and y of B,
the equality

    x ∩ y = x ∩ w = y ∩ w

would give a sunflower with the two attached rows. The rows are
distinct because their membership in {a,b} differs. A trace surviving
this test is allowed to use fresh points to fill the row.

A ticket is a nonempty subset of S of size at most four. It covers
any row containing it. Global capacities for ticket sizes 1, 2, 3, 4
are 20, 6, 2, 1. For each ticket subtract the known rows through it
in the two singleton groups. They lie outside V. This gives a bound
on the number of rows in V covered by that ticket. Summing these
bounds is safe even when several tickets cover one row.
[PayPair49.v](PayPair49.v) proves this accounting on actual families.

Three tests suffice in the finite calculation.

1. Cover every surviving trace of size at most four at cost at most 39.
2. Cover every surviving trace of size at most three at cost strictly
   below the required meetings in V. Every row of V meeting R has a
   trace of size at most three since S is disjoint from R.
3. Allow the empty trace. Every surviving nonempty trace must have
   size three, and their cover costs at most two.

### Why the third test suffices

At most two rows of V meet S. At least one of the six or more rows
at c therefore avoids S. Every other triple of C meets its triple.
A row at c touching S would have its entire exterior triple in S,
a contradiction. Consequently C avoids S.

A row of H missing S must meet every triple of C. Otherwise it,
a missed row at c and any row at a would be pairwise disjoint.
The rows at c themselves meet all triples of C because C is
intersecting. [Transversal23.transversal23](Transversal23.v) bounds
the size of any regular four-set family hitting every triple of an
intersecting sunflower-free triple system G with at least six members
by |G| + 23. The proof computes covers for all 33 relevant types in
the proved triple census. Applying this to the union of the rows at
c with the rows of H missing S leaves at most 23 of the latter.
[Residual49.rare_trace49](Residual49.v) gives |H| ≤ 23 + 2 = 25,
contradicting 26.

## Finite checks and the transport obligation

The [triple census](../../proof/TripleCensus.v) has one entry each
of size nine and ten. Both have six points. Their automorphism groups
have orders six and sixty respectively. Fix the left model. Take any
subset of its six labels as the shared points of the right model,
give its other points consecutive new labels and try all bijections.
After removing identical right systems this gives 9,216 placements,
with some further equivalences still present.

| Group sizes | All traces | Short traces | Empty trace allowed | Total |
| --- | ---: | ---: | ---: | ---: |
| 9, 9 | 7,130 | 540 | 10 | 7,680 |
| 9, 10 | 731 | 36 | 1 | 768 |
| 10, 10 | 767 | 0 | 1 | 768 |
| Total | 8,628 | 576 | 12 | 9,216 |

[pair49.py](pair49.py) writes a [certificate](../../results/disjoint-pair49.json).
[check_pair49.py](check_pair49.py) generates labelings by transpositions
and checks each uncovered trace by bucketing ordinary sets. Both
enumerations are external. The comparison with [Coq output](PrintPair49.v)
uses all 72 decoded catalogue entries and all 7,495 eligible local
profiles before singleton losses.

For the [Coq computation](PairOrbit49.v) instead give each right label
its left partner or the value 6 for a fresh point. For each size pair
there are ∑ₖ binom(6,k)² k! = 13,327 such partial identifications.
[orbit49.py](orbit49.py) produces [488 representatives](OrbitData49.v),
411, 59 and 18 respectively. Coq checks that permutations preserving
the displayed systems cover every matching, and that the cover tests
hold on every representative. The fresh points in this calculation
are 6 + i for unmatched right positions i.

To finish the argument inside Coq one must map the two actual
singleton systems to these models simultaneously, respect every
shared label when moving along the orbit, and pull the mask tickets
back to the original family. This includes preserving the counted
incidences in the two singleton groups and proving that the trace
of each actual row is among the tested masks. None of the external
classification counts is a premise of either Coq result.

## Reproduction

Run `bash source_trace76.sh` here for source builds, recursive checks,
76 assumption reports, the independent enumeration and negative controls.
Use `python3 review_trace76.py --rebuilt DIR` on the resulting directory
with Coq 8.18.0 and OCaml 4.14.1. The joined imports cover a wider set of
graph modules than the recursive dependency checks.

| Check | Arbitrary families | Finite models |
| --- | --- | --- |
| Kernel | [449 libraries](../../results/disjoint-trace76-kernel.log.gz) | [199 libraries](../../results/disjoint-orbit49-kernel.log.gz) |
| Objects | [234 project modules](../../results/disjoint-trace76-objects.csv) | [Three project modules](../../results/disjoint-orbit49-objects.csv) |
| Assumption reports | [64](../../results/disjoint-trace76-review.txt) | [12](../../results/disjoint-orbit49-review.txt) |
| Joint imports | [262 modules](../../results/disjoint-trace76-joined.txt.gz) | [265 modules](../../results/disjoint-orbit49-joined.txt.gz) |
| Tests | [Projections, covers and controls](../../results/disjoint-trace76-tests.txt) | [Orbit counts and controls](../../results/disjoint-orbit49-tests.txt) |

Intermediate recursive logs are available for [TwoSizes49](../../results/disjoint-twosizes49-kernel.log.gz)
and [Order76](../../results/disjoint-order76-kernel.log.gz).
