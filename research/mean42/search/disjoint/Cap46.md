# A row can meet at most 46 rows in a family of size at least 69

[Cap46.cap46_at69](Cap46.v) proves this for any sunflower-free family
of distinct four-sets. The count includes the row itself. This removes
score 47 from the [previous window](Window69.md). The family size
hypothesis is essential to the proof. The [unrestricted example](Sharp49.md)
has a row of score 49.

| Order | Possible largest meeting count | Disjoint degree of every row is at least |
|---:|---:|---:|
| 69 | 44, 45 or 46 | 23 |
| 70 | 44, 45 or 46 | 24 |
| 71 | 45 or 46 | 25 |

The upper bound on the family size is [71](Bound71.md).
`g4_68_of_three_scores` is conditional. Its premise still requires
excluding the three indicated scores at order 69. The table gives
necessary conditions only. The [next reduction](Exact45.md) excludes
score 46 at order 71.

## How the score-47 proof works at 69

Suppose R meets 47 members of a family of size n ≥ 69. For two points
a and b of R, let x ≤ y be their singleton counts. For the other two
points c and d of R, put L = s_c + s_d + p_cd, using the exact pair
count. Let V consist of the rows avoiding a and b. Then
|V| = n − 47 + L ≥ 22 + L.

[MaxPairs69.v](MaxPairs69.v) checks that, after some ordering of R,
at least one of three tests applies. [Cap46.v](Cap46.v) transfers the
result to families, including the permutations of the six pair counts.

* If x and y are at least nine, ask for L ≥ 15, 13 or 12 for totals
  18, 19 or 20 respectively. The last demand raises the old minimum
  of 11 by one. Then |V| ≥ 34 + (20 − x − y), so the earlier
  [large-pair bound](Link47.v) applies even with only 22 outside rows.
* For totals 17 and 18, ask for L ≥ 15 and 14 respectively, with
  x ≥ 7. At total 17 also require p_cd ≥ 1. [DemandAt69.v](DemandAt69.v)
  excludes these cases by the two-group covers below.
* The other cases are among [six exterior searches](Six47.v) that
  only use the meeting count. They carry over without a change in demand.

## The larger group saves one place

A cover may charge all rows of V, those meeting R, just the pair
cell, or the rows of V meeting the joint exterior support S. In this
last case a cover of cost t gives |V| ≤ 34 + t by [MissTickets.v](MissTickets.v).
The 20 such plans have t ≤ 3. To save a place, [SecondGroup.v](SecondGroup.v)
proves the entire exterior support of the second singleton group is
contained in the simultaneous coordinates. This lets us work from the
larger group b, whose size is at least nine even when x = 7.

Since |V| ≤ 37, there is a row W through a avoiding b that meets R
in at least two points. Otherwise the rows through b, the singleton
cell at a, and V would cover all rows with at most 20 + 10 + 37 = 67.
The at most two exterior points of W cannot meet all the exterior
triples of the larger group. A singleton row through b is therefore
disjoint from W as well as from every row in V missing S. This gives
|V| + 1 ≤ 34 + t. In particular a cost of three suffices to contradict
a demand of 37, and a cost of two suffices at 36.

[PriceAt69.v](PriceAt69.v) also checks full covers against the lower
demands, using [incompatible pairs of tickets](Pair46.md). The
independent replay tests replacements for all 42 original full covers
whose undiscounted prices meet or exceed the new demand. Sixteen use
the short traces, 16 use the complementary pair and ten retain the full
tickets in a new ordering. Seven of those ten need a singleton witness
in that ordering. The Coq checker accepts an original plan directly
if its own ordering already works.

## Verification

Run `bash source_cap46.sh` from this directory with Coq 8.18.0.
The [incremental kernel check](../../results/disjoint-cap46-kernel.log.gz)
loads 502 previously checked libraries from the same paths as the
size proof and checks [five additional modules](../../results/disjoint-cap46-objects.csv).
The [assumption audit](../../results/disjoint-cap46-review.txt) covers
23 declarations. The [controls](../../results/disjoint-cap46-tests.txt)
recompile four modules and reject six changes.

The [independent replay](check_cap46.py) checks 176,100 labelled
records at score 47. It counts 65 records across the six exterior
shapes after the two types of pair tests. It also checks all
272,823 overlaps, 3,926 plans and 748,839 original traces, followed
by 10,403 traces in the replacement plans. [Counts](../../results/disjoint-cap46-counts.txt).
