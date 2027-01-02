# A family of 71 would have maximum meeting count 45

[Exact45.v](Exact45.v) proves `cap45_at71` and `exact45_at71` for
any sunflower-free family of 71 distinct four-sets. The meeting count
includes the row itself. Equivalently, the disjointness graph would
have minimum degree exactly 26. The [upper bound on the family size](Bound71.md)
remains 71. A proof of `GAtMost 4 70` still needs the premise of
`g4_70_of_no45` or another argument.

## What changes when one row is removed from the demand

[Cap46.v](Cap46.v) gives an upper bound of 46 for every row. The
[degree argument](ThresholdNine.md) forces some row to meet at least
45. It suffices to exclude any root meeting 46 at order 71.

One such root would have 25 disjoint neighbors. The first tests in
[Shapes71.v](Shapes71.v) still work with 25. In particular the earlier
score-47 argument at order 72 also had 25 disjoint neighbors, and its
two-group estimate was stated in terms of the demands. The same
[profile table](TopPair46.v) therefore reduces the problem to 86 shapes.

For singleton groups of sizes x and y, let L be the total of the other
two singleton counts and their exact pair count. For the subsequent
tests require L ≥ z, where z = 31 − x − y. Also require a positive
complementary pair count when z ≥ 14. There are at least 25 + z rows
avoiding the two chosen points. The required prices in [Groups71.v](Groups71.v)
are strictly below these demands.

| Chosen sizes | z | Full cover must cost less than |
|---|---:|---:|
| 7 and 9 | 15 | 40 |
| 7 and 10, or 8 and 9 | 14 | 39 |
| 8 and 10, or 9 and 9 | 13 | 38 |
| 9 and 10 | 12 | 37 |

[Reprice71.v](Reprice71.v) checks both [pair tables](Pair46.md)
using the same rule for incompatible four-point tickets. It checks
20 alternatives relative to the original tables, including four for
sizes seven and nine. The [independent replay](check_exact45.py)
checks all 12,129 selected plans and 2,250,929 traces.
[Detailed counts](../../results/disjoint-exact45-counts.txt).

The reductions from 86 to 46 and from 16 to seven use these revised
prices. The intervening exterior checks and the final seven searches
only require the root and its 46 meeting rows. They apply without
changing their inputs. This closes the score-46 case at order 71.

## Verification

Run `bash source_exact45.sh` with Coq 8.18.0. It builds from source,
starting with the [recursive bound of 72](Bound72.md), and checks the
later modules incrementally on the same build. The [kernel log](../../results/disjoint-exact45-kernel.log.gz)
covers the [four new modules](../../results/disjoint-exact45-objects.csv)
with 521 previously checked library paths. The [declaration report](../../results/disjoint-exact45-review.txt)
covers 21 statements. The [controls](../../results/disjoint-exact45-tests.txt)
compile four originals and reject six mutations. [review_exact45.py](review_exact45.py)
checks the recorded results, including the conditional statement for 70.
