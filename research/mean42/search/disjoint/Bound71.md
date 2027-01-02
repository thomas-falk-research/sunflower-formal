# Every 72 distinct four-sets contain a three-petal sunflower

[SeventyOne.v](SeventyOne.v) proves `g4_71 : GAtMost 4 71` and
`upper_bound_4_3_72 : UpperBound 4 3 72`. Three members must have
equal pairwise intersections, possibly empty. There is no restriction
on the support or the point degrees. This improves the [preceding
bound](Bound72.md) by one. Orders 71, 70 and 69 remain between this
theorem and the target of 68. The argument is specific to four-sets
and three petals.

## From a hypothetical family to seven shapes

Take 72 members of any larger sunflower-free family. At order 72,
[Score72.v](Score72.v) forces a member R meeting exactly 46 members,
including R. There are 26 disjoint members. For each of the four
points of R record the number of rows meeting R only at that point.
Also record the six exact pair counts in order 01, 02, 03, 12, 13, 23.
These ten counts, up to permuting the root, give a shape. The score
fixes the total number of triple cells occupied but leaves their
locations to be checked.

| Step | Shapes left | Reason |
|---|---:|---|
| [TopPair46](TopPair46.v) and [Shapes46](Shapes46.v) | 86 | Check the score table and transport every allowed ordering. Exclude two large groups or a pair satisfying the score-47 demands with at least 26 outside rows. |
| [Remaining46](Remaining46.v) | 46 | [Matched tickets](Pair46.md) rule out 40 shapes. |
| [TwentySix](TwentySix.v) | 26 | For 20 shapes the exterior search finds no base. |
| [Sixteen](Sixteen.v) | 16 | Ten more have a cover of insufficient capacity at point zero. |
| [SevenLeft](SevenLeft.v) | 7 | Nine have a size-seven and a size-nine group meeting the complementary demand. |
| [SeventyOne](SeventyOne.v) | 0 | Reorder each remaining root to start at a group of size six. |

The review of commit `b9f34b80` recommended repricing score 47 and
transporting the [order-72 experiment](Frontier72.md) to families.
The formal proof uses a different set of sufficient pair tests. The
[comparison](check_shapes46.py) starts with 350,235 labelled records.
After the first tests it counts 784 records across 86 shapes, of which
55 occur in the earlier list of 80. The 40 subsequent exclusions remove
the other 31 and nine more. All 604 records at the 46-shape stage have
shapes in the earlier list. The earlier search data serve only for
comparison. Coq derives coverage from the profile and orbit theorems.

## Why reordering helps

A singleton row through point zero consists of that point and an
exterior triple. An exterior pair can occur in at most two such rows,
since three distinct four-sets containing the same triple give a
sunflower. A row already present through zero and that exterior pair
uses one of these two places. A list of pairs that covers all possible
exterior triples therefore bounds the group size by the sum of the
remaining capacities.

[FinalSearch46.v](FinalSearch46.v) gives the seven choices below.
The order lists the old indices in their new order. Counts are shown
before the change. A three-cell search keeps the three pair cells
through the chosen point, with multiplicity three in each cell.
A full search also checks the other pairs and all compatible choices
of triple cells.

| Singletons | Pairs | Order | Search | Bases | Signatures |
|---|---|---|---|---:|---:|
| 5,6,6,6 | 333333 | 1023 | Three cells | 18 | 6 |
| 6,6,6,6 | 233333 | 2013 | Three cells | 18 | 6 |
| 6,6,6,6 | 333333 | 0123 | Three cells | 18 | 6 |
| 6,6,6,10 | 222322 | 1023 | Full | 2 | 2 |
| 6,6,6,10 | 232322 | 0123 | Full | 66 | 34 |
| 6,6,6,10 | 330333 | 1023 | Three cells | 18 | 6 |
| 6,6,6,10 | 332322 | 0123 | Full | 46 | 30 |

[Finish46.v](Finish46.v) proves that each requested cell really has
the stated size, including when other cells are omitted. The walk
soundness theorem only needs inclusion of the selected tasks. The
last proof permutes both singleton and pair counts, then transports
the entire family to the new point names. The [set-based replay](check_g71.py)
counts 186 bases and 90 signatures summed across the seven tests.
Every cover costs at most five. Each group needs six rows.

## Verification

Run `bash source_g71.sh` in this directory with Coq 8.18.0. The script
starts a fresh build from source and includes the preceding checks.
The saved checks use the [recursive proof of the bound 72](Bound72.md),
the [score reduction](Score72.md) and [two-group tests](Pair46.md).
Two incremental kernel checks cover [the table and its transfer](../../results/disjoint-table46-kernel.log.gz)
and [nine further modules](../../results/disjoint-g71-kernel.log.gz).
[review_g71.py](review_g71.py) compares the loaded paths, checked
libraries, source files and object digests. The final check loads
516 libraries, including 301 project modules. These are cumulative
counts. The two kernel invocations check 11 new modules between them.

* [11 object digests](../../results/disjoint-g71-objects.csv) and [49 closed declarations](../../results/disjoint-g71-review.txt)
* [Joint definitions, seven shapes and ten assumption checks](../../results/disjoint-g71-joined.txt.gz)
* [Six positive compilations and nine rejected mutations](../../results/disjoint-g71-tests.txt)
* [Profile counts](../../results/disjoint-shapes46-counts.txt), [the intermediate 16](../../results/disjoint-shapes46-remaining.txt) and [last seven tests](../../results/disjoint-g71-counts.txt)
