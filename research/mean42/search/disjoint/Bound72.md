# Every 73 distinct four-sets contain a three-petal sunflower

[SeventyTwo.v](SeventyTwo.v) proves `g4_72 : GAtMost 4 72` and
`upper_bound_4_3_73 : UpperBound 4 3 73`. The ground set can have arbitrary
size. The three pairwise intersections can all be empty. The theorem
improves the [previous bound in this repository](Bound73.md) by one.
It leaves orders 69 through 72 between this result and the target of 68.

The external review of commit `b9f34b80` proposed the order-73 surplus
argument, its two pair-lock tests and the five-group calculation. The
reviewer's candidate source was unavailable here. The development below
reconstructs the argument and uses a different maximality proof for
the frame count. No priority claim is intended.

## Why the degree floor suffices

Suppose there are 73 rows. [Exact46.cap46_at73](Exact46.v) bounds each
meeting count by 46, including the row itself. Hence the disjointness
graph G has minimum degree at least 27. The remaining proof only uses
this floor and the original family hypotheses. No score-46 exterior
search is required.

For n rows and disjoint-degree floor k, join two rows in H when they
have no common G-neighbor. G is a subgraph of H by sunflower avoidance.
For n < 3k, H is triangle-free since three disjoint G-neighborhoods
would have at least 3k members. Each nonedge of H has at least
c = 3k − n common G-neighbors, by counting the neighborhoods of the
two rows and one common neighbor.

A frame consists of eight positions with the required H edges of an
eight-cycle and the four opposite pairs. The partial frame used in
[FrameGroups.v](FrameGroups.v) may lack one opposite edge. Each row
hits at most three positions by G edges. The sum of the shortfalls
from three is at most D = 3n − 8k. Here c = 8 and D = 3.

* If D < 2c, the two corner sets in the partial-frame construction
  cannot both have no disjoint pair across them. Each member of either
  corner would contribute at least one unit of shortfall, with both
  memberships counted. A disjoint pair completes a full frame.
  With no full frame, the induced two-edge obstruction and the
  five-cycle argument from [GroupsNine.v](GroupsNine.v) give five
  nonempty groups. The proof of `groupsH` also uses n ≥ 69.
* If D < c, a row that can replace a position in a full frame has
  every H-neighbor also adjacent in H to the original position.
  Otherwise all c or more common G-neighbors of the original position
  and the disputed row lose a hit in the replacement frame.
* In a full frame, mark the H-neighbors of any row r. The marks are
  independent. If a position i and all its frame neighbors are
  unmarked, the corner of i and r has a member hitting three positions
  by G edges. These hits include i and form the neighborhood of some
  frame neighbor j of i. The member can replace j and is H-adjacent
  to r, so j was marked after all. This proves maximality in
  [NearFrame.dominateH](NearFrame.v). It needs no further bound on
  the number of deficient rows.

## The two finite tests

[FrameCells.v](FrameCells.v) shows that every maximal independent set
of the Wagner graph is one of the eight neighborhoods. Put each row
in the corresponding class Pᵢ. Let eᵢ be the H-degree of frame point
i minus 27. The eᵢ are nonnegative, sum to 3, and satisfy

    |Pᵢ| = 8 + eᵢ₋₁ + eᵢ + eᵢ₊₁.

Every row in Pᵢ meets at most eᵢ rows in the H-neighborhood of i.
[FrameWings.v](FrameWings.v) uses this on two adjacent classes of
combined size at least 16. With eᵢ ≤ 1 the sparse trace lemma needs
only 14. The classes two steps on either side of i have disjoint
supports if either has zero allowance.

[FrameLocks.v](FrameLocks.v) checks all 120 ordered surplus vectors.
For classes two steps apart with both locks established and total
size at least 19, [PairLock.v](PairLock.v) forces a common point
under double negation. Total size at least 21 is impossible. Two such
bonds at one center are also impossible when the two outer supports
are disjoint. The independent replay counts 24 vectors with only
the first contradiction, 80 with only the second and 16 with both.

Without a full frame, adjacent groups in the five-group partition
have combined sizes from 27 through 34. [FrameCost.v](FrameCost.v)
derives the five simultaneous path constraints, then rejects all
1,190 ordered size profiles with [CostNine.passes9](CostNine.v).

## Verification

Run `bash source_g72.sh` here with Coq 8.18.0 for a source-only build
and a recursive kernel check. The [kernel transcript](../../results/disjoint-g72-kernel.log.gz)
checks 505 libraries, including [290 project modules](../../results/disjoint-g72-objects.csv).
The [declaration report](../../results/disjoint-g72-review.txt) covers
52 statements. The [joint audit](../../results/disjoint-g72-joined.txt.gz)
prints the definitions and nine closed results. The [controls](../../results/disjoint-g72-tests.txt)
compile each original source and reject ten changes. The [independent
replay](check_g72.py) also records the [remaining five-group counts](../../results/disjoint-g72-counts.txt)
at lower orders. Those are survivors of necessary conditions only.
