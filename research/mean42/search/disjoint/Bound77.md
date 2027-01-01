# Every 78 distinct four-sets contain a three-petal sunflower

[SeventySeven.g4_77](SeventySeven.v) proves `GAtMost 4 77`.
[SeventySeven.upper_bound_4_3_78](SeventySeven.v) proves
`UpperBound 4 3 78`. These are unconditional statements on arbitrary
support. The [definitions](../../../../coq/Sunflower.v) require
set-distinct members and permit an empty core. The proof improves the
[previous bound](Bound78.md) by one. It does not establish optimality,
the target 68 or the asymptotic conjecture.

The starting point is the [five-group theorem](Wheel78.md), including
the resolution of the Wagner example in the external review of cc78dc1e.
Here is how to exclude every resulting partition. All steps used by the
bound, including the finite numerical implication, are proved in Coq.

## Two directions on the same diagonal

Write P,A,B,Q for four consecutive groups. Every neighboring union is
intersecting. Let p,a,b,q denote sizes. M(P,B) counts meeting pairs,
one row from each group. On a diagonal such a pair costs one possible
disjoint edge. The following observation strengthens the reviewer's
[mixed cut](MixedPath.v).

Suppose each B-row meets at most k P-rows and each P-row meets at
most l B-rows. If

    p ≥ 11+2k,     p > 4k,     b > 3l,

then **every A-row uses at most two points from the support of B**.
This is [TwoWay.two_way_upper](TwoWay.v).

* If all four points occur in B, choose one B-witness for each point.
  Every P-row meets the A-row, so these witnesses meet all p rows.
  They can meet at most 4k.
* If exactly three points occur in B, each of those three must occur in
  P as well. Otherwise take the B-witnesses for the other two and drop
  all P-rows they meet. At least eleven remain. Only the fourth point
  of the A-row could meet them, contradicting
  [touch_twice](PathProjection.v).
* Now take a P-witness for each of the three points. Every B-row meets
  the A-row on one of them. Those witnesses meet at most 3l rows.

The last argument uses the number of B-rows actually retained. For a
subset of eleven it suffices to have l ≤ 3. For the entire group the
test b > 3l can be stronger.

## A single alternative has to survive every restriction

Say B offers A a subfamily if there are at least eleven rows X in B
such that each A-row has at most two points on the support of X.
If A simultaneously offers B a subfamily Y, every Y-row sees exactly
two points of X by touch_twice, and conversely. Their common support
contradicts [shared_support_cap](SharedPairs.v), since 22 > 20.
See [CostPath.clash78](CostPath.v).

Suppose B cannot offer A such a subfamily. Let l and h bound meetings
per row from P to B and from B to P respectively. For p,b ≥ 11, choose
k as the smaller of three and ⌊(p−11)/r⌋, where r is two for l ≤ 3
and three otherwise. Then

1. At most ten B-rows meet at most k P-rows. Otherwise those rows
   suffice by the two-direction argument when r = 2 (k ≤ 3 ensures
   p > 4k), or by the mixed cut when r = 3. In particular h > k.
2. If p ≥ 11+2h, p > 4h and b > 3l, the entire group B would suffice.
   This rules out that alternative even if l exceeds three.
3. Remove b−11 B-rows, each meeting at least k+1 rows of P. The eleven
   left must still cost at least p−10 meetings. Otherwise eleven P-rows
   would avoid them all, forcing the same two-point upper bound by
   touch_twice on those P-rows.

Thus [price_paid78](CostPath.v) proves the single lower bound

    M(P,B) ≥ p−10 + (b−11)(k+1).

An impossible choice has price 999, larger than the possible number
of pairs since each group has size at most 22. Each path therefore
pays the corresponding price on P,B or the reversed price on Q,A.
For the proof it suffices to impose this when all four sizes reach
eleven. Two requirements on one diagonal combine by maximum.

## The checked arithmetic

Write pᵢ for the cyclic group sizes, Dᵢ = pᵢ₊₂ + pᵢ₊₃ and
mᵢ = M(i,i+2). The potential degree Dᵢ is at most 34 because the
two opposite groups are consecutive. Each row has disjoint degree
at least 28. It meets at most Dᵢ−28 rows in the opposite groups
combined. The directed disjoint degree sum is at least 2340, so

    28 ≤ Dᵢ ≤ 34,     mᵢ + mᵢ₋₂ ≤ pᵢ(Dᵢ−28),
    2340 + 2 Σ mᵢ ≤ Σ pᵢDᵢ.

[Count78.losses78](Count78.v) proves the individual bounds from
actual rows. [Count78.sizes78](Count78.v) derives the conclusion of
[CostTable.table78](CostTable.v) for the original family. The table
ranges over five integers from 28 through 34 summing to 156. They
determine pᵢ = 78 − Dᵢ₋₁ − Dᵢ₊₁. For each path choose which diagonal
pays, giving at most 32 assignments. Replacing mᵢ by the maximum of
the two chosen charges on it only relaxes the upper bounds.
The only possible sizes up to rotation and reflection are

    (10,18,16,12,22).

[g78.py](g78.py) independently enumerates the sizes directly and
through the potential degrees. It compares the minimum for each class
with an enumeration of the possible lower bounds per diagonal. The
[154 classes](../../results/disjoint-g78.csv) represent 1,420 ordered
profiles. Without the full-group test in step 2 there are 50 ordered
survivors in six classes. With that test there are ten in one class.
The CSV reports −1 for no solution and one minimizing vector when
feasible. The minimum of 32 missing edges for the last class is for
the arithmetic relaxation alone.

## Why the last class cannot occur

Use cyclic order P,A,B,Q,E of sizes 10,18,16,12,22. Each P-row has
only 28 possible disjoint neighbors, all of B and Q, and needs all of
them. Each Q-row likewise avoids all of P and A. Each E-row can meet
at most six A-rows. These facts hold for both orientations.

**The ten P-rows have a common point x.** If every A-row touched the
support of P at least twice, it could use at most two points in B.
Each B-row touches Q twice and hence uses at most two points in A.
The two offers would clash. So some A-row meets all of P through a
single point. That common point is unique, since at most six four-sets
can contain the same two points.

**Every E-row avoids x.** Given e in E, at least twelve rows of A
are disjoint from e. Repeat the previous argument on these rows in
place of A. The unique common point of P must occur in one of them.

**The traces of E on P are intersecting pairs.** Each e meets P and
cannot do so through one point, since it avoids x. It also touches
Q twice. The two supports are disjoint, so the P-trace has size two.
If two of these pairs were disjoint, each P-row would contain x and
a point of each pair. There are four choices of a triple containing x.
Each triple occurs in at most two rows, giving at most eight P-rows.
This contradicts ten.

Finally these 22 pairs cannot all share a point because a point occurs
at most 20 times. An intersecting collection of pairs with no common
point uses at most three labels. Each pair appears at most six times,
giving at most 18 rows. [TenCorner.v](TenCorner.v) uses the equivalent
support count via no_star_ge21 and the three complementary pair bounds.
[SeventySeven.v](SeventySeven.v) applies the argument in all orientations
and takes a 78-row subfamily to handle larger inputs.

## Verification and limits

From the repository root, the source-only replay is

    bash research/mean42/search/disjoint/source78.sh

The script retains its historical name. It builds the dependency closure
of SeventySeven, recursively checks it with Coq 8.18, compares assumption
reports and runs the calculations and corruption controls. For a quick
check of the archived evidence run the following in this directory.

    python3 review_g78.py
    python3 g78.py

* [38 new closed assumption reports](../../results/disjoint-g78-review.txt)
* [All graph modules imported together](../../results/disjoint-g78-joined.txt.gz)
* [New object hashes](../../results/disjoint-g78-objects.csv)
* [Recursive kernel log](../../results/disjoint-g78-kernel.log.gz)
* [Numerical replays and negative controls](../../results/disjoint-g78-tests.txt)

The source-only rebuild used Coq 8.18.0 with OCaml 4.14.1. The
recursive kernel check passed for 416 libraries, including 201 project
modules. All 201 project sources and compiled object hashes matched the
corresponding inventories and sources. All 26 deliberately corrupted
controls were rejected, including six in the last step. The 278
declaration reports from Eighty through SeventySeven matched the
archives when checked in two batches of 95 and 183. A separate joint
import resolved 715 names from all 220 graph modules and checked the
assumptions of nine results. The older modules outside the dependency
closure were imported from the existing build.

The numerical replay at 77 rows is conditional on a five-group
partition. It leaves 1,480 of 2,380 ordered profiles (157 of 252
classes). The partition at 77 is open here. At that order the known
minimum disjoint degree is 27, and the eight-position deficit bound
rises from 10 to 15. Neither the order-78 partition proof nor its final
size classification transfers automatically.

There is also a graph obstruction one row lower. In the cyclic Wagner
order of [Wheel78](Wheel78.md), use class sizes (8,7,11,11,8,8,12,12).
[g78.py](g78.py) checks that this triangle-free graph has minimum degree
27, degree sum 2252, independence number 31 and no homomorphism to
the pentagon. It also resists the clean path test with nine rows per
group. For neighboring unions independent and diagonals P,B and A,Q
complete, project each group onto the classes it meets. Independence
and completeness are preserved. The 192 possible ordered quadruples of
nonempty class supports have smallest group weight at most eight, with
equality attainable. This test allows all class supports, including
ones that might have been split between groups. It only concerns paths
with **both** diagonals complete. No realization by four-sets is known
from this calculation.

**Follow-up.** [The complete Wagner obstruction](Wagner77.md)
now excludes realization of that example and every other complete
Wagner blow-up at order 77. The example still witnesses the limitation
of the earlier graph and path criteria.
