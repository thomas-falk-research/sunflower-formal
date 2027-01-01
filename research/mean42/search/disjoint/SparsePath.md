# Counting individual meetings on a four-group path

The [unconditional bound of 78](Bound78.md) does not assume any result
from this experiment. Here the goal is to understand what is left at
order 78. This page separates the proof about actual four-sets from the
numerical tests conditional on a five-group partition.

## A point in a row with at most one meeting

Suppose each consecutive union along P,A,B,Q is a distinct,
sunflower-free, intersecting family of four-sets. Write B′ for the rows
of B meeting at most one row of P, and A′ for those of A meeting at
most one row of Q. Suppose |P|, |Q| ≥ 14.

Every point of the support of B′ lies in at most one P-row. If a row
of A used three such points, remove from P the at most three rows
meeting the three chosen witnesses in B′. At least eleven rows remain.
The original A-row would have at most one point meeting these eleven,
contrary to [touch_twice](PathProjection.v).

Thus every A-row uses at most two points of the support of B′. If B′
has at least eleven rows, it must use exactly two. Reverse the argument
for B-rows and A′. If both sizes were at least eleven, the common
support of A′ and B′ would give two shared points in every row of
both sides. Their combined size would be at least 22, contradicting
the [cap of 20](SharedPairs.v).

[SparsePath.sparse_path](SparsePath.v) proves this statement for arbitrary
support. In particular **either |B′| ≤ 10 or |A′| ≤ 10**. Counting at
least two meetings for each row outside the corresponding subfamily
gives [sparse_cut](SparsePath.v)

    M(P,B) ≥ 2(|B|−10)  or  M(A,Q) ≥ 2(|A|−10).

All three [78-vertex graph controls](NinePath.md) have at most one missing
edge per vertex on each diagonal and all groups have at least 14 rows.
So every full four-group path violates sparse_path. They are graphs
satisfying earlier necessary conditions. No family with any of those
three disjointness graphs can exist.

## An exact calculation under the five-group hypothesis

Use the sizes, degree floor d, total meeting budget and path tests of
[NinePath](NinePath.md). Keep the degree floors separate. The baseline
is the last column of feasibility counts after path20_26. The first new
stage uses sparse_cut. The second requires that a row counted as having
at least two meetings have capacity for both. In group i that requires
Dᵢ − d ≥ 2 whenever the side has more than ten rows.

In the third stage, trim P and Q independently to fourteen rows,
leaving A and B intact. Use the fourteen rows of P with the fewest
meetings with B, and likewise for Q with A. The path property is
inherited by subfamilies. If the fourteen smallest numbers of meetings
from P into B sum to at least t = max(0,2(|B|−10)), each remaining row
contributes at least ⌈t/14⌉. So the corresponding alternative on P,B
requires

    M(P,B) ≥ t + (|P|−14) ⌈t/14⌉.

Use the reversed inequality on A,Q as the other alternative. This
argument uses a necessary test. It does not try to realize these
degrees by a single common system of point labels.

| Minimum degree d | Baseline | Meeting totals | Individual capacity | Trimmed ends | Remaining up to rotation and reflection |
|---:|---:|---:|---:|---:|---:|
|28|1280|1235|1150|1080|115|
|29|410|410|325|270|29|
|30|5|5|0|0|0|

These columns count ordered size vectors passing the stated integer
relaxation, not families or fractions of mathematical work. In the last
row, the remaining five orientations before the capacity test come from
(14,17,15,15,17). The two groups of size 15 have potential degree 31.
At minimum degree 30 every row in either group loses at most one edge.
The adjacent path with group sizes (17,15,15,17) violates sparse_path.

Only d = 28 follows here from meeting50 at order 78. The five-group
hypothesis itself remains open at that order. For example the elementary
corner union estimate gives 4·28 − 78 = 34, consistent with the current
independence bound. The first task on the graph side is to handle that
equality and the larger deficit in a partial frame. On the set side,
the numerical model discards which specific rows meet on each diagonal.
A useful next step is to enforce the same row degrees and point witnesses
in adjacent paths, starting with the classes left by the combined test below.

## Charging the same rows to both tests

[coupled.py](coupled.py) takes one further step. Mark a side X of a
diagonal X,Y if the sparse path condition selects it to have at least
|X|−10 rows with two or more meetings. Independently call a diagonal
blocked if it does not contain two groups of eleven with no meetings
between them. Every path of groups of size at least eleven needs a
blocked diagonal by [no_path_ge11](SharedPairs.v).

If a blocked diagonal is marked on side X, remove |X|−11 of these
high-meeting rows. At least twice that many meetings disappear. The
remaining eleven rows must still meet at least |Y|−10 distinct Y-rows,
or eleven Y-rows would be disjoint from them. Consequently

    M(X,Y) ≥ |X|+|Y|−21 + (|X|−11).

For a blocked diagonal with both sides marked, take the maximum of
the two lower bounds. Adding the penalties would risk counting the same
meetings twice. The program branches on the obligations of each path
and independently checks the minimum by trying every possible set of
blocked diagonals.

| Degree floor | Ordered before | Ordered after | Remaining symmetry classes |
|---:|---:|---:|---:|
|28|1080|955|102|
|29|270|220|24|
|30|0|0|0|

[Each class](../../results/disjoint-coupled.csv) retains the same CSV
conventions. The calculation is conditional on five groups and does
not certify a new bound in Coq.

For the reviewer's 69-vertex example (14,14,14,14,13), the original
four-group cut cost 16 missing edges. The all-eleven cut raises that to
19. With the joint marked and blocked requirements, the minimum in
this numerical model is **26**. There are four minimizing vectors

    (0,10,0,10,6)   (0,10,8,0,8)   (10,0,6,10,0)   (10,0,8,0,8).

Here the 69-row calculation uses only the blocked and marked tests on
the stated five groups. This is neither a minimum over all 69-vertex
graphs nor an existence claim for these four vectors.

## Reproducibility and limits

[sparse.py](sparse.py) checks the optimized inequalities two ways. It
branches on each alternative and independently enumerates the necessary
increases of each coordinate, testing the trimming rule by distributing
the total as evenly as possible. Both must give the same minimal vectors.
The [results](../../results/disjoint-sparse.csv) use the same orbit and
−1 conventions as [ninepath.py](ninepath.py). The final column is one
minimum vector in the last relaxation. The arithmetic enumeration,
capacity, trimming and joint screens are Python calculations. Only the
general path lemmas and their total-count corollary are certified here
in Coq.

* [Six declarations and assumptions](../../results/disjoint-sparse-review.txt)
* [Integration with all graph roots](../../results/disjoint-sparse-joined.txt.gz)
* [Recursive kernel log](../../results/disjoint-sparse-kernel.log.gz)
* [Tests including mutated Coq proofs](../../results/disjoint-sparse-tests.txt)

The recursive check covered 404 libraries including 189 project modules.
The final root is SparsePath. It imports NinePath and SeventyEight. The
source-only build of the dependency closure used the same tree as the
[NinePath verification](NinePath.md), extended by this module. All 89 new
assumption results were compared with the archived reports. A separate
import of all 208 graph modules checked all 621 declaration names and
printed assumptions for both final bounds and both sparse path results.
The entire historical graph program was not rebuilt in this run.

From the repository root replay the bound and extensions with

    bash research/mean42/search/disjoint/source78.sh

For the archived checks and numerical replays, in this directory run

    python3 review_g79.py
    python3 review_sparse.py
    python3 eleven.py
    python3 g79.py
    python3 ninepath.py
    python3 sparse.py
    python3 coupled.py
