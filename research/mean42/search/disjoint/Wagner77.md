# No complete Wagner blow-up at 77

[WBound.exclude_wagner77](WBound.v) rules out a 77-member sunflower-free
family of distinct four-sets whose disjointness graph is a complete blow-up
of the Wagner graph. It uses the same unrestricted family predicate as
[the bound of 77](Bound77.md).

In cyclic order A through H, each class is nonempty. Every row in a class
is disjoint from every row in each neighboring class and the opposite
class. All other pairs meet. [WRing.ring77](WRing.v) expresses this by a
permutation of the rows, disjoint supports on the twelve edges and
intersection within each of the eight rotated unions A+C+F. Those unions
are the maximal independent sets of the eight-vertex graph.

**Scope.** The theorem requires all these edges in the actual
disjointness graph. It leaves open graphs with missing edges and graphs
that only have an eight-position frame in a triangle-free extension.
At 77 the minimum disjoint degree is 27. Two corner sizes of four are
compatible with the total deficit bound of fifteen. The argument giving a
five-group partition at 78 therefore has a gap at 77. No unconditional
improvement to 76 or 68 follows.

## Why a common point becomes compulsory

Write supp(P) for the union of the rows in P. Suppose P+X is intersecting,
P has at least nine rows, and each X-row sees at most two points of
supp(P). Suppose a nonempty third class T with support disjoint from X
also satisfies these conditions with P.

* If a point x common to P occurs in X, it occurs in **every** row of X.
  Otherwise a row missing x and any row of T each cover P using two
  points other than x. A one-point cover would contradict uniqueness
  of the common point. The two covers are disjoint, so the four possible
  triples formed from x and one point of each cover account for at
  most eight rows. Three distinct four-sets through one triple would
  already be a sunflower. This is [transfer77](PairLock.v).
* Suppose this setup holds in both directions between P and X, possibly
  with different third classes. In the absence of a common point of
  P+X, every row on either side must see exactly two points of the
  shared support. A single point would propagate by the preceding step.
  The cross-intersecting pairs then use at most four labels. Two disjoint
  pairs on one side force this directly. Otherwise all the pairs
  intersect and have no common point, hence form a triangle.
* On four labels there are three complementary pairs of buckets.
  [complementary_six](TailCross.v) bounds their contributions by six
  each. Thus [no_star_cap77](PairLock.v) gives 18, and at 19 rows the
  assumption of no common point is contradictory. The constructive
  statement [force_bond77](PairLock.v) uses double negation, which
  suffices for the exclusion.

For instance, if A has at least nine rows and both E+H and B+E have at
least eleven, the C and G rows each use at most two points of supp(A).
Each C-row needs two points in E+H, each G-row needs two in B+E, and both
unions avoid A. Also C and G have disjoint supports. Rotate the same test
to C. At a combined size of at least 19 this forces a common point of A+C
in the sense above. A combined size of 21 contradicts the degree cap of
20. Alternatively, a second such conclusion for G+A contradicts
uniqueness on A and disjointness of C and G.

## Exhaustion and the reviewer's argument

For class sizes wᵢ write sᵢ = wᵢ₋₁ + wᵢ₊₁ + wᵢ₊₄ − 27. The meeting bound
of 50 and intersecting bound of 34 give 0 ≤ sᵢ ≤ 7. Summing gives 15.
The inverse is wᵢ = 4 + sᵢ₋₁ + sᵢ + sᵢ₊₁. The mean meeting bound of 48
gives ∑ wᵢsᵢ ≥ 154. The directed edge count is even, so this threshold
is equivalent to 155 on actual graphs. [WBound](WBound.v) proves the
needed identities and uses the weaker threshold directly.

[WTable.table77](WTable.v) checks ordered vectors in Coq without any
symmetry reduction. [WRing.pattern_impossible77](WRing.v) connects each
alternative to actual rows. The [independent replay](w77.py) counts
143,088 vectors, 94,304 passing the sum test and 5,954 orbits under
rotations and reflections. In the following priority order it finds

| First applicable test in some rotation | Orbits |
|---|---:|
| Forced common point on at least 21 rows | 5,901 |
| Two forced common points that must coincide | 27 |
| One of two all-eleven paths | 24 |
| Specific universal-point relay | 2 |

The [relay](Relay.v) is adapted from the external review of 344d10e6.
The two remaining canonical tuples are (7,8,12,12,8,8,11,11) and
(8,8,11,11,8,8,11,12). The first is the earlier graph control.
In a suitable orientation, paths (E,C,F+A,D) and (F,H,B+E,G)
force common points of E and F into C and H respectively. G avoids C,
so each G-row must use two points of E. Likewise D uses two of F.
Thus G and D each see exactly two points of their shared support per
row. The shared-support bound of 20 contradicts their 22 or more rows.

The review's broader diagnostic tests all 192 clean paths and propagates
common points across them. It removes 5,084 orbits by paths and 848 more
by propagation. Its 22 residual tuples agree individually with the replay
and all fail the common-point tests above. This diagnostic is independent
of the Coq table. The [orbit ledger](../../results/disjoint-w77.csv.gz)
records both classifications and witnesses for both orientations.

## Verification

* [33 assumption reports](../../results/disjoint-w77-review.txt)
* [Joint import](../../results/disjoint-w77-joined.txt.gz)
* [Object hashes](../../results/disjoint-w77-objects.csv)
* [Recursive kernel log](../../results/disjoint-w77-kernel.log.gz)
* [Replay and five negative controls](../../results/disjoint-w77-tests.txt)

Run `python3 w77.py` and `python3 review_w77.py` here. The latter accepts
`--rebuilt DIR` for a separate repository-relative build. The five new
modules were built against the verified source-only rebuild for the
previous theorem. Recursive checking of WBound covered 421 libraries,
including 206 project modules. All project sources and object hashes
matched. The joint import checked 748 names from 225 graph modules and
printed assumptions for six results.

The inventory and the dependency closure count different sets. For the
previous SeventySeven check, 113 of 220 graph modules belong to the
201 project dependencies, with 88 other project modules. This leaves
107 graph modules outside that check. For WBound the corresponding
overlap is 118 of 225. The joint import used existing objects for the
older graph modules outside the kernel check.

[Further work on missing edges and five-group partitions](Five77.md) gives a separate conditional classification at 77.
