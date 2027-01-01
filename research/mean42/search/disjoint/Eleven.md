# All four groups can have size eleven

An external reviewer supplied a proof for sizes (11,11,12,11) after reviewing
[the previous checkpoint](https://github.com/thomas-falk-research/sunflower-formal/commit/23caf1c2f0ee30cb5d271c4b8131e798e0a9a1fb).
I replayed that case and the bridge to the repository's threshold convention.
The development here proves a stronger statement. The earlier argument
allowed the arithmetic equality 8 + 8 + 6 = 22. The following observation
rules out 8 even when both complementary pairs lie on the same side.

## The tail bound

Take two families of distinct pairs, each free of three-petal sunflowers.
Suppose every edge on one side meets every edge on the other. Their
**combined size is at most six** ([TailCross.cross_six](TailCross.v)).
An empty side leaves the known rank-two bound. Otherwise one edge covers
the opposite side, which has maximum degree two, so neither side exceeds
four. If one has four edges and the other at least three, the latter has
two edges xy and xz with a common endpoint, since three disjoint edges
would be a sunflower. Every one of the four edges either contains x or
equals yz. At most three edges are possible.

For four consecutive groups P,A,B,Q assume that each neighboring union
is a distinct, intersecting, sunflower-free family of four-sets. Suppose
P and B use disjoint ground sets, as do A and Q. When all four sizes
are at least eleven, every middle row meets the common support of A and B
in exactly two points. This is the two-hit argument of
[PathProjection](PathProjection.v) applied at both ends.

When the middle sum exceeds 20, the common support has size at most four.
Two disjoint projections on one side force all opposite projections
into their union. Otherwise all projections intersect, giving a star or
a triangle. A star violates the degree cap of 20. Pad to four labels.
For each complementary pair of projections ab, cd, remove the two labels
from each row in the corresponding bucket. The resulting two families
of pairs must meet across buckets since the original rows intersect and
ab, cd are disjoint. Each is a link of a sunflower-free subfamily.
Thus at most six rows lie in each of the three complementary classes.
This gives at most 18 under the temporary hypothesis of more than 20,
a contradiction. The unconditional conclusion for such middle groups
is **at most 20**. See [SharedPairs.shared_support_cap](SharedPairs.v).

## Pruning and the cycle test

Write M(X,Y) for the number of pairs meeting across the groups, i.e.
missing edges in the disjointness graph. For groups of size at least 11,
if |X|+|Y|−M(X,Y) ≥ 22, one can retain eleven on each side with no
meetings. First delete rows of X incident to meetings while possible
down to eleven, then discard all their remaining neighbors in Y.
Apply this independently to both diagonals. [ElevenCut.path11](ElevenCut.v)
therefore gives

    M(P,B) ≥ |P|+|B|−21  or  M(A,Q) ≥ |A|+|Q|−21.

The reviewer’s 23-row argument alone gives the first asymmetric version
when B has at least 12 rows and its reversal when A does. If only one
middle group has size 12, taking both orientations at once needs more
justification. The 22-row result above covers both, even at 11 throughout.

[eleven.py](eleven.py) confirms the reviewer’s change from 16 to 19 on
the graph example with class sizes (14,14,14,14,13). These are minima
for the stated inequalities. Deleting matchings of sizes (0,7,6,0,6)
gives a graph passing the stronger test on every five-cycle. No realization
by four-sets is asserted. The control is a reason to retain the actual
point labels in any further attack on 69.

## Checks

Run `bash research/mean42/search/disjoint/fresh.sh --bound` from a clean
checkout, or run `python3 eleven.py` here for the finite tests alone.
The [17 new assumption reports](../../results/disjoint-eleven-review.txt)
all closed. The [recursive kernel check](../../results/disjoint-eleven-kernel.log.gz)
of ElevenCut covered 394 libraries including 179 project modules using
Coq 8.18.0 and bytecode compilation enabled. The three additions were
rebuilt over the prior clean dependency build. The objects matched the
working build byte for byte. [Tests](../../results/disjoint-eleven-tests.txt)
include two deliberately false Coq conversions.
