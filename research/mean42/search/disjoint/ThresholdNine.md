# Lower bounds on the largest meeting count at orders 69 through 72

Count a member itself among the rows it meets. The graph G joins disjoint
members of a family of distinct four-sets with no three-petal sunflower,
including no three disjoint members. There is no constraint on support,
point degrees or average meeting count.

| Family size | Some G-degree is at most | Some member meets at least | Ordered five-group profiles tested | Dihedral classes | Classes passing the old path costs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 69 | 25 | 44 | 495 | 57 | 4 |
| 70 | 26 | 44 | 126 | 16 | 0 |
| 71 | 26 | 45 | 330 | 38 | 1 |
| 72 | 26 | 46 | 690 | 76 | 1 |

[ThresholdNine.sparse69_25 and large_meeting72](ThresholdNine.v) give
these bounds in Coq. They strengthen the [degree-28 test](Frontier74.md).
The proof supposes all degrees are at least k, where k is 26 at order
69 and 27 at the other three orders.

## Why nine rows suffice

Consider consecutive groups P,A,B,Q where each consecutive union is
intersecting, P has disjoint support from B, and A has disjoint support
from Q. Suppose the outside groups have at least nine rows each and the
inside groups have at least twelve each.

Every A-row hits the support of B at least twice by the earlier two-hit
bound. Hence it uses at most two points of P. If a row r of A uses only x
from P, every P-row contains x. In the link at x, the triples from P
are all disjoint from the triple of r. They form an intersecting
sunflower-free family, since a disjoint pair together with the triple of r
would form a sunflower. At size nine, [the transversal bound](Transversals.v)
requires three points to meet all these triples. Thus every A-row contains
x. This is impossible for the union of at least 21 rows, since the link
has size at most 20.

Consequently each A-row uses exactly two points of P. The reverse argument
applies to B and Q. These two restrictions contradict the existing
shared-support bound via [NineContact.no_path_nine](NineContact.v).
The distinction between eight and nine matters. Two eight-triple entries
in the catalogue have two-point transversals.

## The eight-position frame

In the auxiliary graph H, adjacency means having no common G-neighbor.
Every G-edge is an H-edge. Since 3k exceeds the family size n, H contains
no triangle. Each row has at most three G-edges to the positions of the
partial frame. The eight positions require 8k such incidences, at least
3n. Only n = 72 can attain equality. In that case every row hits three
positions. [ZeroFrame.v](ZeroFrame.v) recovers the missing edge and shows
that replacing a position by any row with its three hits preserves its
whole G-neighborhood. This follows by counting the hits of each other row
before and after substitution.

In the completed frame the eight possible triples of hits are the open
neighborhoods of the positions. Each cell size is a sum of three degrees
minus n, hence at least 3k − n = 9. [CellsNine.v](CellsNine.v) proves the
required disjointness and intersecting unions for these cells.

[RingNine.no_nine_ring](RingNine.v) works with weaker size hypotheses than
eight equal nines. In the notation of that theorem, A meets the supports
of C and G in two points each. A common point of A and F must therefore
lie in C, since F avoids G. Each F-row must meet D and H at distinct points
outside A. The nine-row argument forces F to meet A twice, and C also
meets A twice. Here a common point shared by two nine-row groups is ruled
out by the point-degree bound of 17 in an intersecting union of at least
21 rows. Now A and C together with F use exactly two points per row on
their common support. The shared-support bound gives at most 20 rows in
this union, which has at least 27.

## Five groups

[GroupsNine.v](GroupsNine.v) now forces the five-group alternative. In
cyclic order A,B,C,D,E write their sizes as a,b,c,d,e. A member of A may
meet at most c + d − k rows in C and D together. Either c + d = k or
e + a = k forces separation between A and C. Likewise either a + b = k
or d + e = k separates B from D. Such a path with sizes at least
9,12,12,9 is impossible. [CostNine.v](CostNine.v) combines that test with
the earlier individual capacities at every rotation. It checks all five
adjacent sums between 26 and 34 without discarding any ordering by symmetry.

[Independent enumeration](../../results/disjoint-threshold9-counts.txt)
also removes the lone five-group survivor at n = 73, k = 27. The frame
incidence deficit there is three, so the equality argument does not
establish the corresponding meeting bound at 73.

## Verification

| Root | Closed reports added | Recursive libraries | Project objects | Mutations rejected |
| --- | ---: | ---: | ---: | ---: |
| [RingNine](../../results/disjoint-ring9-kernel.log.gz) | [9](../../results/disjoint-ring9-review.txt) | 422 | [207](../../results/disjoint-ring9-objects.csv) | [4](../../results/disjoint-ring9-tests.txt) |
| [ThresholdNine](../../results/disjoint-threshold9-kernel.log.gz) | [41](../../results/disjoint-threshold9-review.txt) | 429 | [214](../../results/disjoint-threshold9-objects.csv) | [8](../../results/disjoint-threshold9-tests.txt) |

The second kernel closure includes the first. Run
`python3 check_threshold9.py` and `python3 review_threshold9.py` here.
The option `--rebuilt DIR` compares every recorded project object and its
source with a build tree rooted at DIR.
