# A five-group reduction at 78 rows

[Wheel78.groups78](Wheel78.v) proves that **every sunflower-free family of
78 distinct four-sets admits a partition into five nonempty groups** in
cyclic order, with each neighboring union intersecting. The support is
arbitrary. The proof uses the four-set structure to resolve an obstruction
identified in an external review of cc78dc1e. It leaves the five group
sizes and their actual point assignments to be resolved. The later [exclusion at 78](Bound77.md) uses this partition to prove
the unconditional upper bound of 77.

## Where the graph argument stops

Let G join disjoint rows. Let H join two rows with no common G-neighbor.
G is triangle-free and contained in H. At order 78, G has minimum degree
at least 28, directed degree sum at least 2340 and independence number at
most 34. These follow from meeting50, average48 and iota34.

The reviewer's Wagner graph has cyclic order a,x,c,z,b,t,d,y, all eight
cycle edges and the four opposite chords. Replace the positions by
independent classes of sizes **6,6,6,6,12,16,16,10** in this order.
Put in every edge between classes joined in the original graph. The
degrees are 28,28,28,28,28,34,32,28. The directed sum is 2344 and the
independence number is 34. A map to a pentagon would restrict to one on
eight representatives. [wagner.py](wagner.py) checks all five-color
assignments and finds none. The pentagon of permissible edges between
nonconsecutive groups is again a pentagon. This example rules out a
deduction of the partition from the stated graph conditions alone.

## From two separated H-edges to a full frame

Suppose ab and cd are H-edges with no H-edge across them. Write C(i,j)
for the common G-neighbors of i and j. All four cross corners are
nonempty. Each has at least six rows by inclusion-exclusion using a
common neighbor and triangle-freeness.

[MixedPath.no_independent_corners](MixedPath.v) is the reviewer's
six-position argument. Pick u in C(a,c), v in C(b,d). If the corner
union were independent in G, each row would have at most two G-neighbors
counted among a,b,c,d,u,v. A row with two hits among the first four lies
in the union and misses u,v. A row with one hit loses at least one of
u,v by triangle-freeness. This would give 6δ ≤ 2n. Here n < 3δ.

Consequently two opposite corners have a G-edge between them. After
relabelling, take x in C(a,c) and t in C(b,d) joined by that edge. Pick
y in C(a,d) and z in C(b,c). The eleven known H-edges already limit
every row to three G-hits among these eight positions. There are at
most 3·78 − 8·28 = 10 units of deficit from three. If no G-edge links
the other two corners, every row in them costs at least one unit.
They are disjoint and have at least twelve rows together. Thus we can
choose y,z with yz in G. All twelve Wagner edges now hold in H.
See [complete78](Wagner.v). Extra H-edges are allowed.

## Surplus on the eight positions

For a row v put s(v) = deg(v) − 28, between zero and six. Write sᵢ
for the eight values on a frame, and S for their sum, at most ten.
The total over the family is at least 156. Consider a full frame
maximizing S. [maximum78](WagnerPeak.v) uses bounded descent under
negation to avoid any choice assumption.

Let hᵢ be the indicator that v hits position i in G, h their sum,
and Tᵢ the three consecutive positions centered at i on the eight-cycle.
Inspired by the inverse in the review, use an integer weight

    cᵢ(v) = sum over j in Tᵢ of hⱼ − 1 + (3 − h).

It is nonnegative since the other five positions contain a five-cycle.
A three-hit pattern is exactly the neighborhood of one position i in
the Wagner graph. The row can replace i, since the new required links
are in G and hence in H. Maximality gives s(v) ≤ sᵢ and cᵢ(v) ≥ 1.
The other rows cost at most six per deficit. Thus

    s(v) ≤ 6(3 − h) + Σᵢ sᵢ cᵢ(v).

The sum of cᵢ over all rows is 16 − (S − Σⱼ∈Tᵢ sⱼ).
Summation in [WagnerCharge](WagnerCharge.v) gives

    156 ≤ 60 + 10 S − L,    L = Σᵢ sᵢ (S − Σⱼ∈Tᵢ sⱼ).

Hence S = 10, L ≤ 4 and every row hits three positions. Some Tᵢ
contains all the surplus, since otherwise L ≥ S. Its endpoint surpluses
p,q satisfy p+q ≥ 4 and 2pq ≤ 4, forcing one of them to vanish. Rotate
and reflect to get sₐ ≥ 5 and sₐ+sₓ = 10.

As a separate arithmetic check, the review's 43,758 is the number of
weak compositions before the individual cap. The cap removes
8·165 vectors, leaving 42,438. Both the inverse calculation and the
integer bound have maximum 160 and retain the same 24 ordered vectors
at threshold 156. The Coq proof uses no enumeration of these vectors.

## The four-set contradiction

Use the path P = C(y,x), A = C(x,d), B = C(d,a), Q = C(a,c).
Consecutive groups have disjoint membership and an intersecting union.
They share a G-neighbor, and the other two defining positions are joined
in H. Inclusion-exclusion gives |P|,|Q| ≥ 16 and |B| ≥ 11. A three-hit
row missing both a and y must hit x and d, so |A| ≥ 22 − sₐ − sᵧ ≥ 16.

If v belongs to P, each G-neighbor of v misses x and y and hence hits
a by the three-hit rule. Thus N(v) is contained in N(a), which also
contains B. Every meeting of v with B costs one of the deg(a) − deg(v)
unused places. Since cₐ(v) ≥ 1, the charge for v already covers sₐ.
The total slack is at most 160 − 156 = 4. This gives M(P,B) ≤ 4.
Rotating once gives M(Q,A) ≤ 4 separately. Each diagonal has both
sides of size at least eleven and size sum minus meetings at least 22.
[ElevenCut.path11](ElevenCut.v) contradicts this. The argument is in
[WagnerPath.no_peak78](WagnerPath.v).

This excludes the separated H-edges. [Wheel78](Wheel78.v) takes a
pentagon from a 69-row subfamily. Each row has exactly two consecutive
H-neighbors in the pentagon's group order. These five possible pairs
give the required partition, following the order-79 proof.

## Mixed thresholds on the five groups

The second result supplied by the reviewer is
[MixedPath.sparse_path_k](MixedPath.v). On a path P,A,B,Q take
independent nonnegative integers k and l with |P| ≥ 11+3k,
|Q| ≥ 11+3l. Either at most ten B-rows meet at most k P-rows,
or at most ten A-rows meet at most l Q-rows. Three witnesses on the
first side remove at most 3k end rows, leaving eleven for touch_twice.
The reverse direction is independent. The shared-pair bound finishes
as in [SparsePath](SparsePath.md).

[mixed.py](mixed.py) reproduces the review calculation. On a chosen
side, the middle group B needs |B|−10 rows costing at least k+1 each,
subject to individual degree capacity. Trim the end to n = 11+3k
least costly rows. If these cost at least t = (k+1)(|B|−10), add
(|P|−n)⌈t/n⌉ for the rest. If the diagonal blocks two mutually
disjoint groups of eleven, removing |B|−11 expensive rows also forces
a total of at least |P|+|B|−21+k(|B|−11). Take the maximum of the
applicable bounds. For each fixed blocking pattern the disjunction
for every pair (k,l) is equivalent to one side meeting all its tests.
The script checks both choices. The reviewer loop over individual
pairs gave the same minima for all 258 input records.

| Degree floor | Ordered before | Ordered after | Orbits after |
|---:|---:|---:|---:|
|28|955|285|32|
|29|220|10|2|
|30|0|0|0|

Only 28 follows here. The [CSV](../../results/disjoint-mixed.csv)
uses −1 for infeasibility and gives one minimizing vector otherwise.
These counts describe a Python relaxation. The [subsequent proof](Bound77.md)
excludes all these profiles by strengthening the path inequalities.

## Replay

From this directory run `python3 review_wheel.py`, `python3 wagner.py`
and `python3 mixed.py`. Run `bash source78.sh` for the current source
rebuild and recursive check. The six added modules have
[56 closed assumption reports](../../results/disjoint-wheel-review.txt).
The [recursive check](../../results/disjoint-wheel-kernel.log.gz)
through Wheel78 covered 410 libraries including 195 project modules.
The [object hashes](../../results/disjoint-wheel-objects.csv) use
the root-relative source build. The in-directory kernel check and the
clean build produced identical assumption reports. A separate
[joint import](../../results/disjoint-wheel-joined.txt.gz) resolved all
677 query names in 214 graph modules and checked six assumptions.
[Replay and mutation results](../../results/disjoint-wheel-tests.txt)
include two accepted sources and four rejected changes.
