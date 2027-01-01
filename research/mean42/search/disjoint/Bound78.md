# Every 79 distinct four-sets contain a three-petal sunflower

[SeventyEight.v](SeventyEight.v) proves three statements in Coq 8.18.

* `exclude79 F : Regular 4 F -> length F = 79 -> False`
* `g4_78 : GAtMost 4 78`
* `upper_bound_4_3_79 : UpperBound 4 3 79`

The second statement bounds the size of a sunflower-free family. The third
gives the forcing threshold. The support is unrestricted. A sunflower can
have empty core. The result improves the [previous bound of 79](Path79.md)
in this development. It gives neither an exact value of g(4) nor an
asymptotic bound for varying ranks. No claim of priority is made.

## 1. Repair the graph argument at order 79

Suppose F is a counterexample of order 79. In its disjointness graph G
the degree of a vertex v is d(v). A triangle would be three disjoint
sets. The existing theorems give the following estimates.

* [meeting50](Graph50.v) gives d(v) ≥ 29.
* [iota34](Coverage13.v) bounds independent sets by 34, hence d(v) ≤ 34.
* [average48](../../proof/Transfer48.v) gives ∑ d(v) ≥ 2449.
* [eight69](Coverage13.v) on a 69-row subfamily gives a five-cycle.

Use H to join vertices with no common G-neighbor. H contains G. It is
triangle-free since three disjoint G-neighborhoods would require 87 vertices.
Any nonedge of H has at least 8 common G-neighbors. Indeed, the two
neighborhoods both avoid the neighborhood of one common neighbor.

### Four corners

Suppose ab, cd induce just two edges in H. The four corners are the common
G-neighborhoods for ac, ad, bc and bd. Four times 8 does not exceed 34,
the difficulty raised in the review. Instead count incidences with a,b,c,d.
Each vertex contributes at most two, and the vertices contributing two are
exactly the corner union. Consequently its size is at least

    4·29 − 79 = 37 > 34.

There must be a G-edge in the union. Its endpoints cannot share a
G-neighbor. After exchanging names, take x in ac and t in bd with xt an
edge, y in ad and z in bc. These eight positions form the partial frame
in [G79Core](G79Core.v). The specified H-edges forbid an independent four.
Thus each vertex has at most three G-neighbors among the eight, called
its hits. The sum over all vertices of three minus their hits is at most
3·79 − 8·29 = 5. Every row in ad already hits a and d and can only add z.
There are at least eight such rows. Replace y with one hitting z.
This gives a full frame including the edge yz.

### Replacement and degree comparison

Write s(v) = d(v) − 29. The whole graph has total surplus at least
2449 − 79·29 = 158. Among full frames take one maximizing the sum S of
the eight surpluses. Then 0 ≤ S ≤ 5 and the exact total hit deficit is
5 − S. The Coq proof [G79Charge](G79Charge.v) implements maximality by
descending the integral upper bound for S.

Every possible three-hit set is the specified neighborhood of one frame
position. Its row can replace that position, since G-edges are H-edges.
Maximality bounds the row's surplus by the surplus of that position.
Pair the replacement positions as ab, cd, xt and yz. A replacement for a
or b has no hit at c or d, so there are at most 79 − 29 − 29 = 21 such
rows. The same holds for each of the other three pairs, exchanging ab
with cd and xt with yz. Rows with fewer hits contribute at most five
per unit of deficit. Hence

    ∑ s(v) ≤ 21 S + 5(5 − S) ≤ 105 < 158.

This rules out the induced two edges. The argument only uses the specified
adjacencies, so it requires no assumption that the frame is induced.

### The five groups

[G79Wheel](G79Wheel.v) now adapts the earlier five-cycle partition.
Each vertex has exactly two H-neighbors on the cycle. More would create a
triangle. With one, its edge to that neighbor and the opposite cycle edge
would induce two disjoint edges. With none, take an incident G-edge and a
cycle edge avoiding both endpoints' H-neighborhoods. This again gives
two induced edges. Group the vertices by their two cycle neighbors, with
G-edges allowed only between groups at distance two. Consecutive groups
have intersecting union and each group is nonempty.

## 2. Cover the missing edges

Write pᵢ for group sizes, Dᵢ = pᵢ₋₂ + pᵢ₊₂ for potential degrees, and
mᵢ for the number of meetings across i and i+2. Use indices modulo five.
The opposite groups are consecutive, so 29 ≤ Dᵢ ≤ 34. Also
pᵢ = 79 − Dᵢ₋₁ − Dᵢ₊₁ ≥ 11. Counting degrees within each group and globally
gives

    mᵢ + mᵢ₋₂ ≤ pᵢ (Dᵢ − 29)
    2449 + 2 ∑ mᵢ ≤ ∑ pᵢ Dᵢ.

By the [all-eleven cut](Eleven.md), in each consecutive pair of indices at
least one has mᵢ ≥ kᵢ = pᵢ + pᵢ₊₂ − 21. Such indices form a vertex cover
of a pentagon, so after rotation they include 0,2,3. Additional indices
may also qualify.

[G79Table](G79Table.v) checks all 6⁵ possible potential-degree vectors
with Coq's `vm_compute`. It reconstructs the sizes when the sum is 158,
substitutes the three lower bounds and zero for the two other minima,
and checks the necessary counts above. The four results are

| p₀ | p₁ | p₂ | p₃ | p₄ | lower bounds for (m₀,m₂,m₃) | total meeting budget |
|---:|---:|---:|---:|---:|:---|---:|
|12|18|16|14|19|(7,14,5)|33|
|12|18|15|15|19|(6,13,6)|32|
|16|18|12|19|14|(7,5,14)|33|
|15|18|12|19|15|(6,6,13)|32|

The last two are reflections of the first two. [G79Count](G79Count.v)
uses P,A,B,Q at positions 0,1,2,3 in the first two cases and 2,1,0,4
in the other two. The 12-row group P has potential degree 30, and
the minima on its two incident diagonals sum to 12. Thus M(P,B)
is exactly |B|−9. The total budget leaves M(A,Q) ≤ 7. Here M counts
meetings across groups. The inequality M(A,Q) ≤ |A|+|Q|−25 suffices.
Prune A to 14 and retain at least 11 rows in Q with no meetings with
this A. Keep these choices fixed.

## 3. Compare four overlapping selections

Among rows of B, let z have no meetings with P, and let h have at most
one meeting with P, including the z rows. Since M(P,B) ≤ |B|−9,

    z ≥ 9,         2|B| ≤ z + h + M(P,B).

If z ≥ 11 the all-eleven obstruction applies immediately. Otherwise
h ≥ |B|−1 ≥ 13. Fix nine of the z rows as L and choose four distinct
additional rows among the h rows. For each choice r, the ten rows L+r
are disjoint from at least eleven rows of P. Those eleven may depend on r.

Call an A-row counted for r when it meets the support of L+r in at least
two points. [G79Extend.ten79](G79Extend.v) gives at most ten counted
rows per choice. Indeed, with eleven or more such rows, each uses
exactly two shared points, since it also uses two points on the disjoint
P side. Each of the ten B-rows uses two points of the counted A-rows
and two of Q. This contradicts [shared_support_cap](SharedPairs.v)
on the two middle groups of total size at least 21.

An A-row cannot go uncounted for two distinct choices r,s. It meets L,
so in that event the same single point would account for every hit on
L+r+s. The two-hit lemma applies to these eleven rows. Consequently
the count is at least 3·14 = 42, exceeding 4·10 = 40.
[G79Choice.four_extensions](G79Choice.v) proves this contradiction.
Three choices alone give only 28 against 30 when 14 rows are retained.

## 4. What happens one step lower?

[g79.py](g79.py) independently enumerates sizes and every cover,
including nonminimal ones. It records [all 20 ordered pairs of profile
and cover](../../results/disjoint-g79-options.json) left before the last
step. Coq does not read this file.

The same script constructs a graph on 78 vertices with groups
(16,16,16,15,15) by deleting matchings of sizes (12,0,11,11,0) from
the five allowed complete bipartite graphs. Its minimum degree is 29,
its directed degree sum is 2364 and its independence number is 32.
An independent set using two members of a group can only use the
neighboring groups besides it. Between those two groups the missing
edges form a matching, so either one neighboring group suffices or at
most one vertex of each can be used. Two consecutive groups of size
16 attain 32.

On every four-group path at least one diagonal has size sum minus
meetings at most 20. This persists on arbitrary subsets because deletions
remove at most one missing edge per vertex on that diagonal. Both the
eleven-row cut and the four-choice obstruction therefore leave this
graph. The example meets the degree inequalities even with a maximum
meeting count of 49. It supplies no four-sets. The [nine-row test](NinePath.md) now excludes this example. A further step is to
enforce common point labels across the two different projections of a
group when its two incident missing matchings are both large.

[Verification, replay and scope](../../results/disjoint-g79-verification.txt)
