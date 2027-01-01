# An unconditional bound of 79 via four consecutive groups

[SeventyNine.g4_79](SeventyNine.v) proves `GAtMost 4 79`. Every family of at least 80 distinct four-element sets contains three with equal pairwise intersections, allowing an empty intersection. This proof applies to arbitrary finite support. There is no hypothesis about point degrees or intersection number. Here 79 is an upper bound on the maximum size of a family without the sunflower. The forcing threshold proved here is 80.

The proof starts from the same earlier results as the [bound of 80](Eighty.md). It excludes exactly 80 rows and then takes an 80-row subfamily in any larger example. It uses the graph notation of Eighty through PathGraph. The 81-row contradiction is unnecessary for this second proof.

Suppose 80 distinct four-sets contain no three-petal sunflower. Let G be their disjointness graph. It is triangle-free, and an independent family is intersecting. The following inputs refer to the actual family, without a support bound.

* [meeting50](Graph50.v) gives minimum degree at least 30, since a row meets itself.
* [average48](../../proof/Transfer48.v) gives at least 1280 edges, since the mean degree is at least 32.
* [iota34](Coverage13.v) gives independence number at most 34. In particular each neighborhood has size at most 34.
* [eight69](Coverage13.v) applied to any 69 rows supplies a five-cycle.

## Enlarge the disjointness graph

[PathGraph](PathGraph.v) calls the edge relation of H `apart80`.

Join two rows in H exactly when they have no common G-neighbor. This includes G. There are no loops, as every G-degree is positive. A triangle in H would give three disjoint G-neighborhoods of size at least 30, impossible. Thus every H-neighborhood is independent even in G, so has size at most 34. A nonedge of H has at least ten common G-neighbors. Indeed it has one, say w, and the two G-neighborhoods are contained in the complement of the G-neighborhood of w. Their intersection has size at least 30 + 30 − (80 − 30).

### H has no induced pair of disjoint edges

Suppose ab and cd are such edges. Take the four corners obtained by intersecting the H-neighborhood of a or b with the H-neighborhood of c or d. Each corner has at least ten vertices by the nonedge observation. The four corners are disjoint by triangle-freeness. Their union cannot be independent, as 40 > 34. An edge inside the union must run between opposite corners. Select its endpoints and one vertex in each remaining corner. These are four distinct new vertices.

On the eight vertices now chosen the independence number is at most three. An independent set containing two of the original endpoints has at most one available corner. One endpoint leaves two available corners. With no endpoints the edge between corners rules out four. Every H-vertex therefore has at most three neighbors in the eight. The sum of their H-degrees is both at most 3·80 and at least 8·30. Consequently every vertex hits exactly three of them and the eight each have H-degree 30. In particular the other opposite corners must be adjacent too.

In this eight-vertex graph every independent triple is the neighborhood of one of the eight. Two endpoints from different edges leave their opposite corner, and the triple is the neighborhood of the corner adjacent to those endpoints. One endpoint forces the two corners on the other endpoint's side, giving the neighborhood of that other endpoint. Three corners are impossible. Thus any outside vertex can replace one of the eight with the same neighbors among them. The same degree sum forces its H-degree to be 30 too.

In Coq, `tight8` counts G-neighbors against H-edges directly. A G-neighborhood is independent in H by definition, so the same upper bound applies. This forces the eight G-degrees to be 30. The original H-edges prevent every extra edge except the other opposite corner pair. The vertex at one of those corners must have three G-neighbors in the eight, forcing that last edge. The replacement then forces every G-degree to be 30. Both formulations contradict the mean G-degree of at least 32.

## Five groups and at most twelve missing edges

[PathGroups](PathGroups.v) and [PathWheel](PathWheel.v) partition the rows. [PathCount](PathCount.v) proves the counting inequalities and [PathClean](PathClean.v) constructs the four subfamilies.

The five-cycle remains induced in H by triangle-freeness. Every vertex has at most two H-neighbors on it. A vertex with only one such neighbor u would give an induced pair of disjoint edges with its edge to u and the opposite cycle edge. A vertex with none would give such a pair using any incident edge and a cycle edge avoiding the other endpoint's at most two cycle neighbors.

Order the cycle by **intersection** so that H-edges are at distance two, with indices modulo five. Each vertex has the same cycle neighbors as one cycle vertex. Group it with that vertex, obtaining five nonempty groups of sizes pᵢ. Vertices in the same or consecutive groups have a common H-neighbor and so meet as four-sets. The two groups at distance two from i form an independent set in G. Their total size dᵢ = pᵢ₋₂ + pᵢ₊₂ is at most 34, and at least 30 since they contain all possible G-neighbors of group i.

Write eᵢ = dᵢ − 32. Then |eᵢ| ≤ 2 and Σeᵢ = 0. The identities

    pᵢ = 80 − dᵢ₋₁ − dᵢ₊₁ = 16 − eᵢ₋₁ − eᵢ₊₁
    Σ pᵢ pᵢ₊₂ = ½ Σ pᵢ dᵢ = 1280 − Σ eᵢ eᵢ₊₁

give 12 ≤ pᵢ ≤ 20 and at most 1292 possible G-edges. For the latter bound the cyclic sum of products is affine in each coordinate separately, so its minimum on the box occurs at a corner. An odd cycle of signs has at least one equal pair, giving a minimum of at least −12. Thus at most twelve edges are absent from the allowed pairs in **G**.

For diagonal (i,i+2) let mᵢ be the missing edge count. Call i good if pᵢ + pᵢ₊₂ − mᵢ ≥ 23. The five left sides sum to at least 160 − 12 = 148. If no two consecutive indices were good, the sum would be at most 2·40 + 3·22 = 146. Rotate so indices 0 and 1 are good.

Keep subsets P, A, B, Q in groups 0 through 3, of sizes 11, 12, 12, 11 respectively, so **every** P-row is disjoint from every B-row and **every** A-row is disjoint from every Q-row. Indeed in each of the two disjoint group pairs the available deletions on the two sides together are at least the number of missing edges. Assign each missing edge to a side respecting those budgets, delete the assigned endpoints, then trim to size. No P versus Q condition is required.

## Why four-sets cannot realize these four groups

[PathProjection](PathProjection.v) reduces the shared points to four. [PathPairs](PathPairs.v) proves the multiplicity bounds used in [no_square80](SeventyNine.v).

Each A-row meets all of P and B. It uses at least two points of the support of P. Otherwise all eleven P-rows meet that row in the very same singleton, contrary to [singleton_bound](Seventh.v) and [single_length](../../proof/Frame.v). Applying the same argument to the twelve B-rows forces two points on the support of B. The two supports are disjoint, so every A-row uses exactly two points on each. The symmetric argument for B uses A and Q.

Let S be the common support of A and B, meaning the intersection of their two support sets. Every row of A or B projects to a pair on S. Their union is intersecting. Across sides, intersections occur entirely in S, so all A-projections meet all B-projections.

If two projections are disjoint they belong to one side. Every opposite projection then lies in their four-point union and the opposite projections cover S. If no two are disjoint, all projections are a star or lie on a triangle. To see this, two distinct pairs xy and xz force every pair missing x to be yz, which in turn confines all pairs to those three points. A common center would have degree at least 24, exceeding [all_degrees](../../proof/Spectrum.v). Thus in every remaining case S has size at most four. Pad it to four points with unused labels if necessary.

The six possible pairs fall into three complementary pairs of pairs. A single projection occurs at most six times by [both_points](Exterior.v). If its complement occurs, both projections are confined to the same side. Fix a row with the complementary projection. All rows of the first projection must meet it through one of its two other points. Each option permits at most two rows, since a fixed triple occurs in at most two distinct four-sets. Hence each projection occurs at most four times in this case.

Each complementary pair of pairs now accounts for at most eight rows. Equality requires all eight on one side. There are 24 rows, so all three groups of eight must be full, making the number of A-rows divisible by eight. This contradicts |A| = 12.

## What applies to 69 rows

[PathCut.circuit_cut](PathCut.v) has no order hypothesis. For each of the five positions i in any circuit let Xᵢ contain all rows disjoint from the two cycle rows at distance two from i. This includes the seed at i. Neighboring groups have a common missed seed, so their union is intersecting. For groups X, Y let M(X,Y) count ordered pairs in X × Y that meet.

For any four consecutive groups P, A, B, Q, each of size at least 12, at least one inequality holds.

    M(P,B) ≥ |P| + |B| − 22
    M(A,Q) ≥ |A| + |Q| − 22

This follows from the same pruning and pair argument. At order 69 the groups need not cover all rows. Nothing here assumes they do. The inequality applies to 11111, 11112 and 11212, whether or not a given circuit is the selected witness.

The graph tests in [path79.py](path79.py) show both the force and the limit of this condition. Start with group sizes 14, 14, 14, 14, 13 and all permitted edges. Keep five representatives adjacent to every allowed group. For that cycle the crossed pairs must have enough missing edges on a vertex cover of the index cycle. The five costs are 6, 6, 5, 6, 5. The minimum is 16. Deleting matchings of sizes 6, 5 and 5 at indices 1, 2 and 4 realizes this minimum in the graph relaxation. Every cycle projects to a five-step closed walk around the five groups, so all steps have the same orientation. The code checks all possible pairs of resulting common-neighbor subsets, even allowing them to vary independently. The modified graph passes the inequality for every cycle. Neither graph has been realized by four-sets. This example has no assigned intersection widths and is no witness for any particular seed type.

## Checks and limitations

Run `python3 path79.py`. It checks the eight-vertex independent sets and neighborhoods, the cycle masks, all 3125 boxed degree vectors, two independent counts of the 271 ordered viable size vectors, deletion budgets and all 2401 local multiplicity vectors. Allowing five in place of four in the last test permits a 12 + 12 split. Coq supplies the transfer to actual families. The four [Coq controls](path_controls.py) change one input at a time. The argument uses 3·30 > 80, 4·10 > 34 and the equality 8·30 = 3·80 at specific steps. For 79 rows the same input theorems would give minimum degree 29 and those last two comparisons would fail.

From the repository root, `bash research/mean42/search/disjoint/fresh.sh --bound` rebuilds the dependencies through Coverage13 and the ten new modules, tests the controls, prints assumptions and runs recursive coqchk. See the [verification record](../../results/disjoint-path-verification.txt), [assumptions](../../results/disjoint-path-review.txt) and [review of the research direction](FieldCheck.md). No claim about novelty or priority is intended.
