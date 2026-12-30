# Testing whether every member meets at most 51 rows

**Status.** The kernel-checked bound here is 54. The following argument for 51 combines mathematical reasoning with small finite checks. Its steps beyond 54 have no completed Coq verification. The assumption MeetingBound 4 51 in Crowns.if_meeting51 is explicit. No statement below asserts a bound of 51 on the size of an arbitrary family.

Fix a row R of a regular family F of four-sets. Number its points 0 through 3 in the order of Profiles.v. Write Uᵢ for the family of triples obtained from rows meeting R in exactly i by deleting i. Put sᵢ = |Uᵢ| and Xᵢ = supp Uᵢ. Each Uᵢ is regular and intersecting. This follows by taking the triples disjoint from R without i in the link at i. Three pairwise disjoint triples there would contradict regularity, so two disjoint members of Uᵢ are already impossible. Write pᵢⱼ for the number of rows meeting R exactly in the indicated two points.

The existing 72-entry census has one type of size 10 and one of size 9. Both have six support points. The former uses every point five times and every pair twice. The latter deletes one triple from the former, up to relabelling. Every two points meet at most eight triples in either system. In particular, both need at least three points for a transversal. The isomorphism and counts are checked directly in cells.py.

When pₖₗ is positive, choose one such row and write D for the two points left after deleting k,l. For the two remaining indices i,j, the three root parts {i}, {j}, {k,l} are disjoint. Consequently for all A in Uᵢ and B in Uⱼ we must have

    A ∩ B, A ∩ D, B ∩ D are not all equal.                         (1)

Also D avoids Xₖ if sₖ ≥ 9, and similarly for l. Indeed the row stripped of k meets R stripped of k at l. Apply Links.separated to this meeting row and all the disjoint rows in that triple link.

## The two-cell calculation

Let Uᵢ have size 10 and Uⱼ have size 10 or 9. Write X = Xᵢ, Y = Xⱼ. Assume pₖₗ > 0. Then

* for sizes 10 and 10, |X ∩ Y| ≥ 4,
* for sizes 10 and 9, |X ∩ Y| ≥ 3, and at equality D ⊆ Y ∖ X.

Here is a direct proof. If both points of D belong to X ∩ Y, take a triple through D from each design with distinct residual points. There are two choices in the first and at least one in the second. This violates (1). If just one point u of D belongs to X ∩ Y, write v for the other point. If v is outside X, pick B through u avoiding v. At least four triples use u and at most two use the pair. Of the five choices for A through u, at most four use the other two points of B, so some pair has all three intersections exactly {u}.

In the remaining single-common-point case v belongs to X and is outside Y. The pairs left by removing u from its five triples in Uᵢ form a simple 2-regular graph on five vertices, hence a five-cycle. Avoiding v leaves a four-vertex path. It has exactly three two-point vertex covers, including when the ground set is enlarged since one point never suffices. At least four distinct pairs remain after stripping u from triples through it in Uⱼ. One misses an edge of the path, again violating (1). Thus D avoids X ∩ Y.

If D avoids Y then every A missing D must lie inside Y, since it must hit all of Uⱼ. At least two such A exist, requiring at least four common points. If D avoids X then every B missing D must lie in X. There are at least two such B except possibly at size 9 with both D points in Y. Even then at least one B remains. Finally, if D touches both supports it has one point in each outside their intersection. Each of the five A avoiding D needs at least two points in Y, since together with the Y-point of D it must hit every B. Each common point appears at most three times among these five A. Hence 3|X ∩ Y| ≥ 10.

As a separate test, cells.py enumerates both designs on the prescribed supports for every overlap size from zero through six. For D one representative per membership count in the four Venn regions suffices, since arbitrary relabellings in each region preserve the set of design copies. Two fresh points suffice outside both supports. Every output entry lists the sizes, overlap, number of D types and the surviving triples of counts (common, in X, in Y).

## Three cells at once

For two size-10 cells and a third of size at least 9, their three supports share at most one point. Otherwise fix a common pair. The remaining labels of triples through this pair form lists of sizes 2, 2 and at least 1. Distinct representatives would give a sunflower on the common pair. If there are no distinct representatives, the union has size two by the three-list case of Hall's theorem. Both two-element lists are then the entire union, so some common triple occurs in all three cells. This gives a sunflower on that triple.

Say two indices are joined when the **complementary** pair cell is nonempty.

1. Among three size-10 cells at most one join can occur. Two joins force one six-point support to overlap the other two in at least four points each. The triple overlap would be at least two.
2. Among two size-10 cells and a third of size 9, the three joins cannot all occur. Let the full supports be X and X′ and the smaller cell's support be Y. We would have |X ∩ X′| ≥ 4 and |Y ∩ X|, |Y ∩ X′| ≥ 3. Since the triple overlap is at most one, the latter two overlaps are both exactly three. The complementary pair row for X and Y has D inside Y ∖ X, a set of size three. But D must avoid X′, which already occupies at least two of these three points. This is impossible.

## Applying the tests to a row

The score is 1 + sum(p) + number of occupied triple cells + sum(s). Enumerate the compatible labels, marked prefix lengths and pair counts as in ceiling.py. Give each marked singleton an upper bound of ten. Give each unmarked one an upper bound of seven, reduced to six when its meeting part in the triple link has size at least ten. This last step follows from Weights.local_link. An unmarked point with s = 7 has peak seven or eight and thus the sum of the two parts is at most 16.

The remaining computation in cells.py tries every vector s down to score 51 by distributing the slack below these caps. It applies exactly the two tests just proved. There are 10 local records at 54, 117 at 53 and 756 at 52 after the unmarked restriction. All fail. At 51, 64 pass. Their sorted singleton vectors are (9,9,9,10) in 40 cases and (9,9,10,10) in 24. These are local records with no asserted realizations. See [the output](../../results/disjoint-cells.txt).

With the hand and finite steps accepted this would give MeetingBound 4 51, so every vertex at 69 has disjoint degree at least 18. The formal implication in Crowns.v would then give the bipartite or eleven-type alternative with no cap on point degrees. Even that alternative leaves both existence questions open. The highest-priority proof gap in this argument is transporting the census of Uᵢ to the overlap tests and checking the two deletions on the actual rows in Coq.

## Further hand calculation at 51

The following continuation is also outside the kernel proof. It uses only information about supports, the positive pair cells and two finite orbit tests from cells.py and boundary.py. Here the **multiplicity of a join** is the number of rows in the complementary pair cell. Distinct rows of this cell have distinct two-point remainders D. In the remaining 64 records all four singleton cells have size at least nine. Thus D avoids the two supports **other than** those at the ends of its join.

Use these additional finite facts.

* A join between size-nine cells requires overlap at least three. For overlaps 0, 1, 2 the direct checks of (1) fail on all 86,400, 129,600 and 144,000 design and region choices respectively. Each nine-triple design on six labelled points has 120 possible copies. The 6, 9 or 10 relative positions of D are obtained by choosing two elements from the four Venn regions, allowing repetition of a region only when there are two points in it. Fresh points are again allowed.
* For a join between sizes 10 and 9 with overlap four, both points of D are in the symmetric difference. At overlap five at least one is there. These are the rows for overlaps four and five in the output of cells.py. At overlap three both points are on the size-nine side exclusively.
* In a size-nine design exactly three pairs occur once. They form the edges of the deleted triple. Their completing points are three different labels outside that triple. These assertions follow directly from the unique catalogue record.

### One full cell

There are 40 records with sizes 10,9,9,9. All six joins are present, and the full cell has at least two joins of multiplicity at least two. Let X be its support and Y,Z the supports at the other ends of two such joins. Define

    a = |X ∩ Y|, b = |X ∩ Z|, c = |Y ∩ Z|, h = |X ∩ Y ∩ Z|.

We have a,b,c ≥ 3. For each pair in the triple intersection, consider its three lists of completing labels. The list from X contains two points. The lists from Y and Z must both be singletons, since two lists of size two are impossible by the three-cell argument. This forces h ≤ 3 as there are only three deficient pairs in Y.

If h = c = 3 the common triple is the deleted triple in both Y and Z. For each pair in it the two singleton completion labels differ, as they are outside that triple and Y ∩ Z is precisely the triple. **Both** labels must be in the two choices at X, since otherwise there are distinct representatives. This forces six distinct labels into X outside the common triple, impossible. The differing-label case is important. For example the lists {0,1}, {0}, {1} admit neither distinct representatives nor a common label. A preliminary stronger rule excluding that case failed and is not used.

The numbers of points private to X,Y,Z within these three supports are

    x = 6 − a − b + h, y = 6 − a − c + h, z = 6 − b − c + h.

They must be nonnegative. For the X,Y join, when a = 3 we need y ≥ 3. Indeed the two distinct D sets each consist of two points of Y outside X and Z. At a = 4 we need x + y ≥ 3 for the same reason applied to the symmetric difference. At a = 5 we need x + y ≥ 1. Apply the same conditions to b,x,z. There are 29 quadruples after the support and triple-intersection restrictions, and none passes both join tests. The loops over a,b,c in 3–6 and h in 0–3 are given in boundary.py.

### Two full cells

The remaining 24 records have sizes 10,10,9,9. Order the supports as X,X′,Y,Y′, with the full cells first. The join counts in pair order 01,02,03,12,13,23 are six copies of each of

    (0,3,3,3,3,0)   (0,2,2,2,2,2)   (3,0,3,3,0,3)   (3,3,0,0,3,3).

For either of the first two patterns both full cells join Y. Their intersections with Y have sizes at least three and share at most one point. One has size exactly three since Y has only six points. Its D needs two points of Y outside both full supports, but their union already uses at least five points of Y.

In either other pattern the full cells join each other, as do the two smaller cells. Rename the smaller cells so X joins Y and X′ joins Y′, both with multiplicity three. The overlap of X and X′ is at least four, so the overlap of X and Y is exactly three by the triple-intersection bound. All three D sets of this mixed join must use only the three points of Y outside X. They cover those points and avoid Y′. Hence Y ∩ Y′ is inside X. Symmetrically it is inside X′. It has size at least three by the nine-nine test, contradicting the bound of one on X ∩ X′ ∩ Y.

Thus the extended hand argument, subject to its finite checks, gives a proposed **MeetingBound 4 50**. It would give disjoint degree at least 19 at size 69. The Coq result is still 54. The files [cells.py](cells.py) and [boundary.py](boundary.py) run in sequence using only standard Python. The code checks the finite inputs and arithmetic, with the link to arbitrary four-set families supplied by the arguments above. The most useful next formal target is the three-cell test through 51, which already suffices for Crowns.if_meeting51.
