# Overlaps of singleton cells

The following checks use the existing census and the same Regular predicate. A large cell at x consists of at least nine triples in the link at x missing the other three root points. It has a six-point support X. Fix a complementary row, whose two points off the root form D. Put r = |X ∩ D|. For any C ⊆ X ∩ D and any h-element subset S of X outside D, Design.few_hit gives a triple meeting D in exactly C and S in at most

    few (cell size) r |C| h

points. The small table is tested universally on single designs. The proof pulls arbitrary subsets back along the bijection supplied by census_complete, so it does not require coordinating the labels of two designs.

Take two cells with supports X and Y. Choose C = X ∩ Y ∩ D and S = (X ∩ Y) ∖ D. First apply the table on X to get A. Use A ∩ S as the target on Y, with the same C. If the second bound were zero, the resulting triple B would satisfy A ∩ B = A ∩ D = B ∩ D = C. Petals.collision lifts that equality to a sunflower in the original four-sets. Crossing.forced_hit therefore forces a positive second bound. Apply this argument in both orders.

Venn.join_rule gives overlap at least three, at least four for two size-ten cells, and the additional restrictions on D at overlaps three, four and five with a size-ten first cell. Only these implications are claimed. For example, the proof does not need to characterize all realizable pairs at overlap five.

The disjoint-cross logs record a separate build over the digest-matched parent closure, 12 assumption reports, and the recursive check of the four added modules. Two negative controls reject lowering a table entry and incorrectly demanding overlap five for two full cells. The broader orbit enumeration in cells.py and boundary.py uses a different calculation.

## Bounding meetings by 51

Spokes and Labels test pair completions and transfer them back to actual triples. With two completions each at the first two cells and one at a third, one can choose three equal or three distinct completions. Either choice lifts to a sunflower. Thus two full cells and a third large cell have at most one common support point. Triangle.one_full also treats a single full cell. When three points are shared, either some pair on the second side has two completions or every point outside the three completes a pair in them. If the other two supports intersect only in those three points, each such outside label must be on the full side, by the distinct-representatives obstruction. Reversing the two smaller cells then gives a contradiction.

Wedge.wedge forbids a third large cell joined to both full cells. This strengthens the triangle test in the original hand calculation. The two overlaps with that cell are at least three and sum to at most seven. A join at overlap three requires two points in that cell outside both full supports, where at most one remains.

Permuter checks the obstruction in all orders. Ranking and Scoring keep the original compatibility predicate and use a loss at each singleton relative to its individual cap. A sum strictly over the cutoff forces each loss below the difference between the capped sum and the cutoff. This justifies the finite search even for rows whose singleton counts fall below the large-cell regime. The kernel checks the search in FiftyOne.table51. Graph51.meeting51 discharges the explicit hypothesis of Crowns.if_meeting51. Graph51.unrestricted69 has only regularity and size as premises. The disjoint-fiftyone records include the separate build comparison and all 33 assumption reports.

## Bounding meetings by 50

Multiplicity.many_tails uses the distinctness of actual four-sets. If two complementary rows must draw their two-point remainders from the same set, that set has at least three elements. At overlap four the set used is the union of the two private regions. At overlap three it is just the private region on the second side.

Corners.no_fan combines these facts with the one-full-cell inequality. Corners.inside_corner shows that when the two full cells are joined, a mixed join of multiplicity at least two forces the overlap of the two smaller cells inside the first full support. Applying it in the opposite order would force this overlap inside the second as well. A join between the smaller cells would then contradict Triangle.two_full.

Graph50.meeting50 and Graph50.floor19 are closed theorems. The latter applies to each member of every regular family of size 69. The disjoint-fifty records give 120 matched project objects, 45 closed assumption checks, and a recursive audit of 333 libraries. The independent ranking.py replay checks all scores down to 50. At 51 the stronger wedge removes 12 records that survived the older triangle check. The fan eliminates 40 and the square eliminates the remaining 12. At 50 there are 219 surviving local records. These give no construction and do not prove sharpness.
