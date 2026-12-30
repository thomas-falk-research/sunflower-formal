# Overlaps of singleton cells

The following checks use the existing census and the same Regular predicate. A large cell at x consists of at least nine triples in the link at x missing the other three root points. It has a six-point support X. Fix a complementary row, whose two points off the root form D. Put r = |X ∩ D|. For any C ⊆ X ∩ D and any h-element subset S of X outside D, Design.few_hit gives a triple meeting D in exactly C and S in at most

    few (cell size) r |C| h

points. The small table is tested universally on single designs. The proof pulls arbitrary subsets back along the bijection supplied by census_complete, so it does not require coordinating the labels of two designs.

Take two cells with supports X and Y. Choose C = X ∩ Y ∩ D and S = (X ∩ Y) ∖ D. First apply the table on X to get A. Use A ∩ S as the target on Y, with the same C. If the second bound were zero, the resulting triple B would satisfy A ∩ B = A ∩ D = B ∩ D = C. Petals.collision lifts that equality to a sunflower in the original four-sets. Crossing.forced_hit therefore forces a positive second bound. Apply this argument in both orders.

Venn.join_rule gives overlap at least three, at least four for two size-ten cells, and the additional restrictions on D at overlaps three, four and five with a size-ten first cell. Only these implications are claimed. For example, the proof does not need to characterize all realizable pairs at overlap five.

The disjoint-cross logs record a separate build over the digest-matched parent closure, 12 assumption reports, and the recursive check of the four added modules. Two negative controls reject lowering a table entry and incorrectly demanding overlap five for two full cells. The broader orbit enumeration in cells.py and boundary.py uses a different calculation.
