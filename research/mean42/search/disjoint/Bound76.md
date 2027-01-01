# Every 77 distinct four-sets contain a three-petal sunflower

[SeventySix.v](SeventySix.v) proves both statements on arbitrary support.

* `SeventySix.g4_76 : GAtMost 4 76` bounds the size of a sunflower-free family.
* `SeventySix.upper_bound_4_3_77 : UpperBound 4 3 77` gives the forcing threshold.

The [formal definitions](../../../../coq/Sunflower.v) require four
different elements in each row, identify equal sets under reordering,
and allow an empty core. The result lowers this branch's [unconditional
bound of 77](Bound77.md) by one. The numerical bound 76 also appears in
[an earlier conditional theorem](../../../../coq/CensusIota.v).
The new proof has no census or published meeting-bound premise. It
does not settle the target of 68, the exact value, or general rank.

## Two local improvements

Suppose there are 77 rows. Join two if they are disjoint. A triangle
would be a sunflower. Each disjoint neighborhood is therefore
intersecting and has at most 34 rows by the earlier four-set theorem.

* The [maximum of 49 meetings](Meeting49.md) forces minimum degree 28.
* The [mean of at most 47 meetings](Average47.md) forces total degree
  at least 77 × 30 = 2,310.

These count the root as meeting itself. Subtract 28 from each degree.
Every excess lies between zero and six and their sum is at least 154.

## The eight-position obstruction

Use [apart80](PathGraph.v) for the relation of having no common
disjoint neighbor. Disjointness implies this relation. The proof
allows missing disjoint edges. The [frame](FrameBound77.v) records
specified pairs in this relation. A row can hit at most three of
the eight positions, so the sum S of excesses on the frame is at
most 3 × 77 − 8 × 28 = 7. A nonempty common neighborhood has at least
3 × 28 − 77 = 7 rows. In the completion argument two opposite such
neighborhoods would need 14 units from a deficit budget of at most
seven if no disjoint pair connected them.

On a full frame of maximum S write the excesses in cyclic order as
g₀ through g₇. The [charging argument](Charge77.v) bounds total
excess above by

    42 + 8 S − ∑ᵢ gᵢ (S − gᵢ₋₁ − gᵢ − gᵢ₊₁) ≤ 98.

A row missing the three-hit target costs at most six. For a row
hitting three positions, the allowed triple lets it replace a
position in a full frame. Maximality bounds its excess by that
position's excess. The cyclic charge accounts for both kinds of
rows, and the displayed loss is nonnegative. The upper bound of 98
contradicts 154. The proof lowers an integer budget until no full
frame remains. It requires no classification into complete blow-ups.

## Five groups and no surviving sizes

[Groups77.v](Groups77.v) combines frame exclusion with the earlier
independent-corners argument and the five-cycle reduction. It gives
five nonempty groups in cyclic order. Each union of neighboring groups
is intersecting. For each group, only the two groups at distance two
can supply disjoint neighbors. Their combined size is between 28
and 34. Every meeting across one of these diagonals consumes capacity
at both endpoints.

[Prices77.v](Prices77.v) uses the path inequalities from
[CostPath.v](CostPath.v). Across the five paths it tries the possible
sides of the inequalities, using a maximum for repeated demands on
one diagonal. It enforces the five capacity bounds and the total of
2,310. The finite test `empty77` rules out every case.
[SeventySix.v](SeventySix.v) then takes a 77-row subfamily of any
larger putative counterexample.

## Independent arithmetic and its limits

[g76.py](g76.py) enumerates 6,427 bounded frame vectors with maximum
charge 98. It finds 1,420 ordered five-group size profiles in 154
dihedral classes. Only 40 ordered profiles pass the individual capacity
and path conditions. The highest remaining upper bound on total degree
is 2,266, attained in the relaxation at (12,17,17,12,19) up to symmetry.
These counts and the sharper arithmetic maximum are external checks.
The kernel proof only needs the contradiction at 2,310.

At **76 rows**, the same calculations give floor 27 and total at least
2,204. The full-frame test leaves 8,736 ordered vectors, and the
five-group test leaves 615 ordered profiles in 66 classes. These
are necessary-condition tests. At this order even the completion
argument needs further work, since 2 × 5 ≤ 12. The surviving numbers
are neither realized families nor a partition of all hypothetical
counterexamples.

## Reproduction

Run `bash source76.sh` in this directory. It builds from source, checks
the kernel recursively, compares 131 new assumption reports against
their saved versions and runs the negative controls and independent
checks. The pinned toolchain uses Coq 8.18.0 and OCaml 4.14.1.
`python3 review_g76.py --rebuilt DIR` compares sources and compiled
objects for the full project dependency set. The graph-module import
audit has broader scope than the kernel dependencies of this theorem.

* [Recursive kernel log](../../results/disjoint-g76-kernel.log.gz)
* [All 228 project object hashes](../../results/disjoint-g76-closure-objects.csv)
* [39 graph-stage assumption reports](../../results/disjoint-g76-review.txt)
* [Joint import of 248 graph modules](../../results/disjoint-g76-joined.txt.gz)
* [Arithmetic and five negative controls](../../results/disjoint-g76-tests.txt)
