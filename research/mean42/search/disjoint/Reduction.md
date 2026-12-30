# Unrestricted reductions at order 69

The starting point is Graph51.unrestricted69, followed by Graph50.floor19. Both apply to the actual family of four-sets with no ceiling on individual point degrees. The row itself counts as meeting. See [the overlap argument](Overlap.md) and the exact statements in the results directory.

## Bipartite case

A bipartition of the disjointness graph partitions the rows into two intersecting families. Take 35 rows of a larger part. For this intersecting family L, fix a point x of maximum degree d. The link consists of the triples obtained by deleting x at x. Its peak is the largest number of disjoint neighbours of any one of its triples, measured inside that link.

Branches.focus35 gives the following restrictions on a possible L.

* The link is nonsplit. The maximum degree d is between 13 and 17 inclusive.
* At peak at most six the earlier support bounds apply. At degree 16 the support has 8 through 11 points, and at degree 17 it has 9 or 10. The common weaker range 8 through 11 is packaged in Branches.narrow.
* At peak seven, d is at most 16. At **every** triple Y with seven disjoint neighbours, those seven form one of the zero-based census entries 59, 60, 65.
* Peak eight is excluded. Larger peaks had already been excluded by the nonsplit condition.

For the new steps, Partial.partial_blocks applies the transversal prices of SplitThirty to any two subfamilies of the link on disjoint supports, each regular and intersecting. They need not exhaust the link. Outside rows must still hit both. The incidence allowance at a point subtracts its observed usage within its own subfamily. This remains valid if rows have been discarded. For a first block of size a between 6 and 8 and a second of size b, the checked range is

    13 ≤ d ≤ 16,    d ≤ 8 + b  or  (a ≥ 7 and d ≤ 10 + b).

At peak eight put the meeting part at Y on one side. It is intersecting by Links.cross_inter. In the disjoint part, keep the triples avoiding every possible projection of a meeting triple onto the disjoint support. Islands.isolated_six proves at least six remain. These blocks satisfy the first condition.

At peak seven keep the whole disjoint part. Discard meeting triples touching its support. If there are at most three possible nonempty projections and each is a pair contained in a disjoint triple, at most three rows are lost. Each pair has total codegree at most two, one of which has already been used. The retained meeting part is intersecting since it misses any fixed disjoint triple. These blocks satisfy the second condition. Thin.three_left identifies exactly which catalogue entries this test leaves open. The independent [literal replay](../../results/disjoint-partial.txt) checks the same input domains and tests a stricter price cutoff.

## Cycles with a triple overlap

Use intersection order a,b,c,d,e around the pentagon. Nonconsecutive rows are disjoint. If c and d share three points, at most ten of the at least 19 rows missing d can meet c. Such rows meet c only in its one private point. Among those missing both, a triple trace on b has to be the three points outside c and is unique if present. The same holds for e outside d. Slide.seven_free therefore gives at least seven choices R missing c and d with both new widths below three. Replacing a by R preserves the circuit. This gives a seed different from 11313 and 22222, including when the original triple edge is in a different position. The statement concerns the availability of an alternative seed.

The disjoint-branches audit includes 126 matching project objects, 64 closed assumption reports and the recursive check of the proof through Branches.via_ten_and_35. Both premises of that implication are open.
