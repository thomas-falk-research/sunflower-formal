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

## Reducing the choice to eight cycles

The stronger argument at a triple side uses the same seven or more replacement rows. Write x for the point of b in c and y for the point of e in d. Let H consist of c and the rows missing d. Write K for the singleton triples at x relative to c in H, formed by deleting x. It contains B = b ∖ {x}. Let G denote the free replacements of a above. The count gives |K| + |G| ≥ 17.

Suppose that every free replacement has both new widths two. It uses two points of B and two points of E = e ∖ {y}. It meets every member of K, since otherwise it and the restored singleton row and d would be a disjoint triangle. Group G by its three possible pairs Q in E. Each column has at most three members by the exact pair-cell bound at e. One must have three.

* For a full column, no member of K contains Q. Such a member must hit B, so restoring x gives an additional row meeting e in exactly Q.
* Each member A of K with at most one point of B must meet Q. Otherwise the three rows of the full column must all contain the same point of B as well as Q, exceeding the triple codegree bound of two.
* If |K| ≥ 9, every pair of its support occurs in K by Labels.all_pairs. Thus at most one point of Q belongs to this support. Witness.outside_witness supplies an A as above avoiding that point, a contradiction.
* Otherwise |G| ≤ 9 forces |K| = 8 and all columns full. Take the same witness with no forbidden point. It meets all three pairs of E, so it contains one, also impossible.

Hence some replacement has a side of width one and both new widths below three. NineSeeds.lower_three proves directly that any circuit with a triple side permits one of the last eight types of Pentagon.shapes.

For the remaining case 12222, suppose no such choice is possible. For each R missing c and d, the circuit R,b,c,d,e can only have shape 12222 or 22222. Either both widths Rb and bc equal two or both widths de and eR equal two. Thus R belongs to at least one of the exact pair cells on b ∖ c and e ∖ d when the corresponding side has width two. Each such cell costs at most three. Over five rotations each width-two side is used twice, giving an upper bound of 24. On the other hand each row misses at most two of the five cycle rows, and a missed pair must be consecutive in intersection order. Consequently the sum of common disjoint neighbours over those pairs is at least 5·19 − 69 = 26 by EightSeeds.load26. At degree 18 the corresponding lower bound would be only 21.

EightSeeds.unrestricted_branches suffices with the following choices, up to rotation and reversal.

    11111   11112   11113   11122   11212   11213   11222   12122

All rows still use at least two points of the chosen cycle support. This is an existence theorem for the choice of seed. It allows additional circuits of the other four shapes in the same hypothetical family. The [independent check](grid_check.py) directly counts possible pairs for each column in 980 cases, tests the width and adjacency masks and rejects two false strengthenings. See [the counts](../../results/disjoint-grid.txt), [90 statements](../../results/disjoint-eight-review.txt) and [recursive check](../../results/disjoint-eight-kernel.log.gz) covering 348 libraries with 133 matching project objects.

## Excluding peak seven

The three systems left by Thin.three_left admit a common refinement. Call the seven disjoint triples A, in the coordinates given by the catalogue. Keep those avoiding labels 5 and 6, giving a nonempty block A₀ of support S. Keep also the triples meeting Y that miss S, giving the second block B. Each such triple misses any fixed triple of A₀, so B is intersecting. By LocalToll.map_payment, at most j triples meeting Y are discarded. Their projections onto the support of A must be among j pairs meeting S, each already used in A. Thus d − 7 − j ≤ |B| ≤ d − 7.

An outside row must cover both blocks and indeed the whole of A. Charge first for rows meeting a chosen set of points in B, using the maximum degree and subtracting observed incidences in B. The remaining rows need at least two points each in S and in the support of B. The two supports are disjoint. When B needs more than two points there are no remaining rows. Otherwise the two pairs determine the entire outside row.

For a pair covering A₀, test whether it misses a triple of A contained in S ∪ {5}. If so, the other pair must contain the actual point named 5 in the coordinates of A. Write a and b for the numbers of unmarked and marked first pairs. If the B choices consist of n pairs of maximum point degree m, there are at most an + bm combinations. This needs no alignment of the two catalogue labellings. In particular, 5 might be absent from the support of B.

| Seven-triple index | j | a | b | Tested degree and B combinations | Worst bound on total rows |
|---:|---:|---:|---:|---:|---:|
| 59 | 1 | 2 | 3 | 80 | 30 |
| 60 | 3 | 1 | 3 | 193 | 32 |
| 65 | 1 | 2 | 3 | 80 | 30 |

These worst values concern the three specified cases only. The [literal computation](point_check.py) tries every possible position for label 5, including absence. The [results](../../results/disjoint-point.txt) show 15 failures if all pairs are left unmarked. Coq checks the sufficient strict inequality against 35 in PointPrice.table7. MarkedCovers.constrained_pairs applies it to actual outside rows, and PeakSix.eliminate_seven discharges the last peak-seven cases.

By Short35.reduction69 either there is a regular intersecting 35 with a nonsplit maximum-degree link of size 13 through 17 and peak at most six, or the eight-type cycle alternative holds with minimum disjoint degree 19. The support bounds at degrees 16 and 17 are retained. Both premises of Short35.via_eight_short require further work.

The [stage audit](../../results/disjoint-short-review.txt) has 104 closed assumption reports. The [recursive kernel log](../../results/disjoint-short-kernel.log.gz) covers all 50 graph modules and their dependencies, 353 libraries in total. The [test transcript](../../results/disjoint-short-tests.txt) includes seven positive and negative compiler pairs. The two new tests try a one-point avoidance claim at size eight and remove the forced-point saving at peak seven. Both modified inputs fail.
