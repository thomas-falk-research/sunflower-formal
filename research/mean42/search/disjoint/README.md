# Disjointness graph at 69 rows

**Unconditional bound.** [The Coq proof of g(4) ≤ 71](Bound71.md) excludes 72 rows on arbitrary support. The [four-group inequality](PathCut.v) also applies at 69. The target of 68 remains open here. [Research assessment](FieldCheck.md).

**Orders 69 to 71.** [The cap of 46 meetings](Cap46.md) leaves 44 through 46 as possible maximum scores at orders 69 and 70. At order 71 the maximum [must be 45](Exact45.md). Run `bash source_exact45.sh` for the proof build.

**Cycle analysis.** The order-specific cap and [IotaAtMost 4 34](Coverage.md) give disjoint degrees between 23 and 34 at order 69. The [four-row proof](Three.md) reduces the [previous five choices](Five.md) to **11111, 11112 or 11212** in Coq. The [trace cuts](TraceCuts.md) and the [four-row computation](Bundles.md) are certified. The [global label tests](Global.md) record additional experiments. The [exterior triangle bounds](Triangles.md) give at most 12 width-two rows for selected 11111 and seven for selected 11112. The [common-neighbor search](Heavy.md) covers seven edge classes. The unrestricted bound of 68 remains open. The sections below record the arguments in the order developed.

The [two-row tests](Joint.md) include exact price checks for all seven starting types and two false positives for 11111. The exterior equality used to reject those examples is checked in Coq.

For a clean build with Python 3 and g++ run `bash search/disjoint/fresh.sh` from research/mean42. Run `bash search/disjoint/check.sh` from research/mean42 after compiling the main proof dependencies through SplitLinks and Dense. The top-level check also calls this test. Coq 8.18.0 is the reference toolchain.

For any family F of 69 distinct four-sets with no three-petal sunflower, `edges69` proves at least 1450 ordered disjoint pairs. `graph69` proves an intersecting subfamily of size 30 or a closed disjoint walk of length five. No restriction on point degrees, support or intersection number is assumed. In a loopless triangle-free graph this walk is necessarily an induced cycle. The formal classification of that cycle is a separate step.

The argument partitions at a maximum-degree vertex. Under the negation of both alternatives let X and Y be its first and second neighbourhoods, and Z the remainder. Both neighbourhoods are stable. Every edge touches Y or stays in Z. For maximum degree d equal to 22 or 23 this bounds twice the edge count by 1402 or 1436 respectively. For d at least 24 the stable subsets of Z have size at most k = 29 − d, yet |Z| ≥ 11 + k. The recursive bound in `small_order` deletes a vertex and its neighbours, and `residual` uses a second partition when the degree in Z exceeds two.

This is a necessary condition on a counterexample. Neither branch has been eliminated.

## Exact reduction and a larger domain

`Pentagon.v` orders the five rows by intersection. The disjoint walk forces five distinct rows and forbids every chord. Consecutive intersections have positive weights with adjacent sums at most four. No point occurs three times. The weights therefore fix every two-row block and the remaining private multiplicities. `classify` proves coverage by the twelve dihedral representatives. `table_checked` checks the 57 ordered vectors and uniqueness of the representative per vector. `finite.py` independently constructs actual seeds, checks all triples and takes minima over all 120 row orders. The Coq coverage statement is about vectors, not a constructed relabelling function.

Every row misses at most two cycle members and uses at least two points on their union. `support_size` gives the exact size of the union as 20 less the weight sum. `via_pentagons` shows that excluding a regular intersecting 30 and excluding regular seeded 69s suffices for GAtMost 4 68. The former is weaker than IotaAtMost 4 27.

### The seven-cycle estimate

`Seventh.capped_pentagon` proves the bipartite-or-seeded alternative at 69 under **only** an upper bound of 16 on point degrees. It uses neither the 18-point hypothesis nor a lower bound on point degrees. In particular it covers the entire 1,129-profile ledger without removing any profiles. A bipartition gives an intersecting part of size at least 35 by counting.

Here are details of the strengthened estimate. The row bill and the bound 10 on each singleton cell give disjoint degree at least 18. Assume no five-cycle. From any vertex v the first two pieces have sizes at least 18, so the remaining set Z has size at most 33. Let B consist of vertices in Z reaching the second piece, and let C be the others. An edge in C would require two disjoint neighbourhoods of size at least 18 inside Z. If B has no edge then the first piece with B and the second with C are stable. Otherwise there is a closed seven-walk through v. Thus in the nonbipartite case **every** vertex lies on such a walk.

Any row has at most two neighbours on a seven-walk, and two must be at distance two. Write h for disjoint degree and e = h − 18. On any such walk the sum E of the seven excesses is at most 138 − 126 = 12. Hence e ≤ 12 globally. Consider a walk maximizing E. A vertex with two neighbours can replace the middle position i and its excess is at most eᵢ. With fewer neighbours charge 12 per missing incidence. Charging every neighbour of position i−1 by eᵢ only increases the bound. Thus

    ordered ≤ 69·18 + 12(12 − E) + 18E + Σ eᵢ eᵢ₋₁ ≤ 1506.

The last sum is bounded by xy + yz + zx ≤ 48, grouping positions by a proper three-colouring. Coq implements maximization by descending the upper bound until it is negative. The existing cap16 meeting bound forces ordered ≥ 1656. The finite script finds a tighter arithmetic maximum of 1494, which is unnecessary for the formal result.

The first historical kernel log covers the initial neighbourhood theorem. The subsequent recursive check includes the strengthened neighbourhood interface, pentagons and seven-walk estimates, with 294 libraries. The additional graph arguments are independent of the expensive marked-link search.

## Intersecting families

`Transversals.star_dichotomy` applies to any regular intersecting family with at least 21 members. Each point has degree at most 16 or has degree at most 18 with link disjointness peak at most 6. In particular, a 30-row solution must have maximum degree between 11 and 18. Point degrees 19 and 20 have been excluded here, including the case in which such a point is not maximal.

For a point x an outside row exists by the general degree cap 20. It hits every member of the triple link. At link peak at least 9, partition the link at a maximum disjointness triple. The two blocks are intersecting on disjoint supports. If the point degree is at least 17, their sizes are at least 9 and 7 since each has size at most 10. The formal catalogue check shows that the outside row would need at least three points in one block and two in the other. Peaks 7 and 8 already give the degree cap 16 by Links.cap16. At degree 19 or higher, Dense.peak19 rules out peak at most 6.

In an intersecting 30 all 900 ordered meetings occur. The existing total_value lower bound gives at least 16260. At maximum degree b the sum of local values is at most 13b times the 120 incidences, forcing b ≥ 11. This argument uses the family itself, without requiring it to be a particular neighbourhood in a larger family.

The disjointness replay requires the main dependencies through Dense, including Tests, Matching, Gluing and Band. The recursive audit including Transversals checks 303 libraries.

### No split maximum in the intersecting case

`SplitThirty.focus30` proves that any regular intersecting family of at least 30 four-sets has a maximum point x of degree 11 through 18, with an exceptional triple link. **Every** maximum point is exceptional by `maximum_exception` and the lower bound. Its peak is at most eight, or at most six at degrees 17 and 18. At family size at least 35 the lower endpoint increases to 13. Thus this also constrains the larger part of the bipartite branch when degrees are measured **in that part**. No inference about exception status in a larger ambient family follows.

Suppose the link at a maximum point of degree d splits into two intersecting blocks A and B with disjoint supports. A row avoiding x must hit every triple in each block. Each block is represented independently by the existing 72-entry catalogue. For one side choose a short list P of priced points. At most

    Σ over y in P of (d − number of triples on that side containing y)

outside rows can use those points. Maximality gives the first term, and the corresponding original rows containing x have already used the second. The proof transports these counts and traces across the two independent point bijections. Use price lists chosen among the empty list, the first or second point, or both, in the catalogue numbering starting at zero.

For a block of size 1–2, 3–8 or 9–10, respectively, the table asks that all transversals avoiding the chosen points have size at least 1, 2 or 3. It computes the number achieving that lower bound. When the two lower bounds add to more than four no rows remain. At equality the product of the two counts bounds the remainder, since the two traces then exhaust the four-set. This last step uses distinctness as sets. All prices are witnesses to upper bounds. Optimality is unnecessary.

* `Offers.checked` verifies sufficient prices for every ordered pair with sum at least 11. The Coq computation checks 2,609 ordered pairs at sums 11–20. It also checks distinctness of the catalogue representatives.
* `tickets.py` independently verifies this calculation by ordinary sets. Removing the two-point option fails on the singleton block paired with entry 71. The worst upper bound supplied by the best available prices is 29.
* `split30.py` records the initial search using unordered pairs at 11–16. Of 1,304 pairs, raw capacities handled 1,172 and one point handled 131. The final pair initially needed an integer solve. The formal two-point argument supersedes that solve.
* `short_link` and `short_support` show that at peak at most six each neighbour has link degree between d − 13 and six. With n points in that link, n(d − 13) ≤ 3d ≤ 6n. Thus d = 17 leaves n = 9–12, and d = 18 leaves n = 9–10.

Run `python3 split30.py > /tmp/split.jsonl` to rediscover the initial projection results. The replay check needs only Python's standard library and Coq after the main dependencies including Rates, Ledger and SplitLinks have compiled. See the 309-library audit in results/disjoint-split.log.gz and the exact statements and assumptions in results/disjoint-assumptions.txt.

## Lifting fixed projections

For a subset V of the support, take the trace of every row on V, with multiplicity. Suppose S consists of fully internal rows and a is one trace. For an internal point x, count all traces b containing x for which a, b and some s in S are distinct as sets and have equal pairwise intersections. Then

    count ≤ 6 (4 − |a|).

Indeed the original rows of a and b must share an exterior point, since s cannot change the three intersections outside V. Charge each b to such a point paired with x. Each pair occurs at most six times. This applies even if different b have different witnesses s. The proof needs neither the degree band nor a cycle.

`Exterior.exterior_load` proves this for any regular family. `Trials.no_trial` excludes all 91 listed trace multisets with their planted seeds. The exact predicate `realizes` uses a permutation of the projected rows and the ordered point list 0 through support − 1 for taking traces. Every rejection is for this specified data. No exhaustive generation theorem for the projections of any seed is asserted.

See [experiments and replay](Experiments.md) for the status of each branch, the orthogonal solver checks and the construction searches. The branch objectives GAtMost 4 68 and IotaAtMost 4 27 both remain open.

## The degree-18 obstruction

`Quartets.intersecting_cap17` proves that a regular intersecting family of at least 21 four-sets has every point degree at most 17. In particular the maximum in the 30-row problem is now in 11–17. The split exclusion still applies. At maximum degree 17 the link has peak at most six, support nine or ten and at least one point of degree six, by `focus17`.

For a regular triple link G put d = |G|, n = |points G|, qᵧ = degree of y in G, S = Σ qᵧ² and O = the ordered disjoint count in G. The rebate identity and second-layer Mantel estimate give

    4d² − 4O + 2d ≤ 3S.

Indeed the same token sum is 12d² + 6O + 2d − 3S by the intersection sizes and at most 8d² + 10O by Mantel in each pair link. At peak at most six, O ≤ 6d. Also d − 13 ≤ qᵧ ≤ M ≤ 6 for any upper bound M in this interval on the link degrees. Summing the nonnegative products (M − qᵧ)(qᵧ − d + 13) bounds S above by (M + d − 13)3d − M(d − 13)n. These estimates and Σ qᵧ = 3d give support windows 8–11, 9–10 and exactly 9 at d = 16, 17 and 18. When d ≥ 17, M = 5 would give 3S ≤ 45d < 4d² − 22d.

At d = 18, nine points force qᵧ = 6 everywhere. In any regular triple system with all degrees six, relate two rows when they share at least two points. For A and x in A, the related rows containing x form a group of three, since in the pair link at x these are the edges touching A without x. They intersect each other there by SixEdges.saturated_components. Any two rows related to A share at least one point x of A, so they are related to each other. The relation is symmetric and reflexive. For distinct x,y in A, the two groups cover the class of A and overlap in exactly two rows by SixEdges.saturated_points. The class therefore has four rows. Removing whole classes proves divisibility by four for the whole system, contradicting 18. No solver, fixed support labelling or numerical catalogue of degree-18 systems is used in this step.

`no_short18` rules out degree 18 with peak at most six even without the intersection hypothesis. The previous star dichotomy gives the stated bound for intersecting families. For the remaining cases, see the independent literal enumeration in [Experiments.md](Experiments.md). The [tensor note](Tensor.md) is a separate hand calculation.

## An individual ceiling and eleven sufficient cycle types

`Ceiling.meeting54` proves **MeetingBound 4 54**. In any regular family of four-sets every member meets at most 54 rows including itself. This is an individual bound. The stronger previously proved mean bound of 48 still supplies the global edge count. No support or point-degree hypothesis is added.

At a row write m for the number of marked points, p for the six exact pair cell counts and z for the four triple-cell labels, with zero for absence. A singleton cell has at most ten rows and an unmarked one has at most seven by definition. Thus the meeting count is bounded by

    1 + sum(p) + number of nonzero entries of z + 28 + 3m.

The existing map from arbitrary regular rows to compatible profiles is used unchanged. The new kernel computation checks this expression against 54 over every compatible entry. Independently, `python3 ceiling.py` rebuilds the triple views from sets and takes maxima 51, 51, 52, 52 and 54 for m from zero to four. Ten local records attain the final maximum before joint realizability is imposed. They refute lowering the cutoff to 53 **in this test alone**.

At 69 each row therefore has at least 15 disjoint neighbours. Every five-cycle has at least 75 incidences with its neighbours, of which ten are internal. With 64 remaining vertices some exterior row has two neighbours on the cycle. It replaces the unique row with those same two neighbours. This yields another induced cycle.

If both cycles had pattern 22222, every middle row would be covered by its two adjacent intersections in intersection order. In particular, for consecutive rows e, a, b with a replaced by R, every point of R is in e or b. In e it cannot be in d, so it is in a. In b it cannot be in c, so it is again in a. Hence R equals a as a set, impossible. Consequently the eleven other types suffice, even if a cycle of type 22222 also occurs.

* `Endpoint.eleven_or_thirty` proves the intersecting-30 or eleven-type alternative with no extra hypotheses.
* `Endpoint.capped_eleven` gives the bipartite or eleven-type alternative under the cap 16.
* `Endpoint.via_eleven` gives GAtMost 4 68 conditional on excluding regular intersecting 30s and regular 69s having a cycle among these eleven types.

The 14-module build and the 317-library recursive audit are in results/disjoint-exchange-{build,kernel}.log.gz. The 78 assumption reports are closed, and all 102 object digests match between builds. The final clean stage took 415.94 seconds. The earlier reductions remain available for comparison.

## The seven-cycle estimate at minimum disjoint degree 18

`Crowns.tight_graph` strengthens the upper bound from 1,506 to **1,422 ordered disjoint pairs**. It needs Regular 4, exactly 69 rows, no five-walk, and at least 18 disjoint neighbours per vertex, in the nonbipartite case. The unconditional lower bound of 1,450 therefore suffices for `Crowns.dense_eleven`. No point-degree cap is needed in that implication.

Take the maximizing seven-walk as above. For a middle position i consider the three neighbourhoods of i, i+3 and i+4 (indices modulo seven). They are pairwise disjoint by the absence of triangles and five-walks. Their complement has size at most 69 − 3·18 = 15. A vertex adjacent to both i−1 and i+1 lies in that complement. Charge its excess to the middle position, where replacement bounds it by the middle excess. Vertices with at most one neighbour still pay at most 12 per missing incidence. Using E ≤ 12 gives

    ordered ≤ 69·18 + 12(12 − E) + 15E ≤ 1422.

The program spaces.py checks all seven-position masks and the arithmetic. `Crowns.if_meeting51` derives the bipartite or eleven-type alternative from MeetingBound 4 51. At that checkpoint the individual bound reached 54. A [separate hand argument](Cells.md) for 51 and then 50 uses the interaction of different singleton cells. The distinction matters because a successful proof at 51 would apply the stronger graph dichotomy to **all** 69-row families.

The [86 statements with assumptions](../../results/disjoint-assumptions.txt) and [recursive audit](../../results/disjoint-crowns-kernel.log.gz) cover all 15 modules in check.sh. The new closure was built in stages, with Crowns added after the preceding 14-module test. The final stage checked all 318 libraries recursively, in a run taking 353.60 seconds including compilation of Crowns and the assumption reports. All 103 project objects matched the second build. Use fresh.sh for the combined clean replay. These counts cover the new proof dependencies. The full historical marked-graph rebuild is a separate experiment recorded at ff80e0c4.

## Earlier obligations at the 54 checkpoint

The formal path via eleven types requires excluding a regular intersecting 30 and regular 69s with one of the eleven specified cycles. At that stage the strongest formal intersecting reduction was Quartets.focus17. The [extremal projection certificates](Experiments.md) narrow the chosen cycle further in the numerical model. Their arithmetic and trace generation are independently replayed. A proof in Coq connecting these dynamic deletions to arbitrary families is outstanding. None of these statements settles GAtMost 4 68, IotaAtMost 4 27, the full degree-profile ledger, or the proposed equality at 54.

## Unrestricted dichotomy

The [overlap proof](Overlap.md) now supersedes the earlier 54 cutoff. Graph51.meeting51 proves MeetingBound 4 51, including the root. Graph51.unrestricted69 proves the bipartite or eleven-type alternative without any point cap. The previous hand notes and conditional tests are retained for reproducibility.

Graph50.meeting50 strengthens the meeting bound to 50. Graph50.floor19 therefore gives minimum disjoint degree 19 at order 69. See [the proof and audit](Overlap.md) and [the independent score counts](../../results/disjoint-ranking.txt).

[The two branches](Reduction.md) now reduce to a restricted intersecting family of 35 rows or a pentagon chosen from eight types. The earlier 30-row target remains of independent interest.

[The forced-point count](Reduction.md#excluding-peak-seven) excludes peak seven at the maximum point of the intersecting 35. The resulting formal dichotomy is Short35.reduction69. The 13 through 17 remaining degrees all have peak at most six.

The [two-unit slack argument](Slack.md) removes 11213 as the chosen extremal cycle in the independent numerical analysis. This leaves seven computational choices and eight in Coq.
