# The mean meeting problem at 69 rows

**Unconditional bound.** [The Coq proof of g(4) ≤ 77](search/disjoint/Bound77.md) forces a three-petal sunflower among 78 distinct four-sets on arbitrary support. The [all-eleven path cut](search/disjoint/Eleven.md) also applies at 69. The target of 68 remains open here. [Five-group reduction at 78](search/disjoint/Wheel78.md) · [Previous bound of 78](search/disjoint/Bound78.md) · [Earlier research assessment](search/disjoint/FieldCheck.md).

[Order-77 obstruction](search/disjoint/Wagner77.md). The complete Wagner blow-up case is now excluded on arbitrary support. The unrestricted order-77 case remains open.

[Ordered completion graphs](search/small/Pairs.md) · [Current results](search/graph/Proof.md) · [Exclusion of ten](search/zero/README.md) · [Verification record](Verification.md) · [Exceptional root classification](search/nine/README.md) · [Named model](Named.md) · [Previous session brief](CONTINUE.md) · [Historical experiment archive](https://github.com/thomas-falk-research/sunflower-formal/tree/1e81fd597df00f6fced3d58b421b8ed08e16264f/research/session-archive)

**Status.** A sunflower-free family of 69 distinct four-sets on 18 support points with degrees from 13 through 16 needs **at least twelve exceptional links**. [Twelve.graph_budget](search/graph/Twelve.v) gives the general inequality 728 |F| − 2550 |support| ≤ 391 e in this degree band. The mean bound of 42 follows in the band for at most eleven exceptions or at least 19 support points. It also holds when all degrees are at most 15.

[Marking replacement points](search/graph/Proof.md) excludes [all 121 remaining profiles at eleven](results/graph-excluded.csv) and [106 more at twelve and thirteen](results/graph-low-excluded.csv). This leaves **1,129 histogram pairs** in the band. The [new reduction](search/graph/MoreMarks.v) is `MoreMarks.marked_reduction`. The unrestricted mean theorem and the independent `IotaAtMost 4 27` requirement remain open.

Let F consist of 69 distinct four-element sets, with no three distinct members having equal pairwise intersections. The empty common intersection is allowed in the definition of a sunflower. The support consists only of points appearing in some member. Write d(x) for the number of members containing x, Δ for the maximum degree, and M for the number of **ordered** meeting pairs including the diagonal. There are 276 point incidences. M is odd because the 69 diagonal entries contribute 69 and the rest occur in symmetric pairs. The first violation of the mean bound would be M = 2,899.

**Unrestricted graph route.** [MeetingBound 4 50](search/disjoint/Overlap.md) and [IotaAtMost 4 34](search/disjoint/Coverage.md) bound every disjoint degree between 19 and 34 in a hypothetical 69-row family. [Three69](search/disjoint/Three.md) forces 11111, 11112 or 11212. The [four-row computation](search/disjoint/Bundles.md) is now certified in Coq. One adjacent seed pair has at least five common neighbors outside the pentagon. The [exterior triangle bounds](search/disjoint/Triangles.md) give at most 12 width-two rows for selected 11111 and seven for selected 11112. The [common-neighbor search](search/disjoint/Heavy.md) gives a computational upper bound on two edges of 11212. The mean hypothesis, IotaAtMost 4 27 and unconditional 68 remain open.

## What a violation would require

The following simultaneous necessary conditions follow from [Bounds.v](proof/Bounds.v), [Heavy.v](proof/Heavy.v) and [Final.v](proof/Final.v). The upper endpoints describe relaxations. Attainability by an actual family is unknown.

| Δ | Maximum support of a violation | Maximum M established here |
|---:|---:|---:|
| ≤ 15 | No violation | 2,897 |
| 16 | 36 | 3,105 |
| 17 | 48 | 3,295 |
| 18 | 60 | 3,311 |
| 19 | 67 | 3,311 |
| 20 | 72 | 3,311 |

Every violation needs at least 15 support points. Every row has at most two points of degree at least 19. Those points together use at most 138 incidences, so there are at most seven. No point can have degree above 20. The 3,311 entries use the earlier [weighted theorem](Weighted-proof.md) and parity. In the band 13 ≤ d(x) ≤ 16, a violation needs exactly 18 support points and fails at least one of the two incidence conditions in [Band.v](proof/Band.v).

The new reduction is an equivalence between the mean theorem and exclusion of the remaining families. The predicate retains the numerical violation and the original family requirements. It gives a bounded search domain, with no claim that the search has been exhausted. [Parity.v](proof/Parity.v) and [Final.v](proof/Final.v) keep the two hypotheses for a family-size bound of 68 explicit. Those are exclusion of the remaining families and the intersecting-family bound `IotaAtMost 4 27`. No unconditional family-size bound of 68 follows from this run.

## How the search and proof interact

1. **Price each link.** For point x, remove x from every row containing it. This gives a family L of d triples. For each ordered pair in L whose intersection has size j = 0, 1, 2, 3, assign respectively 18, 9, 6, 5. Call the sum V(x). A meeting pair of distinct original rows with intersection size i contributes i times the price at j = i−1, always 18. A diagonal pair contributes 20. Thus the global sum is 18M + 2|F|. [Lift.v](proof/Lift.v) and [Dual.v](proof/Dual.v) formalize the counting used for its lower bound. [Rebate.v](proof/Rebate.v) exposes the inequality in the direction needed by the optimizer.
2. **Bound each price.** The disjointness graph in every positive-rank link is triangle-free. If m is its maximum degree, its ordered edge count is at most both 2m(d−m) and 2⌊dm/2⌋. A second application one rank lower gives V(x) ≤ 8d² + 10 min(2m(d−m), 2⌊dm/2⌋) ≤ 13d². [Pressure.v](proof/Pressure.v) and [Energy.v](proof/Energy.v) also give a direct inequality tracking triple intersections. These are upper bounds for arbitrary finite supports.
3. **Use the triple catalogue.** At m ≥ 8 the link partitions into two intersecting blocks. The catalogue controls each block price, including an additional charge 3c(3−c) for one chosen point of multiplicity c. This charge is subadditive on nonnegative inputs. Cross-block ordered pairs contribute at most 36 per unordered pair. [Blocks.v](proof/Blocks.v) proves transfer through relabeling and set equality. [SplitCost.v](proof/SplitCost.v) gives V(x) + 3c(3−c) ≤ 2,883 at d = 15. [Spectrum.v](proof/Spectrum.v) handles larger degrees including links with m below eight.
4. **Optimize integer counts of degrees.** The 276 incidence slots are split into point degrees. For the degree-15 problem the maximizing histogram before the last cut is eighteen points of degree 15 and one of degree 6. The successive numerical ceilings on M are 2,943, 2,937, 2,901 and 2,897. The stages use the quadratic bound, parity of link disjoint counts, the block bounds and a degree-six pivot. The [experiment log](results/experiment.log) records both independent dynamic programs.
5. **Transfer the charge through a shared pair.** Fix a point y of degree six. For each other point x use c equal to the number of rows containing both x and y. The diagonal charge is zero. The codegree is the same in either direction. Charge every other point and subtract the same sum at y. The price left at y is at most 15·6² − 25·6 = 390. Every other point has charged price at most 2,883 d(x)/15. This gives 18M + 138 ≤ 18·2,883 + 390 = 52,284. If there is no degree-six point, two affine inequalities and integrality of the count of points of degree at least seven give the same ceiling. See [Mean15.v](proof/Mean15.v). Increasing the charge coefficient to four fails on catalogue entries 59, 61, 64 and 67, numbered from zero.
6. **Certify the unrestricted search.** [Integer.v](proof/Integer.v) verifies all transitions of tables generated by [certificates.py](search/certificates.py). A support bound uses one reserved incidence per point, leaving 276 minus the support size to optimize. The price is reduced by five per incidence so a singleton has zero residual cost and reward. The final calculation splits out degree-19 and degree-20 points. [Dense.v](proof/Dense.v) excludes a low-peak link at degree 19 because its 57 point incidences would have to occur in groups of six. [HeavyTable.v](proof/HeavyTable.v) checks the local multiplicity constraint against the compatible profiles. [Final.v](proof/Final.v) combines these facts with the degree-18 table and verifies every allowed high-count pair. This last step improves the earlier support ceilings 69 and 80 to 67 and 72.

## A false lead that generated a new cut

The aggregate equations admit 12 degree-15 points and six degree-16 points at M = 3,009. There are actual small sunflower-free stars achieving each of the two separate prices, 2,883 and 3,284. They are constructed in [Tests.v](proof/Tests.v). Combining their local records into a single 69-row family fails.

For a row R containing x, count an incidence when the meeting part of the x-link at R has size at least eight and each of the three other points of R can be replaced to obtain a different member. The two example centers have three and six counted incidences. Both pass two local checks. Their meeting parts are intersecting, and distinct nonempty replacement labels in the other positions have distinct exterior points.

If all point records pass the checks, at most one incidence per row can be counted. Two would force all four replacements to exist. Then a row meeting R at just two points would have to include both corresponding exterior labels. This allows at most one row for each pair, and leaves the meeting part of each link at size at most seven. The proposed records demand 12·3 + 6·6 = 72 incidences in just 69 rows. [Matching.v](proof/Matching.v) and [Gluing.v](proof/Gluing.v) prove this obstruction. It rules out the specified simultaneous records. Other records with those degrees or that meeting total remain possible in the relaxation.

The [shared-link proof](Overlap.md) excludes every 18-point configuration in this band with at most two exceptional links. An exceptional link contains two disjoint triples that both meet a third triple. The exclusion holds independently of the mean. The [simultaneous-colour proof](Colour.md) strengthens this to at least **four** exceptional links. Two integer candidates that balance the row and block signatures fail separate codegree tests. The [exterior and tetrahedron argument](Named.md) now gives **36 + A ≤ 7e**, where A counts rows with only exceptional points and e counts exceptional links. [Shared completion graphs and replacement flags](Seven.md) exclude six as well. The [exceptional-link extension proof](Eight.md) excludes seven, including all mixed degrees. The [refinement](Refined.md) leaves 2,750 histogram pairs from eight through eighteen, including 291 at eight. [The next two inequalities](search/nine/README.md) remove all 291 at eight and all 390 at nine, including 274 and 372 mixed cases respectively. [Three degree-sensitive schedules](search/range/Range.v) reduce the ten-exception list to twenty cases. [Marking the neighbours inside each exceptional link](search/zero/README.md) then closes all twenty, including four cases of equality in the first schedule.

## Reproduction

The sources are self-contained in this repository against the upstream Coq modules at base commit `daee186ad4f28b7ee6006cdca1749c5b76534dad`. Verified with Coq 8.18.0, OCaml 4.14.1, GNU Make, Bash and Python 3.12.14. No Python packages or remote data are required. From this directory run

```sh
bash check.sh
```

The script builds the upstream dependencies, the 127 local proof modules, 25 additional modules for the refinement and the 45 modules under `search/nine`. It checks the complete dependency closure of `PairMultiplicity`, `NeighbourControl`, `Five`, `Identities`, `Records`, `SixEdges`, `Seven`, `Eight`, `Rooted` and `Refined` with `coqchk -bytecode-compiler yes`. The supplemental `Cycle` result and separate arithmetic diagnostics have their own recursive checks. The script also runs independent exact tests, 46 paired compiler tests and groups of 122, 16 and five named assumption audits. The new checks add a recursive run on `Range`, `Witnesses` and `NamedDegrees`, including 35 additional price and profile modules. They add 50 assumption audits and 17 paired compiler tests. The joint check also covers the 20 modules under `search/zero`, including 31 further statement audits and six paired controls. It then checks 49 further modules, 42 statements, six changes to independent specifications and two paired list comparisons for the additional tests at eleven. Four modules on ordered completion graphs add six statement checks and two compiler controls. The small-component stage uses 35 modules and adds 26 statements and 16 paired comparisons covering the full profile lists before and after the small-component tests. The marked completion graphs add 28 modules, 47 statement checks and ten more paired list checks. Allow several hours for a full replay, depending on the machine. The experiment only can be repeated with `python3 search/test.py`. To regenerate numerical data deliberately, use `python3 search/certificates.py` and then rerun the full check.

- [Marked completion graphs](search/graph/Proof.md) · [Global integer model](search/graph/README.md) · [Profile counts](results/graph-counts.txt) · [1,129 remaining pairs](results/graph-remaining.csv)
- [Small components](search/small/README.md) · [55 further exclusions](results/short-excluded.csv) · [previous ledger](results/short-coverage.json) · [1,356 remaining pairs](results/short-remaining.csv)
- [Eleven and above](search/eleven/README.md) · [22 further exclusions](results/eleven-excluded.csv) · [previous ledger](results/eleven-coverage.json) · [139 at eleven](results/eleven-remaining.csv)
- [Marked exceptional links](search/zero/README.md) · [20 exclusions](results/zero-excluded.csv) · [profile ledger](results/zero-coverage.json) · [counts](results/zero-counts.txt)
- [Three earlier bounds by degree](search/range/README.md) · [616 exclusions](results/range-excluded.csv) · [previous ledger](results/range-coverage.json) · [remaining counts](results/range-counts.txt)
- [Five roots and ten-link bound](search/nine/README.md) · [291 exclusions](results/nine-excluded.csv) · [390 exclusions](results/ten-excluded.csv) · [remaining counts](results/ten-counts.txt)
- [Degree refinements and five-cycle theorem](Refined.md) · [proof](search/eight/Refined.v) · [64 further exclusions](results/refined-excluded.csv) · [remaining profiles](results/refined-coverage.json)
- [Eight-link theorem](Eight.md) · [proof](proof/Eight.v) · [199 exclusions](results/eight-seven.csv) · [intermediate ledger](results/eight-coverage.json)
- [Earlier seven-link results](Seven.md) · [proof](proof/Seven.v) · [case ledger](results/seven-coverage.json) · [counts by label](results/seven-labelled.json)
- [Six-link results, exact theorem statements and optional optimization commands](Named.md)
- [Coverage by exceptional degree histogram](results/named-coverage.json) and [integer checks](results/named-certificate.log)
- [Colour audit](results/colour-audit.log), [integer checks](results/colour-checks.log) and [rejected assembly](results/assembly-run.log)
- [Shared-link checks](results/overlap-tests.log) and [recursive kernel transcript](results/overlap-kernel.log.gz)
- [Baseline clean compilation and assumption reports](results/build-verified.log)
- [Recursive kernel check summary](results/kernel-verified.log) and [compressed transcript](results/recursive.log.gz)
- [Search and direct bitset controls](results/experiment.log)
- [Paired compiler mutation tests](results/mutations.log)
- [Local profile search](results/profile-probe.log), [50-row data](results/Family50.csv) and [exhaustive witness replay](results/witness.log)

The tests include a real 50-row family with a row meeting 44 members. Its mean is 32.8, which illustrates the distinction between a pointwise claim and the mean. The tests also check 128 deterministically sampled subfamilies and their relabelings. Sampling provides implementation checks only. The Coq proofs use universal arguments and checked finite tables. This project has not undergone independent peer review.
