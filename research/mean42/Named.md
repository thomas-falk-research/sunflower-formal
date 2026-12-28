# Six exceptional links are necessary in the 18-point band

**Historical checkpoint.** The [seven-link theorem](Seven.md) supersedes the residual case list and build counts below. This note records the preceding theorem and the underlying labelled model.

For a family of 69 distinct four-sets on exactly 18 support points with all degrees from 13 through 16, **sunflower-freeness alone forces at least six exceptional links**. This excludes all configurations with four or five exceptions, including mixed exceptional degrees and rows consisting entirely of exceptional points. It does not require a violation of mean 42.

The primary proof is [Six.v](proof/Six.v). A second part of the result keeps track of the rows that have no split point. If there are exactly six exceptions there can be **at most six** such rows. The cases with six through eighteen exceptions remain open. No new upper bound of 68 is claimed.

## Theorems and scope

Use the repository's original set and sunflower definitions. A regular family is uniform of rank four, distinct up to set equality and free of three distinct members with equal pairwise intersections, including empty intersections. Write n for support size, d(x) for degree, M for the number of ordered meeting pairs including the diagonal, and L(x) for the link of x. A point is exceptional if some two disjoint triples of its link both meet a third. See [SplitLinks.obstruction](proof/SplitLinks.v). Write e for the number of exceptional support points, h for the number of these of degree 13, and A for the number of rows all of whose points are exceptional.

The only hypotheses of `Six.distribution_bound` and `Six.exterior_compatibility` are `Regular 4 F` and `in_band F`. Here `in_band` means 13 ≤ d(x) ≤ 16 at every support point. For any number of rows they give

```text
1440 |F| − 5040 n + 240 A ≤ 1680 e + 27 h
1440 |F| − 5040 n         ≤ 1707 e.
```

At 69 rows and n = 18 the second left side is 8,640. Five exceptions could pay at most 8,535. Moreover, the total deficit from degree 16 is 16 · 18 − 4 · 69 = 12, so 3h ≤ 12. Substituting into the first inequality and using integrality gives

```text
36 + A ≤ 7 e.
```

This is `Six.full_row_budget`. In Coq the definitions for A and h are `mass (full_rows F)` and `mass (low_exception F)`. The theorem `Six.at_least_six` takes regularity, length 69, the degree band and support size 18. Its corollaries `Six.no_four` and `Six.no_five` add the indicated equality on e and conclude False. For **any support size**, `Six.mean_with_five` takes regularity, length 69, the band and e ≤ 5 and concludes M ≤ 42 |F|. It uses the previously proved [band obstruction](proof/Band.v) to reduce a violation to n = 18.

The earlier checkpoint [79755dc9](https://github.com/thomas-falk-research/sunflower-formal/commit/79755dc9ece5704c809b85b9f492c9f6bc5b1d0f) had already excluded four using 96,000 |F| − 336,000 n ≤ 143,969 e. The current [Five.v](proof/Five.v) preserves that interface as consequences of the stronger result. Qualify the theorem names by module, since both modules contain an `exterior_compatibility`.

## How the exclusion works

The argument charges each incidence (x,R) once. The sum over any row is nonpositive. Lower bounds on the sums over individual stars then force many exceptions. The proof covers the original families by computing their local data directly. **No optimization run, solver status or unproved reduction to machine labels is used for the exclusion.**

### Recover a common exterior vertex

For a row R = {a,b,c,d} let p(x,y) count rows whose intersection with R is precisely {x,y}. Let z(x) denote the exterior point replacing x in R, with a separate absence value if there is no such row. Each replacement is unique when present by the rank-one bound. A present label is fresh if different from the other three labels. Coq uses masks of the singleton exterior sets, so the absent value 0 never collides with a natural-number vertex.

In the x-link let Y = R without x. Write k for the number of link triples that meet Y, counting Y itself. The rows through x that meet another member of R are exactly the original row, the three pair cells and the available replacements at the other positions. Thus

```text
k = 1 + Σ_{y in Y} p(x,y) + #{y in Y with z(y) present}.
```

Each point price at a split x uses the three counts, the three other split flags, the equality pattern of the three other labels and the freshness of z(x). Suppose y in Y is split and z(x) exists. In the y-link the replacement and every row of the exact {x,y} cell meet the image of R. They must meet one another. Their only possible common point there is z(x). Consequently **one and the same point** is present across the singleton cells for *all* other split positions in this block of L(x). When fresh it must also avoid the three visible replacement labels. This is [ExteriorPay.shared_exterior](proof/ExteriorPay.v), including transport through the catalogue relabeling.

By [separate_blocks](proof/SplitLinks.v) a split link consists of two intersecting blocks with mutually disjoint supports. The 72-entry [catalogue](proof/TripleCensus.v) applies separately to those blocks. It need not apply to an entire exceptional link. In each block test whether the common exterior point could exist. For an empty set of constraints leave both prices available. Otherwise intersect the specified exterior pairs and remove all visible replacement vertices. If no vertex remains, only the ordinary price is possible. In the other cases use the smaller of the ordinary and fresh prices.

[ExteriorBook.cert_blocks](proof/ExteriorBook.v) checks all colourings, including invariance under reordering each triple. For a block of size b the sum is at least 360(b − 7). Transport and addition give a lower bound of 360(d(x) − 14) at every split star. The independent checker reconstructs all 5,785 painted blocks. Allowing the fresh price everywhere would break 133 of these tests.

### Charge a common row

At an exceptional incidence k ≥ d(x) − 8 by the peak bound. The base charge is the negative of the following debit.

| k | 5 | 6 | 7 | ≥ 8 |
|---|---:|---:|---:|---:|
| Debit | 159 | 117 | 72 | 60 |

Mark an incidence if all three other labels are equal and present, the three p values at this point are at most two each, and they sum to at least five. At a marked exceptional incidence subtract another 60.

A pair of split positions with distinct present labels forces both exterior points on every exact pair row, hence p ≤ 1 by distinctness. Sort the split positions first and rename the labels by equality and absence. [ExteriorTable](proof/ExteriorTable.v) checks 52 label words and 4,096 count tuples for each positive number of split positions. Unlisted signatures use −2,160. The base bill is nonpositive except for an allowance of 60 at a marked final exception with three split positions. The additional debit above always covers this allowance. A row with no split position costs at most −240 directly. [ExteriorRows.net_row](proof/ExteriorRows.v) proves the inequality after undoing the sorting and label normalization.

The second integer implementation tests 707,648 admissible combinations across all five split counts, including signatures outside the catalogue. The maximum net costs in order from zero to four split points are −240, 0, 0, 0, 0. Removing the additional debit admits four failures. Dropping the split edge constraint admits 3,129 failures. These are failures of the specified price inequalities.

### Bound the number of extra debits

The difficult part is controlling the marked incidences without losing the gain at high degrees. [TightRows.shape_facts](proof/TightRows.v) gives 9 ≤ k ≤ 10. In L(x) the three equal labels produce all four faces of a tetrahedron on Y and the exterior point. Each vertex y of Y occurs in at most five link triples since its multiplicity is 3 + p(x,y). A pair of tetrahedron vertices already occurs twice. Any other triple meets the tetrahedron in at most one vertex.

* **Degree 15.** At least five triples miss a marked face. If one of its vertices meets another tetrahedron, the two sets of three faces at that vertex must overlap by the degree-five cap. Pair saturation puts the marked face in that tetrahedron. If the face misses the entire other tetrahedron, every triple disjoint from the face must intersect all four of its faces, because the disjoint neighbourhood is intersecting. Pair saturation would leave at most four such triples. Thus all marked faces lie in one tetrahedron. [Tetra.four_tight_faces](proof/Tetra.v) bounds their number by four.
* **Degree 16.** At least six triples miss the face. Represent their intersecting family H by the catalogue. Project another tetrahedron face to the support of H, obtaining a trace J of size at most one. A triple meeting Y outside the tetrahedron touches Y in just one vertex and misses the face opposite that vertex. Its trace t misses J and meets each member of H missing J, since otherwise there would be three disjoint triples. All opposite faces here have the same projection. Both traces belong to the permitted list from [Trace.shadow](proof/Trace.v). [ShadowCap](proof/ShadowCap.v) checks two alternatives for H and J. There are at most two possible traces, each a pair, or every trace contains a common vertex used at least twice in H. In the first case the pair cap gives at most four outside triples. In the second, the vertex cap of six leaves at most four. Adding the four faces gives k ≤ 8, contradicting k ≥ 9. See [TetraCap.tetra_ceiling](proof/TetraCap.v).

The resulting losses relative to 360(d − 14) are bounded as follows. At degrees 13 and 14 a marked incidence costs 120 including its extra debit.

| Exceptional degree | Bound on the loss | Value |
|---|---|---:|
| 13 | 13 · 159 − 360 | 1,707 |
| 14 | 14 · 120 | 1,680 |
| 15 | 360 + 15 · 72 + 4 · 60 | 1,680 |
| 16 | 720 + 16 · 60 | 1,680 |

Sum the star bounds, use Σ d = 4 |F|, and compare with the row sum at most −240 A. This proves the distribution bound above.

## Named optimization and independent checks

[model.py](search/named/model.py) uses 3,060 binary variables indexed by the four-subsets of 18 points. Every selected row contributes through that single variable to four degrees, six pairs and four triples. Every pair has a single list of two-point completions shared between both endpoint links. Every triple has a single replacement list. There are 153 unordered pairs and 816 triples including all zero counts. Each point has 17 named neighbours and seven bins for multiplicities zero through six. The bin counts are constrained sums of the selectors for these actual endpoints.

Every real family in the band on 18 support points maps into this model by any bijection of its support with 0 through 17. Select its rows, mark the actual exceptions and set each count, selector and bin from those rows. No exceptional label or degree is fixed in the global experiments. A run fixing e only fixes the sum of the exception bits. At e = 4 there is one possible all-exceptional four-set once the labels are chosen. The two presence cases are exhaustive. Neither a symmetry quotient nor an imposed order on the degrees is needed. Conversely a fully separated assignment describes a regular family since the selected masks are distinct, every support point occurs, and all three-row violations and both possible classification errors have been ruled out.

[Identities.v](proof/Identities.v) proves the following from the family definitions.

* `shared_completions` commutes the two links as actual lists. `named_pair` and `named_triple` express multiplicities by filtering the original family at distinct endpoints. `multiplicity_caps` gives q ≤ 6 and r ≤ 2 from the rank-two and rank-one bounds.
* `pair_budget` and `triple_budget` give Σ_y q(x,y) = 3d(x) and Σ_z r(x,y,z) = 2q(x,y). Absent neighbours contribute zero.
* `incidence_identity` gives k = Σ_y q(x,y) − Σ_{y<z} r(x,y,z) + 1 with y,z in Y. This is the union count of the three stars in the link, with the selected row counted once.
* `meeting_identity` gives 6M = 6Σ d² − 3Q2 + R2 − 6|F|. Q2 and R2 use ordered endpoints. Dividing by six gives M = Σ d² − Σ_{x<y} q² + Σ_{x<y<z} r² − |F|. The first three terms count a pair with intersection size j with weight j − binom(j,2) + binom(j,3). The only excess occurs at j = 4, exactly the diagonal by distinctness. The solver implements the squares by one-hot integer selectors.

The solver tests M ≥ 2,899. Its initial model is a relaxation. For each candidate it adds inequalities forbidding every triple of rows with equal intersections, including empty cores. A false split label adds a witness implication from three selected rows to the exceptional bit. A false exception adds the clause excluding that exact star with that bit set, leaving all changed stars available. Each cut preserves every genuine family and removes the current erroneous assignment. The finite scheme would be exact if run to completion. A time limit interrupts this argument.

[SixEdges.v](proof/SixEdges.v) proves a further constraint for q = 6. In a regular six-edge completion graph any edge meets at most three edges, counting itself. It misses an intersecting family of size at most three. Both counts are therefore three. The missing three already exhaust the meeting neighbourhood of any one of them, so there are no edges across the two groups. Every used vertex has degree two. The incidence sum gives three vertices on one side. The two groups are triangles. [saturated.py](search/named/saturated.py) selects one three-vertex side only when q = 6, forbids r = 1 there, and requires both endpoints of every selected edge to have equal side bits. It also enforces the all-exceptional row budget. These two cuts are used in the additional residual runs.

### Saved threshold searches

One worker and seed 4269 were used throughout. The first six runs used 25 seconds each and the final two used 90 seconds each. Each produced one invalid assignment and then returned **UNKNOWN**. The scores below belong to the invalid assignments. No row is evidence of a feasible regular family or a solver exclusion. The CP status OPTIMAL on a feasibility iteration means that its current relaxation found a solution.

| Run | Proposed e | M | Sunflower triples | Final status |
|---|---:|---:|---:|---|
| [Four](results/named-four.json) | 4 | 3,137 | 2,856 | UNKNOWN |
| [Four, full row absent](results/named-absent.json) | 4 | 3,145 | 2,851 | UNKNOWN |
| [Four, full row present](results/named-present.json) | 4 | 3,139 | 2,890 | UNKNOWN |
| [Five](results/named-five.json) | 5 | 3,137 | 2,856 | UNKNOWN |
| [Six](results/named-six.json) | 6 | 3,137 | 2,856 | UNKNOWN |
| [Variable count](results/named-free.json) | 0 | 3,137 | 2,856 | UNKNOWN |
| [Six, extra constraints](results/saturated-six.json) | 6 | 3,153 | 2,873 | UNKNOWN |
| [Variable, extra constraints](results/saturated-free.json) | 14 | 3,153 | 2,854 | UNKNOWN |

All eight assignments actually have 18 exceptional stars under direct classification. The JSON files store the masks and labels, model hashes, solver versions, wall limits, actual times, process peak memory, iteration counts, conflicts and cuts. The Python model reconstructs every returned assignment and checks all selector values. [audit.py](search/named/audit.py) independently uses literal sets, all row triples, ordered meeting pairs, stars, equality of intersecting neighbourhoods, every graph edge and each named incidence identity. It has no solver or generator imports.

## Counterexamples to weaker tests

[Records.v](proof/Records.v) encodes the row fields and counts of [the historical assembly](search/overlap/mock-assembly.json). It computes both numerical meeting expressions and the exceptional contact counts from those fields. It does not turn either list of slots into actual rows.

* At 2,899 the anonymous split slots balance. There are six exceptional pair hits of multiplicity five and ten of multiplicity six. Neither class is divisible by its multiplicity. `Records.first_mock` computes the latter class and contradicts [pair integrality](proof/PairMultiplicity.v).
* The unique divisible adjustment with the remaining slots fixed gives ten hits of multiplicity five and six of multiplicity six. Its score is 2,903. The directed six-hit count is twelve, so the number of directed six-neighbours is two. `Records.directed_identity` sums an arbitrary function of the incident codegrees on the actual family. `Records.second_mock` assumes regularity, four exceptional points all of degree 16 and agreement with these row contact counts for every weight function. The indicator outside {5,6} forces all positive incident codegrees into {5,6}. At each point 5a + 6b = 48 then requires b ≥ 3. The indicator at six contradicts the resulting [minimum of twelve directed six-neighbours](proof/NeighbourControl.v).

The [baseline replay](results/exterior-baseline.log) independently reconstructs both scores, including the successes before the respective tests are imposed. The historical encoding represents the row demands, with the block-pair contribution to the scores evaluated arithmetically. Its Coq rejection needs neither a formal JSON parser nor hypotheses about the other block fields.

The [named controls](results/named-controls.log) check all 32,802 subfamilies on four through six labels. On six labels, [CP-SAT with symmetry disabled](results/named-solver.log) and brute force return the identical 5,789 valid families and identical meeting totals across every size from zero to fifteen. Two triples in a link on this domain necessarily meet. The only possible sunflower core has size three, so r ≤ 2 suffices for this small enumeration. The main verifier checks the four original positive examples, forty seeded permutations and relabelings, and twelve corruptions. These include same-size graph and replacement substitutions, a missing zero, swapped neighbour names preserving bin sizes, wrong classification, wrong diagonal, an off-by-one floor, duplicate rows and each of the four possible sunflower core sizes. W50 has M = 1,640 and an individual row meeting 44 members.

[The pair tests](results/saturated.log) compare the graph criterion with the sunflower definition over 5,005 + 54,264 + 376,740 = 436,009 labelled six-edge graphs on six, seven and eight vertices. There are 10, 70 and 280 valid graphs respectively. Fixing all rows above the same pair gives an additional control. A six-cycle and two disjoint triangles have identical degrees, q = 6 and all six incident r = 2. The base count relaxation accepts both. The side constraints retain the triangles and reject the cycle. [Seventeen compiler pairs](results/named-mutations.log) check successful originals and required failures of one-value mutations.

## Where the current argument loses information

The following is **a diagnostic for further work**. It plays no role in the formal exclusion. [barrier.py](search/named/barrier.py) checks a short linear combination of constraints in the current price template. Let s be the positive coefficient in the block target s(b − 7), P the flat debit at k ≥ 8, and L the uniform loss charged to an exceptional star. Number the 72 catalogue entries from zero. In block 71 mark five of its six vertices exceptional. Five triples have a split neighbour and ordinary price a. Five have only exceptional neighbours and admit the fresh price b. The block inequality implies 5a + 5b ≥ 3s.

The following two row patterns pass the coarse tests. The counts are ordered ab, ac, ad, bc, bd, cd. The split positions come first.

| Split count | Replacement word | Pair cells | Meeting sizes in the links | Necessary price test |
|---:|---|---|---|---|
| 2 | 1123 | 222223 | 10, 10, 11, 11 | 2a ≤ 2P |
| 1 | 1234 | 222222 | 10, 10, 10, 10 | b ≤ 3P |

With the current degree-16 estimate L ≥ 2s + 16P. Multiplying the four inequalities in order by 4, 10, 20 and 5 gives 5L ≥ 22s. Exclusion of e = 6 from the unmodified uniform estimate with A = 0 would require 6L < 24s. This obstruction is specific to the chosen template. The targets, base debit, row tests or degree estimates can all be refined.

**Test actual extensions.** Pick the first exceptional position as the centre. In its triple link normalize the other three positions to Y = {0,1,2}. With two split positions the three replacement vertices are (3,3,4) and the deleted centre's replacement is 5. With one split position these data are (3,4,5) and 6. At each split position the common exterior argument forces every triple in that singleton cell to include the centre's replacement. The exact singleton counts at Y are respectively (2,2,3) and (2,2,2).

[The direct set enumeration](results/named-barrier.log) found maximum sizes 14 and 12 under those respective local conditions. It records attained masks. Each initial system has Y, all three replacements and the prescribed singleton cells. Each further triple must miss Y. Testing three additional fresh names covers every possible trace of a *single* new triple. The checker stops if any such triple can use a new vertex. In these two runs none could, so all subsets of the remaining finite list were tested. The positive examples here are triple families only.

[extensions.py](search/named/extensions.py) widens the test on the 17 possible link labels. Keep the same replacement words and exterior requirements, but use singleton counts (2,u,v) with 0 ≤ u,v ≤ 3 and u + v ≥ 2. The lower limit is necessary for k ≥ 8 at degree 16 when the disjointness peak is at most eight. There is no restriction on the order of u and v. Used names above the prescribed vertices can be made consecutive by a permutation fixing all prescribed names. The enumeration retains all such placements and can count isomorphic starts more than once. For a given starting neighbourhood with k triples it seeks 16 − k more triples entirely outside Y. A recursive search tests every pair against the old triples and every new triple against the earlier additions. A second implementation uses literal sets and CP-SAT clauses for incompatible pairs and triples, with no time limit. They agree on all [129 retained starts](results/named-extensions.log), with zero extensions. Omitting the all-new sunflower checks yields 71 false positives. A control using catalogue block 71 with no forced exterior admits a size-16 extension. These local finite tests have no Coq coverage theorem yet. They do not exclude six exceptions globally.

## What remains

[Coverage JSON](results/named-coverage.json) lists every pair of degree histograms for the exceptional and split groups in increasing degree order. At fixed e each group has nonnegative entries summing to its size. Its deficit is three times the count at 13 plus twice the count at 14 plus the count at 15. The two deficits must sum to twelve. These conditions enumerate 4,529 histogram pairs. The new theorem excludes the 960 with e ≤ 5. The other 3,569 are an outer list, without any assertion of realizability.

| e | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Histograms | 19 | 61 | 122 | 191 | 257 | 310 | 349 | 373 | 387 | 391 |

| e | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Histograms | 387 | 373 | 349 | 310 | 257 | 191 | 122 | 61 | 19 |

The field `max_full_rows_by_Six` is the raw bound 7e − 36. A negative number expresses exclusion. For large e the trivial row count may be stronger. Other repository inequalities can further restrict this outer list.

The exact remaining band question is whether there exists a regular family of length 69 on 18 points, degrees 13 through 16, 6 ≤ e ≤ 18, A ≤ 7e − 36 and M ≥ 2,899. The other necessary conditions already proved in this repository still apply. In particular, with D the exceptional degree sum and H the number of rows meeting at least two exceptional points, 5,760 + 108H ≤ 414D − 3,360e.

For the unrestricted question `Six.six_reduction` proves `mean42_at69 <-> forall F, ~six_frontier F`. See the exact definitions in [Bounds.v](proof/Bounds.v), [Final.v](proof/Final.v) and [Six.v](proof/Six.v). The predicate retains the numerical violation, the prior global bounds and, in the band, the lower bound on e, peak bound and overlap inequality. It need not explicitly repeat every consequence such as the full-row budget. The [support and degree ranges outside the band](README.md) remain in the reduction. `Six.conditional_six68` still requires both exclusion of this frontier **and** `IotaAtMost 4 27` for `GAtMost 4 68`.

**Next mathematical step.** Prove a relabeling and coverage theorem for the 17-label extension test, then certify its negative cases by reflection. Use those local restrictions conditionally at the actual degree-16 endpoints in a new price optimization. The tests above show why keeping only pair counts or only pairwise compatibility of extension triples loses the relevant obstruction. More inequalities may be needed after that step.

## Reproduction

Use Coq 8.18.0, OCaml 4.14.1, Bash, GNU Make and Python 3.12.14. The clean audit used the Ubuntu noble Coq packages at version `8.18.0+dfsg-1build2`. From `research/mean42` in a clean checkout run

```sh
sha256sum -c --quiet SHA256SUMS
bash check.sh
python3 search/named/assumptions.py
python3 search/named/barrier.py
python3 search/named/extensions.py
```

The main replay builds upstream dependencies, compiles all 88 local proof modules, runs recursive `coqchk -bytecode-compiler yes`, checks coverage of each local module by name and executes the main Python and Coq controls. Use Python with assertions enabled. The independent integer price checker and saved original six model assignments need no third-party packages. [rates.json](search/named/rates.json) contains the ordinary and fresh tables of 566 integers in sorted key order, four fixed debits and one unused zero. [rates.py](search/named/rates.py) expands this to [ExteriorRates.v](proof/ExteriorRates.v). The checker compares the expansion byte for byte.

For optional optimization, graph controls and the CP-SAT extension comparison, install the tested versions in a Python virtual environment and run

```sh
python3 -m pip install numpy==2.3.5 scipy==1.17.0 ortools==9.15.6755
python3 search/named/solver_controls.py
python3 search/named/saturated.py
python3 search/named/extensions.py --compare
python3 search/named/fit.py
```

[fit.py](search/named/fit.py) performs an integer search over the two price tables, with fixed debits, bounds and scaling, minimizing the sum of ordinary minus fresh prices. It compresses duplicate tests and skips unsupported split signatures in generation. The final check includes them. The stored [fit log](results/named-fit.log) reports reproduction of the same integer vector. Alternative optimum vectors are possible. The integer checks and the kernel are authoritative.

To repeat the timed searches, use a disposable checkout. These commands replace the corresponding JSON logs. Wall-clock limits can change the iterations reached. To replay the archived candidates, use the earlier commands without regenerating them.

```sh
python3 search/named/model.py
python3 search/named/saturated.py --search
```

### Audit artifacts

The clean [build transcript](results/named-build.log) uses the final proof tree at [5e726bec](https://github.com/thomas-falk-research/sunflower-formal/commit/5e726becfcb451cd52abb0848833e02926410b2f). The [recursive kernel transcript](results/named-kernel.log.gz) records 337 distinct libraries and every one of the 88 local modules. The [named assumption reports](results/named-assumptions.log) give the types and closed-context results for 37 statements. [Additional clean replay](results/named-extra.log) at [6a3f838f](https://github.com/thomas-falk-research/sunflower-formal/commit/6a3f838f3f88ac5dc13acf199c8b5380c3f7ef6b) checked the added experiments against their frozen logs and confirmed the proof and build sources had not changed. [Intermediate clean runs](results/named-checkpoints.log) record three earlier proof checkpoints.

The [baseline](results/exterior-baseline.log), [integer certificate checks](results/named-certificate.log), [solver controls](results/named-solver.log), [compiler countertests](results/named-mutations.log) and [graph checks](results/saturated.log) record separate stages. No claim of external peer review is made.
