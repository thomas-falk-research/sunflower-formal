# Seven exceptional links are necessary in the 18-point band

**Theorem.** Let F be a sunflower-free family of 69 distinct four-sets on exactly 18 support points. If every point has degree 13 through 16, **at least seven points have exceptional links**. This holds for every meeting count. The proof starts from the original family definitions. See [Seven.at_least_seven](proof/Seven.v).

The [incoming branch tip](https://github.com/thomas-falk-research/sunflower-formal/commit/929d633f6a38355751238bdf774f47eb51b15558) already excluded four and five. [Named.md](Named.md) describes that argument, the original integer model and the historical failures. The new exclusion of six has three parts. A shared pair cut bounds the exceptional degree deficit by two. Three sets of integer prices force all six exceptional degrees to be 16. Finally, the four links at each row must agree on which replacement points are exceptional. That agreement gives a contradiction with a margin of 96.

## Scope and notation

A sunflower here is a triple of distinct rows with equal pairwise intersections, including the empty core. Write n for the size of the union, d(x) for the point degree and M for the number of ordered meeting pairs including the diagonal. The link at x consists of the triples remaining after deleting x from its rows. It is exceptional if two disjoint triples both meet a third triple there. Equivalently `splitb F x = false` by [SplitLinks.obstruction](proof/SplitLinks.v). All other support points are called split.

| Symbol | Meaning |
|---|---|
| e, D | number of exceptional points and sum of their degrees |
| h, δ | number of exceptional points of degree 13 and total exceptional deficit 16e − D |
| A | number of rows all four of whose points are exceptional |
| saturated | every exceptional point has degree 16 |

The general bounds below require `Regular 4 F` and `in_band F`. The last one also requires saturation. They do not require a fixed support size or row count.

* [FaceBound.face_bound](proof/FaceBound.v) gives **240 |F| − 840 n + 36 A ≤ 69 D − 840 e + 25 h**.
* [PeakBound.peak_bound](proof/PeakBound.v) gives **600 (4 |F| − 14 n) + 304 A ≤ Σ exceptional loss(d)** for each of the three price lists below.
* [Seven.saturated_bound](proof/Seven.v) gives **1000 (4 |F| − 14 n) + 496 A ≤ 3984 e** when saturated.

At length 69 the following are consequences of [Seven.v](proof/Seven.v). No separately assumed enumerations of exceptional links enter these statements.

```coq
at_least_seven F : Regular 4 F -> length F = 69%nat -> in_band F ->
  mass (points F) = 18 -> 7 <= mass (exceptions F).

mean_with_six F : Regular 4 F -> length F = 69%nat -> in_band F ->
  mass (exceptions F) <= 6 -> total_meetings F <= 42 * mass F.

seven_reduction : mean42_at69 <-> forall F, ~ seven_frontier F.

conditional_seven68 : IotaAtMost 4 27 ->
  (forall F, ~ seven_frontier F) -> GAtMost 4 68.
```

The mean corollary has **no support-size premise**. [Band.band_obstruction](proof/Band.v) would force a violation to have support 18. The unrestricted mean theorem and `IotaAtMost 4 27` are both open here. No unconditional upper bound of 68 follows.

## From named rows to a common pair cut

Fix R = {a,b,c,d}. Let p(i,j) count rows meeting R in exactly {i,j}. Each p is between 0 and 3 by [Frame.pair_cap](proof/Frame.v). Let z(i) be the unique outside replacement for i keeping the other three points, or absent if there is none. Nonzero codes in the row test record equality of present replacements. A fresh z(i) is present and unequal to all the other labels. The code 0 denotes absence, independently of the natural numbers used as actual point names.

Write k(i) for the size of the meeting neighbourhood of R without i in the i-link, including the triple itself. Write s(i) for the number of disjoint triples. Then

```text
k(i) = 1 + Σ_{j≠i} p(i,j) + #{j≠i with z(j) present}
s(i) = d(i) − k(i).
```

For a split y and a replacement z(d) = q, every row in the {y,d} cell contains q. In the y-link the replacement and that row both meet the image of R, so must meet one another. The shared point can only be q. If two split positions have distinct present replacements their common cell has size at most one, since both outside points would be forced.

Now suppose a,b,c are split and q exists. In **all three cells together**, delete d and q. Every remaining edge crosses the cut between R and its complement. They form a sunflower-free graph because they are a pair link of a subfamily. Such a bipartite graph has at most four edges. Indeed each vertex has degree at most two. The edges missing any one edge are intersecting, and an intersecting bipartite subgraph has at most two edges. At most three edges touch the chosen edge. Five edges would force every used vertex to have degree two, impossible since degrees on either side sum to five. Thus

```text
p(a,d) + p(b,d) + p(c,d) ≤ 4.
```

[CrossBudget.bipartite_four](proof/CrossBudget.v) and [SharedCut.shared_cut](proof/SharedCut.v) prove both steps, including disjointness of the three cells. The test uses the identity of the replacement across links. The [graph controls](results/cut-controls.txt) compare graph traversal with direct enumeration of bipartitions on all 121,884 labelled five-edge graphs on 5 through 8 vertices. The four-cycle passes. A triangle plus a two-edge path passes, while a five-edge path fails despite the same q = 5 and the same six named endpoint multiplicities (2,2,2,2,1,1). The cut alone accepts some other invalid graphs, so sunflower separation is retained.

## The degree restrictions at six exceptions

The common accounting method sums one signed price per incidence, first by point, then by row. A split link separates into two intersecting blocks with disjoint supports. The [72-entry catalogue](proof/TripleCensus.v) is used **only for intersecting subfamilies**. A split incidence price reads its three counts, flags of the other row points and equality pattern of the visible replacements. The fresh option can lower a block price only if all relevant singleton cells at split neighbours admit a common exterior point avoiding the visible replacements. See [ExteriorPay.shared_exterior](proof/ExteriorPay.v) and [the original construction](Named.md). A row test instead knows the true freshness of the fourth label.

### Bound the total deficit

[FacePrice](proof/FacePrice.v) and [FaceRows](proof/FaceRows.v) give a lower bound 240(b − 7) on a split block of b triples, and an upper bound zero on each row. Each exceptional incidence pays −36 except for an additional −20 at k = 5. A full row therefore costs at most −144. An exceptional point has s ≤ 8, so k = 5 requires d = 13 and s = 8. Every other such triple must meet this one. Indeed a disjoint triple can miss at most the five triples outside the intersecting eight. This bounds the additional debits at that point by 5 · 20.

[FaceDebit.exclusive_charges](proof/FaceDebit.v) proves the cap and rules out the earlier tetrahedral surcharge at such a point. Two related results are [FacePacking.four_bounded_faces](proof/FacePacking.v), at most four distinct tetrahedron faces with all three vertex degrees at most five in a regular triple family of size at least nine, and [FacePeak.eight_no_tetra](proof/FacePeak.v), no tetrahedron if a regular triple family of size at least 13 has a triple with exactly eight misses. The latter uses a checked catalogue test that each triple of the eight misses shares two vertices with another. The narrow debit cap suffices for the numerical inequality.

Comparing the bounds on the same sum and dividing by four gives `face_bound`. At 69 rows and n = 18 this says

```text
1440 + 69 δ + 36 A ≤ 264 e + 25 h,     3 h ≤ δ.
```

For e = 6, [six_degrees](proof/FaceBound.v) concludes D ≥ 94, h = 0 and 2δ + A ≤ 4. The [independent tests](results/face-checks.txt) find 77 failed row inequalities without the shared cut and 322 without the k = 5 premium.

### Force saturation

If exceptional i and split j have different present replacements with p(i,j) > 1, then s(i) ≤ 7. Otherwise its meeting neighbourhood is intersecting by the eight-miss lemma `cross_inter`, forcing the same endpoint rule as at a split point. Set k′ = k − 1 if there is any such failure at i and k′ = k otherwise. We always have d − 8 ≤ k′. This is the argument of [PeakRows.local_consistent and peak_incidence](proof/PeakRows.v).

The block target becomes 600(b − 7) with a shift added for b ≤ 6 and subtracted for b ≥ 10. If either block needs the subtraction, the other has size at most six since d ≤ 16. Each price list uses a nonincreasing debit. The row test may use the smaller debit at k′, while the actual exceptional account pays the negative debit at d − 8. This gives the loss 600(d − 14) + d · debit(d − 8).

| List | Shift | Debit at 5, 6, 7, ≥8 | Loss at degrees 13, 14, 15, 16 |
|---|---:|---|---|
| Low | 240 | 360, 150, 150, 78 | 4080, 2100, 2850, 2448 |
| Middle | 240 | 600, 300, 96, 78 | 7200, 4200, 2040, 2448 |
| Top | 294 | 600, 360, 300, 76 | 7200, 5040, 5100, 2416 |

The left side of `peak_bound` is 14,400 + 304 A. One degree 14 gives 14,340 on the right using Low. One or two degrees 15 give 14,280 or 13,872 using Middle. Six degrees 16 give 14,496 using Top, so A = 0. These are all possibilities by the deficit cap. [PeakBound.six_rigid](proof/PeakBound.v) proves the pointwise saturation and the empty list of full rows. See [integer replay and ablations](results/peak-checks.txt).

## The last 96 units

Mark each replacement z(i) if present and itself an exceptional point. In the i-link, the visible flag is the OR of the marks at the **other three positions**. [SignalBook.warned_tr](proof/SignalBook.v) transports the flags through catalogue relabeling, including the exterior points. Only five of the 566 positional keys need a nonzero change Δ when the flag is true. The same change applies to both freshness choices.

Across a row, no marks activate no changes, a single mark activates all except its own, and two or more activate all. Use Δ = 0 at exceptional positions. The largest possible extra cost, even allowing arbitrary marks, is

```text
max(0, Σ Δ + max(0, −Δa, −Δb, −Δc, −Δd)).
```

[SignalRows.worst_ok](proof/SignalRows.v) proves this upper bound. For example, take three split positions first, z = (0,1,2,0) and p = (2,2,2,0,2,2) in order ab, ac, ad, bc, bd, cd. The changes are (24,−24,−24,0). The common flags cost at most zero. Choosing the four flags independently would allow 24.

[SignalCheck](proof/SignalCheck.v) checks the integer [tables](proof/SignalRates.v) on painted blocks and normalized row data. Each block costs at least 1000(b − 7) with shift 520 as above. A saturated exception pays −124 per incidence. Every row costs at most zero, and a full row costs −496. [SignalRows.signal_row](proof/SignalRows.v) proves the row bound for actual families, where k′ ≥ 8 and the shared cut holds. The 12,000 allowances for a failed guard in the finite test vanish there. Unlisted split signatures default to −12,000. Transfer to a real split block uses the catalogue proof.

Comparing the star and row sums yields `saturated_bound`, since each saturated exception loses 2 · 1000 + 16 · 124 = 3984. At six exceptions it would imply **24,000 + 496 A ≤ 23,904**. This contradicts A ≥ 0. At seven saturated exceptions the same inequality leaves A ≤ 7.

The [literal replay](search/seven/replay.py) tests 5,785 painted blocks and 707,648 row profiles passing the initial guards, including all five split counts. It uses all 52 normalized replacement words and 4,096 count tuples, and enumerates all 16 flag assignments with caching. [Ablations](results/seven-checks.txt) give 15 failed row tests with independent signals, 120 without the shared cut and 232 without the failed-edge adjustment. Removing the correction breaks 13 block tests. Allowing the fresh price everywhere breaks 1,914. A one-unit alteration to a tight block is detected. These are failures of inequalities on local inputs.

## Labelled integer searches and falsification

The search tests feasibility at **M ≥ 2,899**. The 69 diagonal pairs and symmetry off the diagonal make M odd. The [model](search/named/model.py) indexes all 3,060 four-subsets on 18 labels. Each genuine family gives an assignment by choosing any bijection from its support to these labels, selecting its rows and setting each link flag to the actual obstruction predicate. All named exceptional subsets are allowed. No canonical labeling or ordering of exceptional degrees is imposed. A degree is the sum of incident row bits. The same construction defines each of the 153 pair counts q and 816 triple counts r. This includes every zero. A pair completion {u,v} at x,y is precisely the bit of {x,y,u,v}, whichever link is used to read it.

In the sums below, pairs and triples are unordered. The implementation uses one-hot selectors for squares and every neighbour multiplicity 0 through 6. [Identities.v](proof/Identities.v) proves the shared completions, named counts, budgets, caps q ≤ 6 and r ≤ 2, and both expansions. Coq clears the denominators of the ordered lifts in the meeting identity.

```text
Σ_{y≠x} q(x,y) = 3d(x)                 Σ_{z outside x,y} r(x,y,z) = 2q(x,y)
M = Σ d² − Σ q² + Σ r² − |F|
k(a) = q(a,b) + q(a,c) + q(a,d) − r(a,b,c) − r(a,b,d) − r(a,c,d) + 1
```

The meeting expression counts each ordered pair by inclusion–exclusion on its common points. Only diagonal pairs contribute the rank-four subtraction. The last identity applies inclusion–exclusion to the other three points of a selected row, whose joint occurrence in that link is unique.

The solver separates all detected sunflowers including empty cores. An observed obstruction forces the link flag if its three rows stay selected. An incorrectly claimed exception excludes exactly that star assignment with that flag. [SixEdges](proof/SixEdges.v) supplies the two-triangle test at q = 6. [The strengthened model](search/faces/model_cut.py) also separates pair cuts with five crossing edges and adds the proven degree inequalities. [The residual model](search/seven/solve.py) imposes e ≥ 7, applies the last inequality conditionally on saturation, and adds a cut for each selected incidence violating k ≥ d − 8 at a proposed exception. This cut is conditional on both that row and the named exception. All-exceptional rows remain available within the proved limits.

[The independent verifier](search/named/audit.py) rebuilds literal sets, links, neighbourhoods, completions, named multiplicities, replacement lists and M. It checks all 52,394 triples of original rows for each 69-row assignment. [Graph replay](search/faces/check_cuts.py) enumerates cuts directly. [Residual replay](search/seven/examine.py) counts link meetings directly and checks them against the expansion, including the number of missing peak constraints. The Python and CP-SAT implementations are experimental. The family theorems use neither solver completeness nor a formalization of the Python implementation.

| Batch | Settings | Time per trial | Assignments rejected |
|---|---|---:|---:|
| [Initial](results/face-runs.txt) | Four six-exception histograms at D = 94, 95, 96, then seven, eight and variable e | 80 s | 2 |
| [After rigidity](results/face-runs.txt) | Six and variable e | 180 s | 2 |
| [After exclusion](results/seven-runs.txt) | Seven with degree 16, seven allowing mixed degrees, eight allowing mixed degrees | 150 s | 1 |
| [After exclusion](results/seven-free.json) | Variable e and all degrees | 180 s | 2 |

All 13 searches ended `RELAXATION_UNKNOWN`. All seven intermediate assignments had actual exceptional count 18 and contained sunflowers. For instance the [proposed saturated seven](results/seven-all16.json) scored 3,151 but had 2,848 sunflowers, 13 pairs violating the cut and 52 proposed exceptional incidences below the peak floor. The free run found an assignment with proposed e = 7, D = 108 and M = 3,117. It contained 2,859 sunflowers. No family survived. No infeasibility conclusion is drawn from any search status. The JSON files save the initial model hash, solver version, seeds, workers, time limits, elapsed time, peak process memory, per-round statistics and all returned row masks. The threshold is a feasibility floor. A round marked OPTIMAL can still be a relaxed assignment.

### Earlier controls and mutations

The [baseline replay](results/seven-baseline.txt) reproduces both failures. At 2,899 the anonymous accounting balances, but the exceptional pair hit counts 6 and 10 fail divisibility by 5 and 6 respectively. At 2,903 the adjusted counts 10 and 6 pass that test but give two directed six-neighbours against at least twelve. [Records.first_mock and second_mock](proof/Records.v) give the corresponding Coq contradictions for the encoded demands. The [previous note](Named.md#counterexamples-to-weaker-tests) spells out the hypotheses.

The controls enumerate all 32,802 subfamilies on four through six labels. Brute force and the solver with symmetry disabled agree on all 5,789 valid six-label families. The examples f15, f16, crossed and W50 are checked under their actual hypotheses. W50 has M = 1,640 despite a row meeting 44 members. Other controls include 40 permutations and relabelings, twelve targeted corruptions, all 436,009 six-edge graphs on six through eight labels and the new five-edge tests. The [residual mutations](results/seven-runs.txt) additionally reject a dropped peak cut, a dropped graph cut, an altered link list, a wrong score and a missed empty-core sunflower.

## Exact remaining problem

[Seven.seven_frontier](proof/Seven.v) retains the actual violation, regularity, length and every bound of [Bounds.residual](proof/Bounds.v) and [Final.frontier69](proof/Final.v). It retains the conditional band restrictions of [Six](proof/Six.v), [FaceBound](proof/FaceBound.v) and [PeakBound](proof/PeakBound.v), adding e ≥ 7 and the saturated inequality in the band. All the price inequalities above can be applied as necessary tests, including those not written into the predicate. Outside the band the earlier restrictions remain. In particular, points below 13 and maximum degrees 17 through 20 have not been disposed of by this argument.

The [case ledger](results/seven-coverage.json) lists all pairs of exceptional and split degree histograms, each in order 13,14,15,16. Their total count is 18 and their total deficit from 16 is 12. Each entry is `[exceptional, split, cap]`, where cap is the minimum of the rounded upper bounds on A from the three general bounds, the earlier 36 + A ≤ 7e, and A ≤ 69. A negative cap excludes the profile. A nonnegative cap makes no assertion about realizability or even that all other necessary tests pass. The field `before` counts survivors of the immediately preceding stage.

| Exceptional count | Initial | After Six | After face bound | After peak bounds | After Seven |
|---|---:|---:|---:|---:|---:|
| 0–5 | 960 | 0 | 0 | 0 | 0 |
| 6 | 349 | 349 | 63 | 19 | 0 |
| 7 | 373 | 373 | 199 | 199 | 199 |
| 8 | 387 | 387 | 354 | 354 | 354 |
| 9–18 | 2,460 | 2,460 | 2,460 | 2,460 | 2,460 |
| **Total** | **4,529** | **3,569** | **3,076** | **3,032** | **3,013** |

The latest argument excludes 556 additional profiles, including all 349 with six exceptions. The independent [census](search/seven/census.py) enumerates sorted degree lists, decreases the trial value of A until every inequality holds, and verifies the profiles one by one. Weighting by multinomial counts gives [8,740,529,504,256 labelled assignments of degree and class, of which 7,437,407,537,952 remain](results/seven-labelled.json). Before exclusions, at fixed e, a separate dynamic program checks the coefficient of t^12 in (1+t+t²+t³)^18 times the binomial coefficient choosing the e labels. The counts concern assignments of degrees and classes only. [Mutations](results/seven-census.txt) detect a weaker cap, a duplicate entry, an omitted entry and a class swap.

## Why a lower uniform debit stalls at seven

Keep the same tests, a positive integer scale S for the block target S(b − 7) with no shift at b = 9, and a uniform exceptional debit p at saturation. [limit.py](search/seven/limit.py) reconstructs catalogue entry 70 (zero-based), marking points 2 through 6 in its one-based vertex notation. All nine visible signals are on. Choose the ordinary offer where required, the fresh offer where available. Since the block test takes minima, these chosen prices must sum to at least the target. Denote the four offers by U,V,W,X as in the [printed keys and row witnesses](results/seven-limit.txt). Four local row tests give

```text
2 S ≤ 4 U + 2 V + W + 2 X
2 U ≤ 2 p      U + W ≤ 2 p       V ≤ 3 p       X ≤ 3 p.
```

Use 3 U ≤ 3 p together with the last three tests to get 2 S ≤ 17 p. With seven degree-16 exceptions the 11 split points have total degree 164. With no full rows the uniform comparison alone would need 10 S > 112 p to force a contradiction. Instead 10 S < 112 p. [PriceLimit.uniform_debit_limit](search/seven/PriceLimit.v) proves this arithmetic implication, checked separately by recursive coqchk and Print Assumptions. The input matching is an executable diagnostic. The argument concerns the specified five tests only and makes no assumption that they occur together in a real family.

### A proposed way past the obstruction

[stars.py](search/seven/stars.py) finds 123 normalized row profiles with the four indicated multisets of split offers and all their visible signals active. The initial guards are the split edge rule, k′ ≥ 8 at exceptional positions and the prescribed offers. There are 8 UU, 4 UW, 69 V and 42 X. For each profile it picks one exceptional centre with a present replacement and a split neighbour whose singleton cell has size two. Permuting within the two classes and renaming present labels gives 17 distinct local tests.

In that centre's triple link, call the root Y = {0,1,2}. Include the exact replacements in Y and enumerate the three singleton cells. In each cell belonging to a split point, force every triple to contain the replacement of the deleted centre. Test every possible completion to degree 16 by triples on the other 14 vertices of this 17-label link. No other characteristics of the remaining links are required. The enumeration renames newly used exterior labels consecutively at their first cell, fixing the prescribed labels. Reversing the cell order gives the same canonical starts up to all permutations of the free labels.

The [diagnostic run](results/seven-stars.txt) has 485 starts, or 388 classes under those free-label permutations within each test. The recursive bitset search finds no extension. An independent literal-set CP-SAT check on every retained start agrees, with no cutoff. It uses pair and triple incompatibilities among all potential additions. Dropping tests of sunflowers entirely among the additions produces 118 false positives. An unrestricted exterior control has an explicit size-16 extension.

**Next step.** Prove a sound checker for these exceptional-centre extensions, including the projection from a real row, coverage under renaming, and the test on triples entirely among new additions. Then re-optimize the saturated price inequalities using only certified impossible rows, and branch on named exceptional degrees in the 199 remaining seven-exception profiles. Keep the same outside point across all its affected links. The current extension computations are local experimental evidence. Neither their coverage nor their nonextension result is used for a Coq family exclusion, and removal of this one pricing obstruction need not suffice.

## Reproduction and audit

Start from a clean copy of the active branch. The tested environment used Ubuntu noble Coq packages `8.18.0+dfsg-1build2`, OCaml 4.14.1, Python 3.12.14, Bash and GNU Make. The main replay requires only the Python standard library with assertions enabled. Allow tens of minutes for compilation and recursive kernel checking.

```sh
git clone --single-branch --branch research/mean42-global https://github.com/thomas-falk-research/sunflower-formal.git
cd sunflower-formal/research/mean42
sha256sum -c --quiet SHA256SUMS
bash check.sh
```

The [baseline results](results/seven-baseline.txt) cover the incoming 88 local modules, 337 libraries and 37 named assumption checks. The [clean build transcript](results/seven-build.txt) for the seven-link result records a staged run of the checks. A clean build of the unchanged prefix continued through the new proof sources as they were completed. The six final modules were compiled on an additional load path. Their dependencies and all 109 local modules were checked in a single recursive run. All source and compiled object bytes used for replay were compared with those builds, including upstream sources and objects. The checkout used for the model and local diagnostics was [945ba117](https://github.com/thomas-falk-research/sunflower-formal/commit/945ba1175b764b5355a7672622b0f2de438fd42f), which corrected a manifest mismatch for README.md and Named.md at a5e077e4. Use 945ba117 or a later revision for a complete replay. The single checkout command above uses one ordinary proof directory.

* [Recursive transcript](results/seven-kernel.log.gz) covers 109 local modules, 34 upstream modules and 215 Coq libraries, 358 distinct libraries in all. Only load paths were normalized for storage. The final message is `Modules were successfully checked`.
* [Named audit](results/seven-assumptions.txt) records the full statements of 84 results and their `Print Assumptions` reports. The separate [arithmetic diagnostic](results/seven-limit.txt) has its own closure check and recursive run. Its library count overlaps the main run.
* [Compiler mutations](search/mutations.py) accept the originals and reject 29 single-value changes. The new cases include the twin test, both sides of the shared cut boundary, the narrow debit, failed edges, all three price lists, the common maximum, replacement visibility and a linked row bill. The [build log](results/seven-build.txt) includes every outcome.
* Integer certificates are [face prices](search/faces/prices.json), [peak prices](search/faces/peak.jsonl) and [replacement prices](search/seven/rates.json). Replays check generated Coq sources and exact inequalities. The [face](results/face-fit.txt), [peak](results/peak-fit.txt) and [replacement](results/seven-fit.txt) optimization logs describe discovery. No optimality of a floating point solution is required for the proof.

Optional solver-backed replays and new price searches use the following packages. The solver commands below verify the stored hashes and assignments without rerunning timed searches.

```sh
python3 -m pip install numpy==2.3.5 scipy==1.17.0 ortools==9.15.6755
python3 search/named/solver_controls.py
python3 search/named/saturated.py
python3 search/named/extensions.py --compare
python3 search/faces/cut_controls.py
python3 search/faces/model_cut.py
python3 search/seven/solve.py
python3 search/seven/stars.py --compare
```

For fresh optimization runs use a disposable copy. The first command below replaces the nine face trial files. The second writes separate rerun files. Timed trials may end at different rounds on different machines. The last three commands run the numerical price discovery programs. Use `bash check.sh` on the original committed certificates to reproduce the proof independently of these searches.

```sh
python3 search/faces/model_cut.py --search
python3 search/seven/solve.py --search
python3 search/faces/fit_faces.py 4
python3 search/faces/fit_peak.py
python3 search/seven/discover.py
```

### Checkpoints

[Face packing and eight misses](https://github.com/thomas-falk-research/sunflower-formal/commit/0847eb681dbe72916f8db67bb5a0daf116284774) · [Shared cut and degree bound](https://github.com/thomas-falk-research/sunflower-formal/commit/f6c2b91f3e45eb9f7d3a48eb1854a4d4e0c64352) · [Rigidity at six](https://github.com/thomas-falk-research/sunflower-formal/commit/c85d0273086330435dacf93f17191e7fcbb0e0cd) · [Nine labelled searches](https://github.com/thomas-falk-research/sunflower-formal/commit/26fa91c0c94ae95f666b1ae704448e8624852748) · [Seven-link theorem](https://github.com/thomas-falk-research/sunflower-formal/commit/e3a7806b5d4114e6e41f2960c357db8bf32f8ba9) · [Residual trials and diagnostics](https://github.com/thomas-falk-research/sunflower-formal/commit/a5e077e48e16001bb9b74720d68ee9025eaf894f)

The independent implementations are checks within this project. There has been no independent peer review.
