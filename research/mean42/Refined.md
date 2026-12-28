# Closing seven exceptions and cutting the next two cases

**Proved.** On exactly 18 points with all degrees between 13 and 16, a sunflower-free family of 69 distinct four-element sets must have at least eight exceptional links. This resolves [all 199 seven-exception profiles](results/eight-seven.csv), including 181 with a degree below 16 among the exceptional points. The [extension proof and first global bound](Eight.md) have no meeting-count hypothesis. Neither do the following refinements.

* Three more integer inequalities exclude [63 profiles at eight and one at nine](results/refined-excluded.csv). They also reduce the maximum number of rows entirely made of exceptions in 1,223 surviving profiles.
* [A separate theorem](search/eight/Cycle.v) rules out a five-cycle as a five-edge pair completion graph at a degree-16 exceptional point.

An exceptional point x has two disjoint triples in its link which both meet a third triple there. A profile records how many points of each degree are split and how many are exceptional. Actual occurrence of any surviving profile is unknown.

| Number of exceptions | After Seven | After Eight | After Refined |
|---|---:|---:|---:|
| 0 through 6 | 0 | 0 | 0 |
| 7 | 199 | 0 | 0 |
| 8 | 354 | 354 | 291 |
| 9 | 391 | 391 | 390 |
| 10 through 18 | 2,069 | 2,069 | 2,069 |
| Total | 3,013 | 2,814 | 2,750 |

[The full ledger](results/refined-coverage.json) retains every one of the 4,529 profile pairs, including earlier exclusions. [The counts](results/refined-counts.txt) distinguish histogram pairs from assignments to individual names. The additional 64 pairs represent 58,925,616,750 labelled degree and class assignments. The ordered meeting threshold is 2,899 for a violation. No violation has been established.

## Three independent degree bounds

Let n count the support, t = 4|F| − 14n, A count rows consisting entirely of exceptions, and h = (a,b,c,d) count the exceptional points of degrees (13,14,15,16) in that order. For **every** regular four-family in this band, each line gives

\[
 U t + V A \le L_{13} a + L_{14} b + L_{15} c + L_{16} d.
\]

| U | V | L₁₃ | L₁₄ | L₁₅ | L₁₆ | Block shift | Debits at degrees 13,14,15,16 |
|---:|---:|---:|---:|---:|---:|---:|---|
| [208](search/eight/refine-208.json) | 104 | 312 | 560 | 598 | 832 | 34 | 40, 40, 26, 26 |
| [358](search/eight/refine-358.json) | 136 | 526 | 952 | 1,378 | 1,260 | 54 | 68, 68, 68, 34 |
| [816](search/eight/refine-816.json) | 272 | 1,602 | 2,604 | 3,606 | 2,720 | 408 | 186, 186, 186, 68 |

The [original schedule](Eight.md) controlled the maximum loss of an individual point. Here the discovery LP varies the objective with the histogram. It weights the debit of degree i by i times the number of exceptional points of that degree. The actual certificate uses three fixed integer schedules with the same pair cells, marked split blocks, replacements, degree-16 obstruction, degree-15 obstruction and twin test. As before, the loss at degree i is U(i − 14) plus i times its debit. Every table is checked in Coq and independently by integer arithmetic. The proof of an inequality covers all eligible families, regardless of the histogram for which the weights were selected.

At the target t = 24. For example, take two degree-13 exceptions and six degree-16 exceptions. The last line requires 19,584 + 272A ≤ 19,524. The first two lines both allow A = 0. This one histogram accounts for seven different split histograms. At nine exceptions the new exclusion has h = (4,0,0,5). All nine split degrees must then be 16.

[Refined.v](search/eight/Refined.v) proves the following statements.

* **three_bounds** gives all three lines simultaneously from regularity and the degree band. The distribution lemma rewrites the sum over actual exceptions as a linear combination of four filter lengths.
* **no_listed** excludes the explicit list of 22 exceptional histograms when the family has length 69 and support 18. Coq checks that for each listed tuple at least one inequality fails even at A = 0. **mean_listed** gives the mean bound for those histograms without a support-size premise.
* **refined_reduction** gives `mean42_at69 <-> forall F, ~refined_frontier F`. The frontier retains the previous conditions and adds the three inequalities and list exclusion in the band. **conditional_refined68** requires both `IotaAtMost 4 27` and `forall F, ~refined_frontier F` for `GAtMost 4 68`. Both remain open here. The histogram table concerns only the 18-point degree band.

## Five-cycle obstruction

Fix x in a regular four-family, with exactly 16 rows through x. Suppose the pair x,a occurs in exactly five rows. If the other two points in these rows form a cycle on five distinct points, **x is split**. [Cycle.five_cycle](search/eight/Cycle.v) takes the cycle in order b,c,e,d,f,b. It does not assume a support bound or any other degree constraint.

In the x-link the five triples through a have masks 7,21,35,25,41 in the dictionary [a,b,c,d,e,f]. Use abc as the root. Among the other eleven triples let r,i,j count traces bc,b,c. Three small searches give r ≤ 1, i ≤ 3 and j ≤ 3. If x were exceptional, at most eight triples could miss abc, so r+i+j ≥ 3. [CycleTest](search/eight/CycleTest.v) checks 23 such cases with the proved rooted search.

At a completed branch the checker first requires 16 distinct masks. It then compares pairwise intersection with equality of the two bits indicating whether each mask meets abc. If these agree throughout, intersection is transitive and there can be no obstruction. The Coq transfer proves that the masks cover the original link before using this conclusion. The [independent search](results/eight-cycles.txt) reached 1,855 leaves in lexicographic order, all split. It also supplies actual exceptional stars if the degree is lowered to 15 or the five edges instead form a triangle and a two-edge path. The three compiler countertests change the pair-cell limit, duplicate a mask and substitute an exceptional star.

## Next step at eight exceptions

[Barrier.saturated_barrier](search/eight/Barrier.v) identifies a specific limitation of the uniform degree-16 charge. Let S be the coefficient of t and p the debit at degree 16. In catalogue block 68 mark neighbours 2 to 6 as degree-16 exceptions and leave neighbour 1 split. The sole neighbour of multiplicity five is 1, so the five-cycle restriction on exceptions leaves this block test intact. Use the ordinary prices A′, B′, C′, D′ named in the [test transcript](results/eight-barrier.txt). The block minimum is no larger than this choice. The block and four row tests therefore require

\[
 S\le 3A'+2B'+C'+2D',\quad 2A'\le 2p,\quad B'\le 3p,\quad C'\le 3p,\quad 2D'\le 2p.
\]

Thus S ≤ 14p. With eight degree-16 exceptions the other ten points have degree sum 148. At A = 0 this method alone would need 8S > 128p. The barrier concerns these tests. It says nothing about whether the tested rows can actually coexist. [Projection at each exceptional centre](search/eight/frontier.py) found a failed local extension in 106 of the 109 normalized rows giving the four price expressions. For the remaining three, a centre admitted only split completions.

**Exploratory results.** At degree 16, classify a rooted triple by the three replacement labels z and the three singleton counts p. Zero in z means absent. Nonzero labels record equality. The [Python search](search/eight/shapes16.py) and [C++ search](search/eight/check16.cpp) agree on all 110 normalized cases with k ≥ 8. Of these, 97 had no extension, eight had split extensions only, and five produced exceptional witnesses.

| z | p |
|---|---|
| (1,0,0) | (0,3,3) |
| (1,0,0) | (1,3,3) |
| (1,1,1) | (3,3,3) |
| (1,1,2) | (1,1,2) |
| (1,1,2) | (1,1,3) |

The two searches share the normalized input list. They use different orders within a cell and different terminal tests. [All 51 exceptional leaves in numeric order](results/eight-numeric16.txt) were checked as literal triple families and as four-uniform stars. Each root of each witness was tested against the five patterns. [The lexicographic log](results/eight-shapes.txt) includes a witness for each positive input. These are local patterns. They need not give five isomorphism classes of links.

The most direct next proof is that a triple in a degree-16 exceptional link cannot have exactly two replacements. Of the 40 relevant inputs, 37 had no completion. Three had only split completions, so rejecting every completion would be unsound. Use the terminal split test from Cycle for these three and prove coverage of replacement renaming and root permutations. Then transfer the resulting restriction through the row audit.

[Two trial schedules](results/eight-prospects.txt) give a measure of the potential improvement. The two-replacement rule would address 81 of the current 291 profiles, and the stronger five-pattern rule would address 174, including those 81. The respective counts against the previous set of 354 were 99 and 198. Removing the trial rules breaks 5,465 and 75,671 row tests respectively. **Neither trial is part of the certified exclusions.**

## Verification and reproduction

Use Coq 8.18.0 and Python 3.12.14. Run from `research/mean42/`. A full sequential replay can take about two hours depending on the machine. It uses the Python standard library and the repository's Coq build tools.

```sh
sha256sum -c --quiet SHA256SUMS
bash check.sh
```

For an independent numerical replay of the certified schedules and coverage without rebuilding Coq, run

```sh
python3 search/eight/roots.py
python3 search/eight/replay.py
python3 search/eight/coverage.py
python3 search/eight/refined_coverage.py --rates
python3 search/eight/refined_coverage.py
```

[refine.py](search/eight/refine.py) emits eight modules for each U. It renders the saved rates and specializes the existing Mix proofs by substituting the unit, shift and debits and giving each set of modules distinct names. The bound is the first part of [Eight.v](proof/Eight.v) through `mix_bound`. The 12,400 sentinel is unchanged. [check_refined.py](search/eight/check_refined.py) compiles these sources, then checks [Refined.v](search/eight/Refined.v) against the resulting objects. This last file fixes the three claimed inequalities and the explicit list of 22 histograms independently of the generator. To inspect the generated proofs, run `python3 search/eight/refine.py --emit /tmp/refined-sources`.

* The [first build](results/eight-build.txt) and [original recursive transcript](results/eight-kernel.log.gz) cover the seven-exception exclusion. [The original 122 audits](results/eight-assumptions.txt) and [16 additional audits](results/refined-assumptions.txt) all closed. The compiler accepted the listed histogram (2,0,0,6) in the shortfall test and rejected the substitution (0,0,0,8).
* The [combined build](results/refined-build.txt) and [recursive transcript](results/refined-kernel.log.gz) cover all 401 libraries in the dependency closure of the original roots and Refined. The fresh checkout advanced in stages. All 152 local sources and compiled objects matched the second build byte for byte. The [objective scan](results/refined-scan.txt) identified 21 exceptional histograms at eight, giving 63 profiles. The inequalities also excluded one profile at nine when tested on the entire ledger.
* [Independent integer replay](results/refined-replay.txt) checks 95,770 block markings and all positional low-degree subsets for each schedule. Each book fails on decrementing a price by one at a tight block. Removing the degree-16 rule, for instance, creates a positive row excess in all three books.
* The five-cycle proof has a separate [build, audit and mutation record](results/eight-cycle-build.txt) and [recursive transcript](results/eight-cycle-kernel.log.gz). Its two compiled modules matched a second build, and all five additional audits closed. The separate [barrier check](results/eight-barrier.txt) checks its arithmetic implication by recursive kernel replay as well.

The extra exploration can be reproduced separately. The Python census rechecks the archived numeric-order transcript. Supply `--cpp` to regenerate and compare that transcript with a C++17 compiler (tested with g++ 14.2.0). The discovery programs use NumPy 2.3.5 and SciPy 1.17.0. They compare the reconstructed vectors with their files. All final bounds depend on exact checks of stored integers.

```sh
python3 search/eight/cycles.py
python3 search/eight/frontier.py
python3 search/eight/shapes16.py --cpp
python3 search/eight/prospects.py
OPENBLAS_NUM_THREADS=1 python3 search/eight/discover.py --scan-eight
OPENBLAS_NUM_THREADS=1 python3 search/eight/fit_refinements.py
OPENBLAS_NUM_THREADS=1 python3 search/eight/try_shapes.py
```

[Integer search results](results/refined-discovery.txt) and [the two trial books](results/eight-trials.txt) record the separate runs. The [labelled model, limits and rejected assignments](Eight.md#labelled-experiments) are preserved with the original bound. The refinements use no conclusion from a timeout.
