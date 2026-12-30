# What the searches cover

Everything here is under research/mean42. Coq statements and all their premises are recorded in [the assumptions log](../../results/disjoint-assumptions.txt). The [case table](../../results/disjoint-audit.txt) gives one line per cycle shape. Rows and point sets in the JSON files are bit masks with point zero in the low bit. Repeated projected rows retain their multiplicities. Keep Python assertions enabled.

## Twelve shapes

* For each canonical seed take every two-, three- or four-point trace that passes the test against every pair of planted rows. The independent controls also check the zero- and one-point cases. The projection model uses capacities 6, 2, 1 on traces of the three sizes. It bounds incidences of each point, pair and triple by 20, 6, 2. It separately bounds exact intersections of sizes one, two and three with each planted row by 10, 3, 1. Subtract already used capacity. These are necessary constraints only.
* The prices file contains a primal multiset and a nonnegative dual vector in units of 10⁻⁷ for each model. HiGHS suggests prices. Integer arithmetic repairs every shortfall on the corresponding single-variable inequality. The independent replay reconstructs the matrix from sets and checks primal feasibility, dual coverage and the rounded-down objective. The resulting lower and upper bounds on **additional projected rows** agree for nine shapes and differ by one for 11213, 11313 and 22222. Even the smallest primal has 84 additions. These constraints alone cannot rule out 64 additions for any shape.
* For the first 64 additions in each case, `columns.py` represents a fresh point by the rows carrying the same exterior slot label. There are at most as many labels as empty slots. Each row has sorted distinct labels, and rows with identical traces must differ somewhere. For each triple without an internal point occurring exactly twice, require an exterior label on exactly two of its rows. This is equivalent to forbidding the three equal intersections. First appearances can be numbered in row order with old labels before new ones. Different points with identical column supports are permitted. The output support is unrestricted for fixed traces.
* Of 180 tests, all 12 seeds and 12 independently grown families lifted. For the 12 size-69 inputs the solver reported 10 infeasible and two unknown. The separate Coq obstruction covers all 12. For 12 one-trace extensions of each best seeded walk, 124 had an explicit impossible triple, 16 returned infeasible and four were unknown. These are individual extensions.
* `retry.py` tries up to eight new fits per seed. It rejects partial pair completions outside the projected signatures of the 25 ordered-edge types, adds conditional exterior load bounds and forbids triples that cannot gain an exterior witness. Actual failures can overlap. Of 88 calls, 79 produced a multiset, nine were unknown. Every one of the 79 failed each of the three checks. The first 12 plus these 79 generate `Trials.v`. Only the load rule is needed in the Coq proof. All 12 shapes and all 1,129 previously outstanding profiles remain open at the level of whole cases.

## Intersecting families

The 2,609 ordered split pairs are covered by the formal price proof. For a remaining point x let d be its degree, G its link of triples, n the size of the link support and M the largest point degree **in G**. The peak in the proof is the largest number of disjoint triples seen by a triple in G. It is distinct from M.

The low-peak experiments take d = 16, 17, 18 and peak at most six. In G each point has degree q between d − 13 and M ≤ 6. For a triple, let k count its meetings including itself and h count other triples meeting it in two points. There are at most three singleton meetings at each of the three points, so k ≤ 10 + h. The sum of the three degrees is k + 2 + h ≥ 2d − 20. Summation and (M − q)(q − d + 13) ≥ 0 give

    d(2d − 20) ≤ Σ q² ≤ (M + d − 13)3d − M(d − 13)n.

The initial probes stopped at n = 13 and fixed the two triangles only for M = 6. Eight calls returned unknown. The second run takes the full elementary support range and the displayed moment test. For M = 4, 5, 6, point at one maximum and fix one of 4, 2, 1 possible unrooted completion graphs respectively. Only interchangeable vertices are sorted. M = 3 at d = n = 16 fails the moment test. A point with q triples has at least 2q − 6 repeated neighbours because its graph has at most six nonisolated vertices. The model also counts meetings by the sum of degrees less the sum of pair degrees plus one. Out of 54 entries 31 failed the moment test and 23 returned infeasible. Solver statuses are discovery evidence. They do not exclude the remaining exceptional links in Coq. Degrees 11–15 and peak 7–8 at degree 16 are outside these probes.

## Local stability and constructions

The 36 deterministic walks make 168,000 exchange iterations in total, using two or four exterior points for each cycle type and freezing the seed. Their best sizes by type range from 36 to 41. Four intersecting four-set walks on 9–12 points retained 27. Eight intersecting five-set walks on 14–17 points reached at most 78, including seeded restarts. The shorthand K30 and K101 denotes the targets. Every returned family passes direct triple checks and an independent transpose to columns. None reaches 55 in the seeded cycles, 30 in the intersecting four-sets or 101 in the five-sets.

`stability.py` fixes the 27-row example from coq/Product.v, its 54-row double on disjoint supports, and the 78-row example in rust/tests/iota_five.rs. For each possible new trace on the old support, first delete old rows it misses if intersection is required. Every remaining pair forming a sunflower with the trace must lose at least one endpoint. This depends only on the trace even if arbitrary new labels are allowed. Branching on either endpoint gives the minimum deletion cost capped at six. A greedy packing of disjoint pairs gives an independent lower bound.

For 27 intersecting or 54 unrestricted, every genuinely new row needs at least five deletions. For 78 intersecting, exactly 24 traces remain possible against old pairs after at most four deletions. Each contains one of nine four-point cores. Exactly 18 old rows hit these cores. Each core allows at most two distinct five-sets, so even using all nine allows at most 60 + 18 rows. This is a local computational obstruction. It gives no general bipartiteness statement above 54 and no universal upper bound for the intersecting problem.

## Reproduction

In a clean checkout with Coq 8.18.0, run `bash search/disjoint/fresh.sh` from research/mean42. For already compiled prerequisites use `bash search/disjoint/check.sh`. Neither requires an optimizer. The nine-root replay used a clean local clone, built the prerequisites in stages and copied in the new sources for the last stage. All 87 base objects agree with graph-objects.csv and the nine new objects agree with the working build. The 311-library recursive check, 40 assumption reports and three kernel mutation tests are in results/disjoint-{kernel,build}.log.gz. The final nine-root stage took 310 seconds. An earlier 12-input replay was invalidated when its running shell script changed and was superseded by the complete 91-input replay. This audit is scoped to the new dependency closure.

Discovery used Python 3.12.14, SciPy 1.17.0, OR-Tools 9.15.6755 and g++ 14.2.0. CP-SAT used one worker, seed 69 and deterministic time limits of 1 for fits, 1 or 0.2 for columns, and 10 for links. Walk arguments store the seed, support, uniformity, intersection flag, number frozen and iterations. Rediscovery from search/disjoint uses the following commands. Compare the temporary outputs against the corresponding disjoint-* files in ../../results. Replays downstream use the archived inputs.

```sh
python3 incidence.py /tmp/prices.json
g++ -O3 -std=c++17 grow.cpp -o /tmp/grow-sun
python3 walks.py /tmp/grow-sun > /tmp/walks.jsonl
python3 stability.py
python3 columns.py > /tmp/columns.jsonl
python3 retry.py > /tmp/retry.jsonl
python3 lowlink.py --initial > /tmp/links.jsonl
python3 lowlink.py > /tmp/pointed.jsonl
python3 samples.py | cmp - Trials.v
python3 controls.py
python3 audit.py
```

Controls compare 128 ordered tiny inputs to literal enumeration with and without first-occurrence symmetry. They check 11,085 seed traces and all edge sets through edge 01 on six vertices with up to six edges, yielding 287 valid graphs. They also compare unrooted anchors against the graph table. The set audit rejects a zero dual, an inserted planted trace and a duplicated row. Kernel mutation tests remove a cycle type, a price option or the valid internal target. Unknown outcomes never count as failures of existence.

The repeat runs matched the archived search outputs byte for byte. Observed wall times in seconds were 2.77 for prices, 8.57 for walks, 2.42 for stability, 51.25 for columns, 105.52 for retries, 105.75 for initial links and 28.63 for pointed links. These measurements include concurrent workloads.

## Independent enumeration after the support reduction

`literal.py` uses the strengthened moment inequalities in Moment.v to choose the remaining jobs. For d = 16 the maximum link point degree M is six at n = 8, 9, 10 or 11, or five at n = 10. For d = 17 it is six at n = 9 or 10. The run keeps d = 18, n = 9, M = 6 as an extra test. With a point of degree six fixed, its pair link consists of two triangles. Degree five allows a triangle and a two-edge path or a five-cycle. These are independently tested against the 25 types in controls.py. Thus there are nine input jobs.

`enumerate.cpp` adds triples by increasing least point. Within one star the remaining pairs are in increasing index order. A branch may end that star only after meeting its degree floor. A partial row set is pruned on exceeding a point degree, creating a literal three-row sunflower, exceeding the disjointness cap at any row, or having too many or too few degree slots for the remaining rows. These tests are monotone for the prescribed remaining row count. No order on the non-root point degrees, optimizer cuts, integer programming software or earlier search answers are used. The counts in results/disjoint-literal.txt are zero across 1,356,571 recursive calls. Brute force agrees for 96 small cases, 62 positive and 34 negative, with and without a fixed first star. The total replay took 2.71 seconds.

```sh
g++ -std=c++17 -Wall -O3 enumerate.cpp -o /tmp/sun-enum
python3 literal.py /tmp/sun-enum | cmp - ../../results/disjoint-literal.txt
```

The search and its coverage have no verified Coq bridge yet. In particular the machine-checked degree bound for the intersecting case is still 17. At degree 16 the computation concerns only peak at most six.

The expanded replay in results/disjoint-quartets-{build,kernel}.log.gz supersedes the nine-root replay above. It adds SixEdges to the base and checks all eleven disjointness modules, including Moment and Quartets. The 88 dependency digests and 11 module digests in disjoint-quartets-objects.csv match both builds. The clean final stage took 349.74 seconds. All 60 audited statements are closed under the global context. The recursive check covered 314 libraries.

## Extremal cycle selection and sixth-row tests

Fix a 69-row family containing a five-cycle. Among all its cycles choose minimum sum of the five intersection widths, breaking ties by the **largest** canonical digit string. A canonical string is itself the least rotation or reflection. A projected row that can replace a cycle row and improve that choice cannot occur. The row being replaced is determined by the two disjoint seed rows. Every relevant meeting with a retained seed is visible inside the trace. The discovery script detects that pair. The verifier separately tests all choices of four retained rows and all cyclic orders of the resulting five when their intersection graph is 2-regular. The latter test is valid since a simple 2-regular graph on five vertices must be a five-cycle.

The inputs in results/disjoint-extremal.jsonl use the same trace, degree, pair, triple and exact-cell capacities as before. Use 16, 17 or 20 as the overall point-degree bound. The case 20 uses the unconditional point ceiling. In that case Heavy.row19 also bounds the sum of degrees on any k = 3 or 4 vertices of a planted row by 18k + 4. A point of degree above 18 costs at most two more than 18 and there are at most two such points in the row. The meeting caps for planted rows are 51, 53 and 54 respectively. The first two follow from Energy.row_bill by bounding each singleton cell by ten, the incident point degrees by 16 or 17, and dropping the nonnegative triple term. The last is Ceiling.per_row54.

For a test with five planted rows, each positive integer price multiplies a valid capacity inequality. Their combined price on each possible added trace is at least the scale. Divide the total expense by the scale, round down, and add the planted count. A bound below 69 contradicts a target family having that extremal seed and the current set of admissible traces. All fields of every price certificate are interpreted with integer arithmetic by mincheck.py, using ordinary sets.

If a trace t is provisionally present, plant one actual row projecting to t and name all its previously unseen points. Every remaining trace in the current pool gains every possible subset of those new points up to width four. Forbid the new planted row itself and any trace already making a sunflower with two planted rows. The same price calculation on this enlarged support can eliminate t. This is valid even when t occurs with multiplicity in the initial projection. The new points are determined up to relabelling, and projecting back recovers the entire original pool except for previous exclusions. Each step is replayed before deleting its pivot. Mutations test a zero price vector, a changed numerator and a final certificate with earlier deletions skipped.

The exact [replay table](../../results/disjoint-minimum.txt) separates four experiments. Its rational columns count planted rows as well as the allowance for added rows. These are tests at 69 with a particular cycle choice. A high upper bound gives no construction or feasibility guarantee.

* With cap 16, the eight direct bounds below 69 are supplemented by 11113. Its initial price is 415/6. Ten sixth-row cuts from 30 probes reduce it to 413/6. The remaining extremal types are 11111, 11112 and 11212.
* With cap 17 the test leaves eight choices. With cap 20 it leaves ten, testing below 69 for 11313 and 22222. The formal exchange argument already dispenses with the need to analyze 22222 as a separate initial seed.
* Additional passes on the three remaining cap-16 types in results/disjoint-pivots.jsonl tested 1,095, 935 and 1,469 pivots. On 11212 they removed 25 additional traces, insufficient to close the type. These counts concern one selected seed and degree cap. No whole degree profile is declared eliminated.
* The last two tables in the replay conditionally use the hand bounds of [Cells.md](Cells.md). Either reduces the number of computed unrestricted extremal possibilities to eight. Neither premise is used to check the first two tables.

The numerical certificates use abstractly numbered seed points. A formal proof still has to transport the cycle and its traces, prove the ordering argument, and validate the whole sequence of prices against an actual hypothetical family. In particular these tests do not show that the removed shapes cannot occur as other, nonextremal cycles.

The following commands reproduce the input streams from search/disjoint in order. The base and extra searches ran concurrently. Observed wall times were 5.80 seconds for the base, up to 96.11 seconds per deep pass and around two seconds per hand-bound run. HiGHS is used only in price discovery. Basic replay requires no solver.

```sh
python3 extremal.py > /tmp/extremal.jsonl
for i in 0 1 4; do python3 extremal.py deep "$i"; done > /tmp/pivots.jsonl
python3 extremal.py conditional > /tmp/hand51.jsonl
python3 extremal.py fifty > /tmp/hand50.jsonl
for n in extremal pivots hand51 hand50; do cmp "/tmp/$n.jsonl" "../../results/disjoint-$n.jsonl"; done
python3 mincheck.py
python3 ceiling.py
python3 cells.py
python3 boundary.py
python3 spaces.py
python3 tensor.py
```
