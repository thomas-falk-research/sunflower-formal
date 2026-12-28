# Eight exceptional links are necessary in the 18-point band

[Later refinements](Refined.md) exclude another 64 profiles. The counts below refer to the first eight-exception bound.

**Theorem.** If a sunflower-free family has 69 distinct four-element sets on exactly 18 support points and every degree lies between 13 and 16 inclusive, then at least eight points have exceptional links. There is no meeting-count hypothesis. [Eight.at_least_eight](proof/Eight.v) proves this from the original family definitions.

Consequently **all 199** previously open seven-exception profiles are excluded. These comprise 18 profiles with all seven exceptional degrees equal to 16 and 181 with at least one lower degree. [The CSV](results/eight-seven.csv) gives the two histograms, labelled count, previous bound, new loss and exact shortfall for each. Reported counts refer to degree and class assignments, with no assertion of realizability.

## Inequality and scope

Write n for the size of the union, e for the number of exceptional points, and A for the number of rows consisting entirely of exceptional points. A point x is exceptional if two disjoint members of its triple link both meet a third member. [SplitLinks.obstruction](proof/SplitLinks.v) identifies this with `splitb F x = false`. A split link separates into intersecting components on disjoint supports. The empty core counts as a sunflower.

For **any** `Regular 4 F` in the degree band, [Eight.mix_bound and Eight.eight_bound](proof/Eight.v) give

\[
 1240(4|F|-14n)+440 A \ \le\ \sum_{x\text{ exceptional}}\ell(d_x) \ \le\ 4246 e.
\]

| Degree d | Per-incidence debit | Loss ℓ(d) = 1240(d − 14) + d × debit |
|---:|---:|---:|
| 13 | 422 | 4,246 |
| 14 | 303 | 4,242 |
| 15 | 200 | 4,240 |
| 16 | 110 | 4,240 |

At 69 rows on 18 points the left side is at least 29,760. Seven times the maximum loss is 29,722, leaving a gap of **38**. The 19 exceptional histograms actually left by the [previous proof](Seven.md) have gaps from 68 to 80. The proof also bounds A by nine when e = 8.

These are selected statements with the notation of the sources.

```coq
Theorem at_least_eight F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (points F)=18 -> 8<=mass (exceptions F).

Theorem mean_with_seven F : Regular 4 F -> length F=69%nat -> in_band F ->
 mass (exceptions F)<=7 -> total_meetings F<=42*mass F.

Theorem eight_reduction : mean42_at69 <-> forall F, ~eight_frontier F.
Corollary conditional_eight68 : IotaAtMost 4 27 -> (forall F,~eight_frontier F) -> GAtMost 4 68.
```

The second theorem has no support-size premise. It uses the earlier result that any violation in this band would have support exactly 18. The frontier retains the seven-link conditions and, in the band, requires at least eight exceptions and the new loss inequality. Excluding this frontier and proving `IotaAtMost 4 27` remain separate obligations. No unconditional four-uniform bound of 68 is claimed.

## Local extension obstructions

Fix a row R with distinct points x,a,b,c. Let zᵢ be the unique outside point replacing i to make another row, when it exists. The rank-one bound gives uniqueness. Set pᵢⱼ equal to the number of members meeting R in **exactly** the pair i,j. In particular pᵢⱼ is generally smaller than the pair codegree. In the x-link at the root {a,b,c}, let k count triples meeting that root, including itself. Write s for the number disjoint from it. Then

\[
 d_x=k+s,\qquad
 k=1+p_{xa}+p_{xb}+p_{xc}+
 [z_a\text{ exists}]+[z_b\text{ exists}]+[z_c\text{ exists}].
\]

Call the edge from x to a failed if a is split, zₓ and zₐ both exist and differ, and pₓₐ ≥ 2. Previous work gave s ≤ 7 on a failed edge. The new proofs have no band, support-size, or exception-count premise.

| Hypotheses in addition to regularity and the specified row | Conclusion | Source |
|---|---|---|
| dₓ = 16, a split, zₓ and zₐ present and distinct | pₓₐ ≤ 1 | [extension_obstruction](proof/Obstruction.v) |
| dₓ = 15, a and b split, zₓ and zₐ present and distinct | pₓₐ ≤ 1 | [second_obstruction](proof/Second.v) |
| dₓ = 16, zₐ and zᵦ present, z꜀ absent | pₓₐ and pₓᵦ cannot both equal 3 | [twin_obstruction](proof/Obstruction.v) |

Here is the search behind the first statement. Name the initial dictionary [a,b,c,w,v] where w = zₓ and v = zₐ. The x-link contains the two triples abc and bcv, encoded by 7 and 22. Splitting at a forces every triple with trace {a} to contain w. When b is also split it forces w on trace {b} as well. These are requirements on the **same actual outside point**. The other two replacements have counts r,s′ in {0,1}. The singleton traces have counts i,j,u in {0,1,2,3} with i ≥ 2. The remaining triples avoid the root. The number requested is dₓ − (2+r+s′+i+j+u). The old s ≤ 7 bound justifies testing only k ≥ 9 at degree 16 and k ≥ 8 at degree 15. This gives 64 and 90 tests. The twin test uses [a,b,c,v] with masks 7 and 14, the other required replacement, two cells of size three, and all four possible last counts.

[Extend](proof/Extend.v) enumerates a cell by its exact intersection with a prefix of a dictionary. It chooses old labels and appends consecutive names for all newly encountered labels. For distinct masks y,h,g the new triple y completes a sunflower exactly when

```text
y AND (h OR g) = h AND g.
```

Each new triple is checked against every earlier pair, including pairs of additions. This tests every core size. There is no fixed support ceiling. [Packing.pack_mono](proof/Packing.v) proves that extending the dictionary never lowers the least packed mask of a remaining triple. [SearchSound.run_complete](proof/SearchSound.v) repeatedly chooses the least such mask in the current cell. The chosen mask is offered and distinctness makes subsequent masks strictly larger. The next cell can start again at zero. This proves completeness of the symmetry reduction. The finite rejections use kernel-checked VM conversion in [ExtCert](proof/ExtCert.v), [SecondCert](proof/SecondCert.v) and [TwinCert](proof/TwinCert.v).

[Projection](proof/Projection.v) produces the required cells from actual rows. [Rooted](proof/Rooted.v) also states the rank-three nonextension separately, for any regular triple family containing the seeds and demands. It records the 17 original projections. In the last projection the first two split neighbours are exchanged. The direct rank-four theorem needs no selection of representatives.

## From named local cells to a uniform sum

1. **Mark once per point.** In each split component distinguish split neighbours, degree-16 exceptions, and exceptions below 16. Every occurrence of a given name in the component gets the same mark. A price sees which of the three neighbours are split and whether *any* of them is a lower-degree exception. Since the centre is split, the latter bit is exactly the bit for the whole row.
2. **Price split incidences.** The key includes the three singleton counts and the absence and equality pattern of the visible replacements. A separate price applies if the centre's own replacement is present and distinct from all visible ones. The existing common-exterior test restricts when this price is available. [MixBlocks](proof/MixBlocks.v) checks the minimum total for each marked catalogue block of size t. It is at least 1240(t − 7), plus 420 for t ≤ 6 or minus 420 for t ≥ 10. A block of size ten forces its companion to have size at most six. The shifts therefore sum to a nonnegative number. [MixBook](proof/MixBook.v) transfers this to every split link using the actual census renaming. The total there is at least 1240(d − 14).
3. **Price exceptions.** Every occurrence of x contributes the negative debit in the table. The generic bound dₓ ≤ k + 8 improves to k + 7 on a failed edge. In that case dₓ ≤ 15, and dₓ ≤ 14 when at least two neighbours are split. The twin condition also gives dₓ ≤ 15. The debit decreases with degree, so these upper bounds give safe lower bounds on what the row must pay.
4. **Use the same four names.** [MixOrder](proof/MixOrder.v) puts split points first and designates a lower-degree exception last whenever one occurs. This accounts for the extra debit of at least one lower-degree point. In the other case all exceptions have degree 16. [MixCheck](proof/MixCheck.v) and [MixRows](proof/MixRows.v) use the same six pair cells and four replacement labels for all four incidences. They enforce the earlier split-edge and [shared cut](proof/SharedCut.v) constraints. A row has net score at most zero. A row made of exceptions alone contributes at most −440. The sentinel 12,400 handles impossible test inputs and never contributes a bonus to an actual row.
5. **Sum by points and by rows.** At an exception the difference between 1240(d − 14) and the total incidence score is exactly ℓ(d). Exchanging the two sums and using ∑d = 4|F| proves the inequality. No solver verdict or feasibility assumption enters this proof.

## Evidence and reproduction

The [integer book](search/eight/book.json) contains two arrays of 1,046 integers, the shift, the four debits and the auxiliary search ceiling 4,251. The exact maximum used in the proof is 4,246. [Discovery](search/eight/discover.py) uses a floating LP and then an integer feasibility search. [Rendering](search/eight/render.py) expands the prices into [MixRates](proof/MixRates.v). The formal proof checks the resulting tables directly.

* [Independent replay](results/eight-replay.txt) checks 95,770 block markings and 2,348,756 row tests, allowing every subset of lower-degree exceptions. It detects a one-unit corruption at a tight block. Allowing the low bit to vary independently across occurrences fails 2,200 block tests. Removing the degree-16, degree-15, or twin rule separately breaks 1,624, 751, or 96 row tests, respectively. These are failures of this certificate under relaxed checks.
* [Root controls](results/eight-roots.txt) compare lexicographic enumeration in either cell order with unrestricted named enumeration in 576 small cases. They map all 123 earlier profiles to the 17 archived tests, independently rerun the three sweeps, and display genuine regular triple-link witnesses one degree below the three thresholds. The old literal-set CP-SAT comparison again agrees on all 485 starts. Omitting triples entirely among additions gives 118 false positives in that experiment.
* [Build](results/eight-build.txt) and [recursive transcript](results/eight-kernel.log.gz) document a staged end-to-end build in a fresh clone, fast-forwarded as the proof grew. The earlier recursive run was restarted to include Rooted. The combined run passed on 127 local modules, 34 upstream modules and 215 Coq libraries. Compiled local objects matched the working build byte for byte. [All 122 selected assumption audits](results/eight-assumptions.txt) closed under the global context. [Control logs](results/eight-checks.txt) include all 42 paired compiler tests and the earlier family, identity, multiplicity and relabelling controls.
* [Coverage](results/eight-coverage.json) intersects the new bound with the old limits on A for all 4,529 histogram pairs. The 199 newly excluded pairs cover 803,209,818,528 assignments of degree and class to distinct labels. [Counts](results/eight-census.txt) leave 2,814 histogram pairs at e = 8 through 18, including 354 at eight. Bounds on A improve on 286 surviving pairs, including 136 at eight.

Run from `research/mean42/` with Coq 8.18.0 and Python 3.12.14. The main proof and checks use the Python standard library. Allow about two hours for the current full replay with the supplemental proofs.

```sh
sha256sum -c --quiet SHA256SUMS
bash check.sh
```

For a fast arithmetic and link replay without recompiling, run

```sh
python3 search/eight/roots.py
python3 search/eight/replay.py
python3 search/eight/coverage.py
python3 search/eight/review.py
```

### Labelled experiments

[The optional model](search/eight/labelled.py) retains all 3,060 four-subset decisions and the complete labelled pair, triple and degree selectors, including zero codegrees. It adds the weighted inequality and separates local violations using the actual rows witnessing each replacement. A guard is tied to those rows and the relevant split and degree selectors. For instance, on R = {x,a,b,c} the exact pair cell equals qₓₐ − rₓₐᵦ − rₓₐ꜀ + 1. The twin cut also guards absence of the last replacement by a triple multiplicity of one. See [the previous model description](Named.md) and [the independent replay](search/eight/review.py).

| Run at M ≥ 2,899 | Seed | Wall limit | Solver outcome | Rejected assignments |
|---|---:|---:|---|---:|
| [Seven, all degrees allowed](results/eight-seven.json) | 4280 | 60 s | Infeasible with the new bound | 0 |
| [Eight](results/eight-eight.json) | 4281 | 150 s | Unknown | 1 |
| [Eight, at least one lower degree](results/eight-mixed.json) | 4282 | 150 s | Unknown | 2 |
| [Variable count](results/eight-free.json) | 4283 | 150 s | Unknown | 3 |

[All six assignments](results/eight-runs.txt) contain sunflowers. None is evidence of feasibility. The three timeouts establish no exclusion. The stronger exclusion at seven follows directly in Coq, without any meeting threshold.

Optional commands with NumPy 2.3.5, SciPy 1.17.0 and OR-Tools 9.15.6755 use one solver worker for the labelled model. The first two commands compare the integer vector and the four model hashes. The last command creates new `rerun-eight-*.json` records and preserves the archived ones. Time-limited runs may differ.

```sh
OPENBLAS_NUM_THREADS=1 python3 search/eight/discover.py
OPENBLAS_NUM_THREADS=1 python3 search/eight/labelled.py
OPENBLAS_NUM_THREADS=1 python3 search/eight/labelled.py --search
```
