# Continuation prompt for a fresh research session

Continue my sunflower research in [thomas-falk-research/sunflower-formal](https://github.com/thomas-falk-research/sunflower-formal) on `research/mean42-global`. Execute the research, implement the search, run the experiments, prove the claims in Coq and push verified work to the same branch on `origin`. Do not stop at planning. Use independent judgment and let counterexamples change the approach.

**My immediate priority is global integer optimization over individually identified exceptional links, enforcing complete codegree distributions and exact shared-row identities.** The first open case has four exceptional links. Aim to settle the full 18-point degree band. Treat every unproved premise as an open obligation. Give me reproducible evidence, countertests and end-to-end Coq proofs for mathematical claims. Report the boundary of the result even if the target remains open.

## 1. Establish the starting point

The last mathematical checkpoint is `0aba9727cc90a162da0050a9fa27a80c62134789`. It follows `957523be3803db4362f180e410381e8f50475bfa`. The handoff commit adds this prompt. The repository may have a single-branch fetch configuration. Inspect the current checkout, local instructions, remotes, branch and working tree first. Preserve uncommitted work and subsequent commits. If the repository is missing, use a fresh checkout.

```sh
git clone --single-branch --branch research/mean42-global https://github.com/thomas-falk-research/sunflower-formal.git
cd sunflower-formal
```

For an existing checkout fetch the branch explicitly if needed.

```sh
git fetch --no-tags origin refs/heads/research/mean42-global:refs/remotes/origin/research/mean42-global
git status --short --branch
git log -4 --oneline
git ls-remote origin refs/heads/research/mean42-global
```

Work on that branch, fast-forwarding only when safe. Check ancestry against the mathematical checkpoint. If the checkpoint is outside a shallow history, deepen the branch history before drawing conclusions. Work under `research/mean42/`. The archive branch is optional historical context. Nothing there is needed by the current proof build.

Read `README.md`, `Colour.md`, `Overlap.md`, `results/colour-audit.log`, `results/colour-checks.log`, `results/assembly-run.log` and `results/mutations.log`. Inspect the definitions and statements in `proof/Core.v`, `Parity.v`, `Energy.v`, `Weights.v`, `Rebate.v`, `Band.v`, `SplitLinks.v`, `Across.v`, `ColourBound.v`, `PairMultiplicity.v` and `NeighbourControl.v`. Read `search/overlap/assembly.py`, `colours.py`, `check_colours.py` and `mock-assembly.json`. Treat the Coq statements as authoritative when a summary is ambiguous.

The prior toolchain used Coq 8.18.0, OCaml 4.14.1, Python 3.12.14, Bash and GNU Make. The optional searches used NumPy 2.3.5 and SciPy 1.17.0. Check installed versions. If necessary, set up a compatible environment and document it. Do not depend on previous chat state, ignored build products or a particular scratch directory. From `research/mean42/`, reproduce the baseline.

```sh
sha256sum -c --quiet SHA256SUMS
python3 search/overlap/verify.py
python3 search/overlap/check_colours.py
bash check.sh
```

Allow time for the recursive kernel checks. Work on independent tasks during the build. Before the handoff, all 74 local modules were covered by recursive checks in two runs. These included 323 distinct libraries. Eleven positive and deliberately corrupted compiler pairs passed their expected tests. Recheck the current tree yourself.

## 2. Keep the target precise

A row is a four-element set. `Regular 4 F` means a family of distinct four-sets with no three distinct rows having equal pairwise intersections. The empty core counts. The support is exactly the points that occur. `d(x)` counts rows containing x. `M = total_meetings F` counts ordered intersecting row pairs including the diagonal. For 69 rows, M is odd, so a violation of mean 42 starts at 2,899. The goal is an upper bound on the mean, not on every row.

The main band target has the following type. This definition states the goal and supplies no proof.

```coq
Require Import PairMultiplicity NeighbourControl.
Definition band18_target :=
  forall F, Regular 4 F -> length F = 69%nat ->
    in_band F -> mass (points F) = 18%Z ->
    (total_meetings F <= 42 * mass F)%Z.
```

The first milestone adds `mass (exceptions F) = 4%Z` as a hypothesis. A stronger result would rule out such families even without a meeting threshold. Distinguish these statements carefully. If the four-exception case closes, continue with larger counts or derive a uniform inequality. Track coverage of every remaining case.

For each x, the triple link L_x consists of rows containing x with x removed. An exceptional point has two disjoint triples in L_x that both meet a third triple there. This is exactly `splitb F x = false`. Its peak disjointness degree is at most eight. A nonexceptional link splits into two intersecting blocks with disjoint supports. Only the latter admit the separated-block argument. Review the 72-entry intersecting triple catalogue and its scope before using it.

Previously checked results to preserve and reapply include the following.

- The mean bound holds at 69 rows when the maximum degree is at most 15. In the band 13 through 16, a violation needs support exactly 18.
- `ColourBound.colour_compatibility` gives `4000 |F| − 14282 |support| ≤ 5738 e`, where e is the number of exceptional points. At 69 rows and 18 points this forces e ≥ 4, with no assumption on M. `mean_with_three` proves the corresponding mean result.
- Write D for the exceptional degree sum and H for the number of rows containing at least two exceptional points. In this 18-point case `Across.compatibility` gives `5760 + 108 H ≤ 414 D − 3360 e`. Inspect `OverlapBound.marked_compatibility` for a further constraint with its explicit degree hypothesis.
- `ColourBound.colour_reduction` describes the unrestricted remaining problem. `conditional_colour68` also requires `IotaAtMost 4 27`. Closing this band alone would neither settle every other degree range nor discharge that separate hypothesis. Do not claim an unconditional 68, a solution of the general conjecture, priority or independent peer review without evidence.

## 3. Start with the two known failures

The prior assembly search fixed four degree-16 exceptional stars, required every row to have a split point, and balanced anonymous signatures. Its 45-second run with pair integrality timed out. This gives no infeasibility result. Both numerical examples below are rejected accounting records. Neither is an actual family.

1. The saved record at M = 2,899 matches all 212 split incidences and 64 exceptional incidences. It contains six hits of exceptional pairs with codegree five and ten hits of pairs with codegree six. Each class hit count must be divisible by its codegree. Use `PairMultiplicity.pair_integrality`.
2. Keeping the other row types fixed, the only divisible adjustment changes those hit counts to ten and six. Its meeting expression is 2,903. All positive codegrees incident to the four exceptional points are five or six. Each degree-16 point needs at least three neighbours of codegree six since `5a + 6b = 48`. The record has only two directed six-neighbours across all four points, against a minimum of twelve. Use `NeighbourControl.three_sixes` and `two_directed_impossible`.

Reproduce both failures from the records. Show which constraints reject each and test that removing the relevant constraints restores the intended numerical control. The existing Python reconstruction and Coq counting laws have distinct scopes. Raise the standard by formally connecting the concrete record encoding and the counting contradiction wherever feasible.

## 4. Build an identity-preserving model

The following is a proposed research route. Independently derive and test every equation, prove its applicability, and improve it if evidence warrants. Do not use a hypothesis about the unresolved cases as a solver constraint.

- Start with exactly four named exceptional points and fourteen named split points on support 18. Permit **all** degree choices 13 through 16 consistent with the proved constraints. Include the all-exceptional row and its absence. There are 276 point incidences. A normalization by relabeling needs a proof of coverage. Allow the number of exceptional points to vary in the general model.
- Use one binary variable for each of the 3,060 four-subsets of an 18-point labelled support, or an equivalent exact representation. All four links containing a selected row must refer to that same row. Define degrees, pair codegrees q_xy, and triple multiplicities r_xyz from these variables. Track every pair including zero codegrees. Demand symmetry, correct endpoints and exact neighbour lists. Keep all split–split, split–exceptional and exceptional–exceptional pairs.
- For every x, enforce `sum_{y≠x} q_xy = 3d(x)`. For every distinct x,y, enforce `sum_{z outside {x,y}} r_xyz = 2q_xy`. Check q ≤ 6 and r ≤ 2 against rank-two and rank-one sunflower-free link bounds before pruning on them. At each point keep counts of neighbours of every multiplicity, with their actual identities. Aggregate histograms cannot substitute for the shared matrix.
- A pair link at x,y consists of the two-point completions of that pair. Require the same completions when recovered through L_x and L_y. Likewise synchronize replacements of triples. Track which named neighbours actually co-occur rather than only the number of times they occur.
- Enforce the exceptional predicate in both directions. Require actual obstruction witnesses at exceptional points and exclude them at split points. Use the catalogue where justified. Enforce all sunflower constraints, including the empty core. If direct encoding is expensive, separate violated constraints lazily and independently check every candidate.
- Investigate an exact objective using inclusion–exclusion. With sums over unordered distinct subsets, test and prove `M = sum_x d(x)^2 − sum_{x<y} q_xy^2 + sum_{x<y<z} r_xyz^2 − |F|`. The last term uses distinctness and rank four. One-hot multiplicity selectors can make this linear. Cross-check it against a direct ordered-pair count. Also test `k(F,R,x) = sum_y q_xy − sum_{y<z} r_xyz + 1` where y,z run through the other three positions of a selected row R containing x.
- Use the labelled model as a reference. If it is too large, split by exceptional degrees, the six exceptional pair completion graphs at e = 4, or the presence of the all-exceptional row. Prove that the cases cover the intended domain. Use decomposition, symmetry breaking, counterexample-guided cuts or column generation when useful. Preserve a concrete map from each real family to the model, including all transformations and restrictions.

Optimize M or test feasibility of M ≥ 2,899. For every survivor reconstruct the actual family if possible. For a failed reconstruction, identify the missing consistency condition, seek a general lemma, prove it and replay the search. If a genuine counterexample appears, independently validate all 69 sets, their support, all triples of rows, exact links and exact M. Formally certify it and report it even if it refutes the desired claim.

## 5. Evidence and acceptance standard

- Build an independent verifier using a different implementation from the candidate generator. Test small exhaustive domains where brute force is possible, real positive examples such as `f15`, `f16`, `crossed` and `W50` under their actual hypotheses, point relabelings, row permutations and deliberately invalid families. The W50 example has a row meeting 44 rows while M = 1,640. Do not confuse a high individual count with a high mean.
- Mutate one condition at a time. Include mismatched completions with the same pair count, omitted zero codegrees, a misclassified link, swapped neighbour identities, an empty-core sunflower, duplicate rows, a wrong diagonal contribution and off-by-one objective bounds. Verify the valid instances still pass. Test symmetry reductions against unsymmetrized small instances. Include ablations of anonymous versus named links and pair counts versus actual completions.
- Use exact arithmetic for final checks. Record input hashes, seeds, solver versions, bounds, statuses, timeouts, resource consumption, case counts, wall time and counterexamples. Distinguish candidate generation, a feasible relaxation, a verified family, a formally proved bound and a conditional reduction. A solver status, floating point dual, sampling result or timeout is insufficient for a proof.
- For exclusions, supply a Coq proof from the original family definitions through the model and its coverage to the conclusion. A reflected checker with a proved soundness theorem and replayable certificate is acceptable. Prove the soundness of every pruning rule used by a final exclusion. Do not introduce unproved axioms, admissions, unchecked casts or assumptions equivalent to the missing result. Inspect `Print Assumptions`, state all theorem premises, and run recursive `coqchk -bytecode-compiler yes` over every new proof root. Test corrupted certificates and positive controls through the same checker.
- If the full target remains open, deliver the strongest independently checked improvement you can obtain, an exact statement of the residual problem, machine-readable case coverage and reproducible evidence. Prioritize a new theorem or a validated falsification over more unverified profiles. Do not attribute results to latent reasoning without a controlled comparison.

## 6. Preserve the work

Commit useful checkpoints under `research/mean42/` on `research/mean42-global` and push them to `origin` without force. Preserve code, Coq sources, exact certificates, compact logs, counterexamples, documentation and a replay script. Update `check.sh`, tests and the checksum manifest. After staging intended files, regenerate the manifest from that directory.

```sh
git ls-files -z -- . | grep -zv '^SHA256SUMS$' | sort -z | xargs -0 sha256sum > SHA256SUMS
sha256sum -c --quiet SHA256SUMS
git add SHA256SUMS
git diff --cached --check
```

Run a final end-to-end build and replay from a clean checkout including new dependencies. Verify the remote branch hash equals the final local commit and report any deviations or blockers. Leave no essential evidence only in temporary storage. Finish with the exact new theorem statements, the countertests and their outcomes, limitations, reproducible commands, links to commits and the highest-value remaining mathematical step.

Historical experiments are archived separately at [research/mean42-session-archive](https://github.com/thomas-falk-research/sunflower-formal/tree/1e81fd597df00f6fced3d58b421b8ed08e16264f/research/session-archive). The earlier multiplicity-four problem on 22-member families and the present four exceptional points on 18 support points are different problems. Keep them distinct.
