# Exceptional roots at degree 16

Run `bash search/nine/roots.sh` from `research/mean42` after the baseline build.
`FivePatterns.roots16` applies to **every** incident row at an exceptional
point of degree 16 in a regular family of four-sets.

Write the other three points in some order. Record a zero for each absent
replacement and name the exterior replacements in order of first appearance.
Alongside these names record the number of rows intersecting the given row
in exactly the centre and the corresponding point. Up to simultaneous
permutation and renaming, the possibilities are

| Exterior names | Pair counts |
|---|---|
| 1,0,0 | 0,3,3 or 1,3,3 |
| 1,1,2 | 1,1,2 or 1,1,3 |
| 1,1,1 | 3,3,3 |

`Names3` constructs the dictionary including coincident names. `Project3`
embeds its compulsory rows and all four remaining cell demands in the real
link. `Quick` proves equivalence to the existing slot search. `Term`
tests disjointness in a completed link, so an extension that only splits
cannot witness exceptionality. A task returning true excludes an exceptional
extension. The generator uses previous search counts only for load balancing.
`Shape` and `FivePatterns` check the coverage of the 105 tests in Coq,
using all six orders and the bound of eight on disjointness at a root.

## The uniform bound

`TriDefs` assigns each neighbour one of three marks, split, exceptional at
degree 16, or exceptional below 16. Keep those marks on the same points
across the split component. The two integer schedules give prices with and
without a fresh exterior label at the centre. The row audit covers every
ordered combination of split, high and low positions. All-exceptional rows
pay at least 48 directly. The proof transports the prices through the
actual renaming, bounds every incidence, then exchanges the two finite
sums. No relaxation or enumeration of degree profiles enters the theorem.

`Nine.tri_bound` gives, for every regular family of four-sets in the degree
band 13 through 16, with e_j exceptions of degree j and r all-exceptional rows,

    208 (4 |F| - 14 |points F|) + 48 r
        <= 611 e_13 + 602 e_14 + 613 e_15 + 608 e_16.

At 69 rows on 18 points, the left side is at least 4992. Eight exceptions
supply at most 4904. This excludes 291 remaining pairs of degree profiles
including 274 of mixed exceptional degrees, without a meeting threshold.
`Nine.mean_with_eight` proves the mean bound in the band with at most eight
exceptions without a support hypothesis. The reduction still needs the
other cases of the mean problem and the separate Iota bound.

After the root build run

    bash search/nine/prices.sh
    python3 search/nine/replay.py
    python3 search/nine/coverage.py
    (cd search/nine && coqchk -bytecode-compiler yes -Q ../../proof '' -Q ../../../../coq Sunflower Nine Witnesses)

The two optional SciPy steps of discovery, continuous optimization followed
by integer feasibility, run with `python3 search/nine/find.py`. Only the
integer vector matters for the proof. The catalogue of root extensions, the
component audit and the row audit all use checked VM casts.

## Named threshold searches

`python3 search/nine/verify_runs.py` independently reconstructs all the saved
assignments, including named pair and triple completions, exception flags,
the objective, all sunflowers and the extra root cuts. With OR-Tools,
`python3 search/nine/named_run.py` also checks the model hashes. Add
`--search` for fresh time-limited runs under the rerun prefix.

All four searches use threshold 2899. The eight-exception relaxation is
infeasible after installing the proved inequality. Runs at nine, mixed
nine and unrestricted count each ended UNKNOWN. Their six intermediate
assignments all have actual exceptional set of size 18 and thousands of
sunflowers. The independent checks reject all six. No solver result
is used in the formal exclusion.
