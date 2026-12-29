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

## A charge on an entire degree-15 link

`StarCost.cost_from_book` gives a total charge of at most 848 **conditional
on** `covers15 (Lx x F) leaves15` and the stated regularity and degree
hypotheses. It extends a final dictionary to an injection on the natural
numbers with a left inverse. `FullChart` then transports every nonempty
trace on the link, including the exterior replacements. `Audit15` checks
the sum and invariance under reordering at all 562 stored completions.
The split prices use scale 512. An exceptional incidence costs 142 at degree
13, 96 at degree 14 and 20 at degree 16. At degree 15 the price depends on
its position among the 21 rooted patterns. The row test takes the minimum
of all eligible charges.

After the nine-exception price build, run `bash search/nine/fees.sh` and
`python3 search/nine/check15.py`. To regenerate the numerical search
in memory and compare with the saved masks, run
`python3 search/nine/retain.py --numeric --leaves-only` with a C++17
compiler. For an independent lexicographic traversal, run
`python3 search/nine/lex15.py`. The two orders produce different numbers of
labelled completions. They agree on every task's extension and exception
status and on the six distributions of rooted patterns. These are
cross-checks. The required catalogue coverage is a separate Coq obligation.

## Closing the catalogue and excluding nine exceptions

Run `bash search/nine/finish.sh` after the fee build. `Keep0` through
`Keep5` check all 146 initial states. An exceptional completion must appear
in the book up to relabelling and row order. `Catalogue15.catalogue15`
proves double negation of this assertion. That suffices because both the
integer inequality in `Ten.bound15` and the list membership in
`NamedDegrees.degree15_profiles` are decidable. No classical axiom is
needed. The proof of coverage uses the search inside Coq. Neither the C++
traversal nor the independent Python traversal supplies a premise.

Under regularity and the degree band 13 through 16, `Ten.star_bound` gives

    512 (4 |F| - 14 |points F|) + 64 r
        <= 1334 e_13 + 1344 e_14 + 1360 e_15 + 1344 e_16.

Thus 69 rows on 18 points require 12,288 units even at r = 0. Nine
exceptions supply at most 12,240. At ten exceptions r is at most 20.
`Ten.at_least_ten` requires no meeting hypothesis.
`Ten.mean_with_nine` proves M ≤ 42 |F| under regularity, 69 rows, the
degree band and at most nine exceptions, for arbitrary support.
`Ten.ten_reduction` gives the exact residual problem.
`Ten.conditional_ten68` still requires both its exclusion and
`IotaAtMost 4 27`.

For an exceptional point of degree 15, the six possible codegree lists
are in `Hist15.lists15`. The first entry counts distinct neighbours, the
next six count neighbours by positive pair multiplicity. On 18 points,
`NamedDegrees.zeros15` restricts the number of other points of codegree
zero to 4, 5 or 7. At an exceptional point of degree 16,
`Neighbours16.no_codegree_three` excludes multiplicity three for **each**
other point, without a support restriction.

Run `python3 search/nine/coverage10.py` for the exact intersection with
the earlier bounds. The nine-exception exclusion removes the remaining
390 profile pairs, including 372 with mixed exceptional degrees. At ten,
229 of the 387 pairs get tighter limits on r. The two coverage files
`results/nine-coverage.json` and `results/ten-coverage.json` keep all
4,529 original pairs and their running limits. A nonnegative limit is a
necessary condition only. At this stage 2,069 pairs include every count from
ten through eighteen. The file `results/ten-excluded.csv` lists the new
exclusions individually. [Three further inequalities](../range/README.md) reduce this to 1,453. Run `python3 search/nine/corrupt.py` to check
twelve original and mutated claims in the same compiler.

## Reproduction and follow-up searches

The main `bash check.sh` calls `bash search/nine/check.sh --with-range` once the
baseline dependencies are ready. It rebuilds the tables and proof modules,
checks the statements and assumptions, and runs a recursive kernel check
on `Range Witnesses NamedDegrees`, including `Ten`. The standalone run without `--with-range` checks `Ten Witnesses NamedDegrees`. The audit checks that the union of their
dependencies covers every Coq file here. `bash search/nine/replay.sh`
reruns the independent arithmetic, candidate checks, traversal and mutations.

`python3 search/nine/check_named10.py` checks the four additional run
records. With OR-Tools 9.15.6755, `python3 search/nine/ten_search.py`
rebuilds their model hashes, and the optional `--search` flag starts fresh
time-limited searches. The model keeps all 3,060 labelled rows, the
threshold M ≥ 2,899 and the earlier constraints. It also imposes the new
bound, the six degree-15 lists including zeros, and the degree-16 exclusion
of codegree three. With nine exceptions the relaxation was infeasible
after the proved bound. Ten exceptions, mixed ten, and unrestricted count
all timed out with UNKNOWN and no assignment to review. None of these
three runs changes the coverage.
