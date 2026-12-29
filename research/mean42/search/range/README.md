# Pricing different exceptional degree distributions

Run from `research/mean42` after the build in `search/nine`.

    python3 search/range/ledger.py
    python3 search/range/review.py

These scripts use only the Python standard library. The first intersects
three integer tests with every entry of the previous ledger and separately
enumerates the ten-exception cases directly from incidence. The second
recomputes all three charges on each of 562 literal links, 95,770 marked
components and the complete space of local row tests. The optional SciPy
discovery step runs with `python3 search/range/optimize.py`. Its output
is immaterial to the proof once A.json, B.json and C.json are fixed.

For a profile h of exceptional counts at degrees 13, 14, 15 and 16
respectively, the three thresholds on 18 points at 69 rows are

| Schedule | 13 | 14 | 15 | 16 | Required sum |
|---|---:|---:|---:|---:|---:|
| A | 960 | 1680 | 1500 | 1200 | 14400 |
| B | 330 | 1020 | 990 | 1120 | 10080 |
| C | 960 | 1540 | 1692 | 1200 | 14400 |

All schedules use 600 times the excess degree above 14. B reduces the
target by 120 per split component. Since a split link has two components,
subtract 240 at every point and adjust each exceptional coefficient by
the same amount. A and C allow a zero fee on exceptional degree-16
incidences. All-exceptional rows are included. Their minimum total fee
is zero. The earlier inequalities with positive fees still apply.

`Remaining.membership` proves that regularity, 69 rows, 18 support
points, the degree band, exactly ten exceptions **and these three
inequalities** imply membership in `remaining10`. Its length is 20.
The finite list uses the identity that the total degree deficit below
16 equals 12. The four counts in each group are nonnegative and sum to
10 and 8. Eliminating the last exceptional count and the last two split
counts leaves five integer indices. No optimality or feasibility claim
about an individual profile follows from list membership.

## End-to-end result

`Range.profile_limits` proves all three inequalities in the table from
regularity of a family of four-sets, 69 rows, 18 support points and
degrees between 13 and 16. It places no restriction on the number of
exceptions or the number of ordered meetings. `Range.ten_profiles`
therefore removes the extra premise of `Remaining.membership`.
`Range.ten_mixed` shows that when there are ten exceptional points, none
has degree 13 and at least one has each of degrees 15 and 16.

| Number of exceptions | Previous profile pairs | Removed by A | Further by B | Further by C | Left |
|---:|---:|---:|---:|---:|---:|
| 10 | 387 | 351 | 10 | 6 | 20 |
| 11 | 373 | 197 | 1 | 19 | 156 |
| 12 | 349 | 28 | 0 | 4 | 317 |

No higher count changes. This removes 616 pairs from 2,069, leaving
1,453. [The complete ledger](../../results/range-coverage.json) retains
the previous cap on all-exceptional rows and gives all three signed
margins. A negative margin suffices for exclusion. See also the
[616 excluded pairs](../../results/range-excluded.csv) and
[20 remaining pairs at ten](../../results/range-ten.csv). These counts
are for pairs of histograms. A surviving pair need not be realizable.

`Range.range_reduction` gives an equivalence between `mean42_at69` and
the absence of a family satisfying `range_frontier`. This includes the
earlier obligations outside the band. The separate assumption
`IotaAtMost 4 27` remains explicit in `Range.conditional_range68`.

Run `bash check.sh` from `research/mean42` for the full replay. With the
prior Coq dependencies already built, `python3 search/range/check.py`
rebuilds the three schedules in a temporary directory using the proof
templates under `search/nine`. It checks the statement assumptions, the
exact contents of the 20-row CSV and deliberate mutations. A single
recursive kernel run covers all 35 additional modules and the prior
45 modules in `search/nine`. It verifies both module inventories.

## Twenty labelled searches

`python3 search/range/pinned.py` verifies the archived run records
without the solver. With OR-Tools 9.15.6755 installed, add `--models` to
rebuild each initial model and compare its hash, or `--search` for new
time-limited runs. The files `results/range-00.json` through
`results/range-19.json` follow the order of `results/range-ten.csv`.

For each profile we name the ten exceptional points first, then the eight
split points. Within each group, assign degrees in increasing order.
Every family with that profile admits such a labelling by a permutation
of the support. The model includes a binary selector for every four-set.
It uses the same shared completion variables and constraints as the
previous labelled runs, now with fixed point degrees and flags, and the
same M ≥ 2,899 threshold. Every one-worker run ended UNKNOWN at a 60-second
limit. There was no returned assignment to test. The seed for row i is
4400 + i with zero-based indexing. The solver runs give no exclusions.

The most direct remaining case at ten is the first exceptional histogram,
eight degree-15 and two degree-16 points. It gives equality in A. Thus all
the nonnegative slacks used to prove A must vanish, including the slack
on each marked split component, each row, and every charged degree-15
link. A useful next step is to match these tight configurations on the
same pairs of named points, retaining the actual two-point completions.
A full treatment must also cover the other ten exceptional histograms,
higher exceptional counts and cases outside the band.
