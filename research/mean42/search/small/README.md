# A lower bound using the degree-13 split points

For a regular family of 69 four-sets on 18 points with all degrees
from 13 to 16, write e for the number of exceptional points, a for
the number of degree-13 exceptions and x for the number of degree-13
split points. [Short.degree13_limits](Short.v) and the earlier
[minimum of eleven](../zero/Eleven.v) give the simultaneous bounds

    e ≥ 11,    e ≥ 10 + x,    e ≥ 9 + a + x.

In particular, at eleven exceptions there is at most one degree-13
split point. At twelve there are at most two, and no more than three
degree-13 points overall. These statements do not assume a high
meeting count. On arbitrary support in this degree band,
`Short.mean_short` gives M ≤ 42·69 if any one of these three
necessary conditions fails.

## Why a small component matters

At a split point the two intersecting components have sizes adding
to the point degree. When that degree is 13, one component has size
at most six. We can therefore add a positive payment k to the previous
linear target at this point if every component of size j receives
at least

    840(j − 7) + k · [j ≤ 6].

For other degrees, ignoring this additional nonnegative term is safe.
The [generator](build.py) specializes the previous marked-link
argument with this target and checks the two possible comparisons with
six for each component. [Sum.inc](Sum.inc) adds the bonus once per
degree-13 split point. These are ordinary Coq terms checked when the
three modules are generated and compiled.

Write h for the counts of exceptions in degrees 13 through 16. Each
row of the table requires the dot product of h with the four weights
to be at least **20,160 + k x**. All three use upper bounds of 1,260
and zero at degree 15 and 16 respectively, checked across every marking
of the whole link. The low fees are per incidence.

| File | Fee 13 | Fee 14 | Weight 13 | Weight 14 | Weight 15 | Weight 16 | k |
|---|---:|---:|---:|---:|---:|---:|---:|
| [H](H.json) | 324 | 168 | 3372 | 2352 | 2100 | 1680 | 408 |
| [I](I.json) | 168 | 168 | 1344 | 2352 | 2100 | 1680 | 252 |
| [J](J.json) | 240 | 240 | 2280 | 3360 | 2100 | 1680 | 840 |

For example, the exceptional histogram (0,0,4,7) gives exactly 20,160
on all three tests. Every matching split histogram with x positive
is impossible. Those with x zero require further work. All 45 previous
exceptional histograms at eleven still occur in the new relaxation.
The improvements here come from retaining their split partners.

## All counts checked together

[AllProfiles.v](AllProfiles.v) enumerates all eight exception counts.
For a fixed count it chooses the first three exceptional counts and the
first two split counts. The total deficit from degree 16 is twelve.
Together with the two group sizes this fixes the last three variables.
The old inequalities and the minimum of eleven yield the full
[prior list](../../results/short-prior.csv). [Short.all_profiles](Short.v)
proves membership of the actual histogram pair in the
[filtered list](../../results/short-remaining.csv) for its exception count.

| Exceptions | Previous | Excluded | Left |
|---:|---:|---:|---:|
| 0–10 | 0 | 0 | 0 |
| 11 | 139 | 18 | 121 |
| 12 | 313 | 32 | 281 |
| 13 | 309 | 5 | 304 |
| 14 | 257 | 0 | 257 |
| 15 | 191 | 0 | 191 |
| 16 | 122 | 0 | 122 |
| 17 | 61 | 0 | 61 |
| 18 | 19 | 0 | 19 |
| **Total** | **1411** | **55** | **1356** |

The [complete ledger](../../results/short-coverage.json) also includes
all earlier exclusions, with 4,529 histogram pairs in all. H, I and J
separately reject 28, 27 and 40 previous pairs. The [55 distinct
exclusions](../../results/short-excluded.csv) include signed margins
for all three. A negative margin violates the corresponding inequality.
None of the survivors is asserted to be realizable.

`Short.short_reduction` proves that `mean42_at69` is equivalent to
excluding every family satisfying `Short.short_frontier`. This preserves
the previous restrictions outside the band. The implication to
`GAtMost 4 68` requires both this exclusion and `IotaAtMost 4 27`.

## Reproduction

From `research/mean42`, run with Python assertions enabled.

```sh
bash check.sh
python3 search/small/coverage_short.py
python3 search/small/review_short.py
python3 search/small/pair_roles.py
```

The full replay checks the [26 statements](../../results/short-assumptions.txt)
and compares all sixteen CSV slices to computed Coq lists, rejecting
one deletion per slice. The independent [literal replay](../../results/short-replay.txt)
uses every original leaf, every binary marking and the local fee tests.
The [ordered completion graphs](Pairs.md) give a separate constraint for
joining links. The component inequalities do not rely on these comparisons.

The optional [discovery run](../../results/short-discovery.txt) uses NumPy
and SciPy. It verifies the saved prices against all 56,360 integer
constraints per schedule and attempts to find them again. The Coq
proofs are independent of the solver.

```sh
OPENBLAS_NUM_THREADS=1 python3 search/small/discover.py --solve
```
