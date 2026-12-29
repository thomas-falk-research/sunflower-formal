# Additional tests at eleven exceptions and above

The [minimum of eleven](../zero/Eleven.v) is independent of the
calculations here. These four price vectors apply the same marked
whole-link proof to the next cases. Each tests a different combination
of exceptional degrees. All vector entries and all tests are integral.

Let F be a regular family of 69 four-sets on 18 support points, with
every degree between 13 and 16. Let h give the four counts of exceptional
points by degree. For each line below take the dot product of h with
the four coefficients. It must be at least the number in the last column.

| Price file | 13 | 14 | 15 | 16 | Minimum |
|---|---:|---:|---:|---:|---:|
| [D](D.json) | 734 | 2140 | 1326 | 2028 | 15408 |
| [E](E.json) | 7106 | 1152 | 9506 | 1156 | 12708 |
| [F](F.json) | 344 | 1030 | 1230 | 1146 | 11268 |
| [G](G.json) | 1263 | 4004 | 6271 | 4030 | 43740 |

For unit u and per-component offset o (nonpositive), the lower bound on
the split component of size k is u(k−7)+o. The four whole-link upper
bounds are denoted by Bᵢ. The coefficient of eᵢ is Bᵢ+u(i−14)+2o.
The threshold is 24u+36o. The [generator](expand.py) applies the same
Coq proof to each of these data sets in its own namespace. An erroneous
constant in the generator must still pass the proofs and computations.

| File | u | o | B₁₃ | B₁₄ | B₁₅ | B₁₆ |
|---|---:|---:|---:|---:|---:|---:|
| D | 1200 | −372 | 2678 | 2884 | 870 | 372 |
| E | 600 | −47 | 7800 | 1246 | 9000 | 50 |
| F | 600 | −87 | 1118 | 1204 | 804 | 120 |
| G | 2400 | −385 | 4433 | 4774 | 4641 | 0 |

## Case accounting

[Filtered11](Filtered11.v) derives the list of 156 inputs at eleven
from incidence counting and the earlier three bounds A through C.
It enumerates the first three exceptional counts and the first two
split counts. The sum of each group and the total deficit of 12 from
degree 16 determine the other three entries. Filtering on D through G
leaves exactly 139 pairs with 45 distinct exceptional histograms.
Both lists are compared in full with the CSV records after sorting the
records lexicographically. The controls remove one entry at a time.

[Further](Further.v) connects the tests to actual families. Under the
hypotheses above and exactly eleven exceptions, every family must have
the following numbers of exceptions by degree.

| Degree | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|
| Necessary range | 0–1 | 0–5 | 1–9 | 1–7 |

The ranges are simultaneous necessary conditions. The
[remaining list](../../results/eleven-remaining.csv) is stronger.
The tests also apply for other numbers of exceptions, without any
assumption about the mean meeting count.

| Exceptions | Previous pairs | Newly excluded | Left |
|---:|---:|---:|---:|
| 0–10 | 0 | 0 | 0 |
| 11 | 156 | 17 | 139 |
| 12 | 317 | 4 | 313 |
| 13 | 310 | 1 | 309 |
| 14 | 257 | 0 | 257 |
| 15 | 191 | 0 | 191 |
| 16 | 122 | 0 | 122 |
| 17 | 61 | 0 | 61 |
| 18 | 19 | 0 | 19 |
| **Total** | **1433** | **22** | **1411** |

The [ledger](../../results/eleven-coverage.json) includes all 4,529
pairs and counts assignments of the eight categories to 18 named points.
The [exclusion list](../../results/eleven-excluded.csv) gives every
newly excluded pair with its four margins. A negative margin violates
the corresponding proved inequality. A nonnegative margin gives no
realizability guarantee.

## Replay and search

Run from `research/mean42` using Python with assertions enabled.

```sh
bash check.sh
python3 search/eleven/cases.py
python3 search/eleven/recheck.py
```

The two Python checks use only the standard library. The second
[replays](../../results/eleven-replay.txt) each price file on every
original link and binary marking, including isomorphic copies. For
each file it also checks the split blocks, row prices, and mutations.

The optional [discovery script](recover.py) requires SciPy and NumPy.
The [additional LP screen](../../results/eleven-screen.txt) examines each of the 56 previous exceptional
histograms at eleven. Its numerical outputs are for discovery only.

```sh
OPENBLAS_NUM_THREADS=1 python3 search/eleven/recover.py --solve
OPENBLAS_NUM_THREADS=1 python3 search/eleven/recover.py --screen
```

The [recorded solve](../../results/eleven-discovery.txt) fixes the
unit, offset, and two low fees, then finds a feasible integer schedule
for each selected group. The degree-15 and degree-16 caps are tightened
to the actual maxima on the representative links after solving. Both
the literal-set replay and the Coq proof check the tightened values.
No solver status is used in either proof.

## Statement checks and spectral tests

[Separate specifications and a spectral calculation](Transfer.md) give
13 public type checks and six negative controls. All five intersection
scores are strictly positive throughout the possible violation range.
These sign tests remove no further pairs.

## Further progress

[Component sizes](../small/README.md) reduce these 1,411 pairs to 1,356,
including 121 at eleven. The [ordered completion graph theorem](../small/Pairs.md)
shows that two more bits suffice in addition to the immediate replacement
data to identify a pair graph with a distinguished ordered edge.

## Remaining question

The next case has seven split points. A useful test is to match the
two-point completion graph of each pair across the two whole-link
representatives that contain it. The [three exact spectra at degree
16](../zero/NamedSixteen.v) give a small starting point. At a pair of
degree-16 exceptions it is necessary to identify the same neighbours,
including all six codegree-four neighbours of each centre, and the same
edges completing the pair. The 121 cases left at eleven include lower exceptional
degrees, so the pair test needs to retain all allowable types at those
endpoints as well. For the unrestricted target, exclusion of
`Short.short_frontier` and `IotaAtMost 4 27` remain separate obligations.
