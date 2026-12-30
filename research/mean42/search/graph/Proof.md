# Shared split status forces at least twelve exceptions

Consider a family of 69 distinct four-sets with no three sets forming a sunflower.
Suppose there are 18 support points and all degrees are between 13 and 16.
[Twelve.twelve_exceptions](Twelve.v) requires at least **twelve exceptional
points**, without any hypothesis on the number of meetings. The result
eliminates [all 121 profiles](../../results/graph-excluded.csv) at eleven.
They include 45 distinct exceptional histograms. Every one contains both
degree-15 and degree-16 exceptions. The proof also covers a family in
which an entire row consists of exceptions.

## The information shared by the four links

Fix a row R = {x,y,a,b}. In the completion graph of x,y, consider the
edge from a to b. The other neighbour of a, if present, is exactly the
point replacing b in R. There can be at most one such neighbour. The
[ordered graph theorem](../small/GraphFlags.v) supplies a chart with
a,b at 0,1 in one of 25 types. [MarkedGraph.marked_readback](MarkedGraph.v)
proves that marking the other neighbour via the inverse chart gives
the original replacement's split status. It proves both orientations
with the same chart. A missing replacement has status false. The
separate presence flag distinguishes it from an exceptional replacement.

Each of the three surviving points sees this same replacement in its
link. The new price tables use a single Boolean function on the
replacement masks of the row. Equal masks receive equal values,
including when two positions have the same replacement. The function
is fixed by the actual family. A different assignment at each corner
would invalidate the bound.

For example, take four split points and pair counts (0,0,2,2,1,1)
in order 12,13,14,23,24,34. Only the fourth point has a replacement.
[StampTests](StampTests.v) checks the two possible sums, −2,335 and
−1,370. Taking the first corner from the first assignment and the rest
from the second gives +3, violating the row bound. The independent
[exhaustive replay](../../results/graph-literal.txt) finds 6,168
unmarked configurations with this problem for the first schedule.

The Coq argument works directly with the named replacement in the
original family. It uses the part of the graph that carries this
shared status. It does not assume that a row satisfying a local
graph test extends to a full family. The [integer model](README.md)
enforces the complete labelled graphs separately.

## Two exact certificates

Write e for the number of exceptions, h for their histogram in order
13,14,15,16, and s for the support size. Let u be the unit of a table.
A split point of degree d has two intersecting components. A component
of size j receives at least u(j − 7) − 6. Thus the split point receives
at least u(d − 14) − 12. An exceptional point pays an incidence fee
at degree 13 or 14. At 15 or 16 the entire link has a joint cap with
the same marking throughout the star.

| Table | u | Fee at 13 | Fee at 14 | Cap at 15 | Cap at 16 |
|---|---:|---:|---:|---:|---:|
| [Stamp](stamp.json) | 1092 | 265 | 168 | 1266 | 168 |
| [LowMark](low.json) | 1200 | 200 | 200 | 1211 | 0 |

For each degree i add the total cap to u(i − 14) − 12 to obtain its
weight. Sum the payments over the rows. Each sum is nonpositive, so
the weighted histogram is at least u(4|F| − 14s) − 12s. This calculation
holds on arbitrary support in the degree band. In the first table the
largest weight is 2,346. Dividing the resulting inequality by six gives
[Twelve.graph_budget](Twelve.v)

    728 |F| − 2550 s ≤ 391 e.

At 69 rows and 18 points the left side is 4,332. Eleven exceptions
allow at most 4,301. Before division the gap is 186. Using actual
degree counts increases the shortfall to between 198 and 246 over
the 121 profiles. When the support size is unrestricted, the earlier
band reduction and this inequality give [Twelve.mean_with_eleven](Twelve.v).
The ordered meeting count, including the diagonal, is at most 42·69
for at most eleven exceptions in the band.

The two histogram inequalities at 69 rows and 18 points are

    2341 h13 + 2340 h14 + 2346 h15 + 2340 h16 ≥ 25992
    1388 h13 + 2788 h14 + 2399 h15 + 2388 h16 ≥ 28584.

The [second inequality](MoreMarks.v) also excludes all 121 cases at
eleven. Beyond those, it removes [106 further profiles](../../results/graph-low-excluded.csv).
The [ledger](../../results/graph-counts.txt) counts assignments of the
18 names to the eight classes. A single assignment may have many
possible choices of rows, or none.

| Exceptions | Before | Removed | Left |
|---:|---:|---:|---:|
| 11 | 121 | 121 | 0 |
| 12 | 281 | 97 | 184 |
| 13 | 304 | 9 | 295 |
| 14 | 257 | 0 | 257 |
| 15 | 191 | 0 | 191 |
| 16 | 122 | 0 | 122 |
| 17 | 61 | 0 | 61 |
| 18 | 19 | 0 | 19 |
| Total | 1356 | 227 | 1129 |

[MoreMarks.marked_profiles](MoreMarks.v) proves membership in the
[remaining list](../../results/graph-remaining.csv) under the stated
hypotheses. No survivor is known from this test to be realizable.
The unrestricted obligation is precisely absence of a family satisfying
`MoreMarks.marked_frontier`, by `MoreMarks.marked_reduction`.
This includes the earlier restrictions outside the degree band.
The implication to `GAtMost 4 68` still requires `IotaAtMost 4 27`.

## How to reproduce the proof

Run the following from research/mean42. Only the optional optimization
and labelled solver runs require packages beyond the proof toolchain
and Python standard library.

```sh
bash check.sh
python3 search/graph/coverage_graph.py
python3 search/graph/literal.py
python3 search/graph/literal.py --low
python3 search/graph/spectra.py
OPENBLAS_NUM_THREADS=1 python3 search/graph/discovery.py --solve
```

[stamps.py](stamps.py) expands the two saved tables into Coq modules
using the earlier marked-link proof as a template. [MaskMark.v](MaskMark.v)
transports replacement marks along the chart bijection. [Reach.v](Reach.v)
restricts only the check of ordering invariance for high exceptional
fees to the vertices of the two ordered triples and their replacements.
The cap still ranges over all binary markings on the representative.
The [build driver](check_graph.py) checks the full dependency inventory,
the statements, the exact CSV slices and deletion controls. The
[second literal replay](../../results/graph-low-literal.txt) uses all
562 and 51 original leaves, including isomorphic copies.

The [optional search](discovery.py) works with signed contributions.
Each of the three slots records its pair count, neighbour class, the
first occurrence of its replacement label (zero if absent) and the
replacement's split bit. Split slots use the three classes split,
exceptional of degree 16 and other exceptional. High exceptional
slots only distinguish split from exceptional. The first objective
minimizes the largest loss. The second prices the histogram (3,0,3,6).
After continuous optimization, scale and round the signed entries
down, then recompute the required component offset and whole-link
caps in integers. The [reconstruction](../../results/graph-discovery.txt)
checks 89,432 inequalities per saved vector. Solvers can return
different optimal vectors. The proof checks the saved integers
independently of either objective.

## Next finite case

At twelve exceptions the 184 remaining rows of the CSV represent 55
exceptional histograms. The smallest margin on the second test occurs
at twelve degree-16 exceptions and six degree-14 split points. It is
12·2388 − 28584 = 72. One way to exploit that small margin is to
enumerate the marked split components and row configurations that
lose at most 72 in this table. Any larger loss at one component or
one row already exceeds the entire budget. For the remaining choices,
require a single assignment of the six split names to all the shared
completion graphs, including the zero pairs. Extending this test to
each histogram with its own margin would retain the mixed cases.
