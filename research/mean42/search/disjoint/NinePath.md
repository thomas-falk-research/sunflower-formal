# A four-group obstruction using nine middle rows

The [bound of 78](Bound78.md) is independent of this continuation.
Its 78-vertex graph example has a path with sizes (16,16,16,15) and
diagonal meeting counts (12,0). [NinePath.no_16_16_16_15](NinePath.v)
rules this out for actual four-sets. The following stronger inequality
holds with arbitrary support.

## Statement and proof

Suppose P,A,B,Q are four groups such that each neighboring union is
intersecting, four-uniform, distinct and free of three-petal sunflowers.
Let M(X,Y) count meeting pairs across X,Y. If the sizes are at least
(13,15,16,11), [path20_26](NinePath.v) proves

    M(P,B) ≥ |P| + |B| − 19   or   M(A,Q) ≥ |A| + |Q| − 25.

Suppose both fail. Prune A to 15 rows and retain at least 11 in Q
disjoint from them. At most |P|+|B|−20 meetings cross P,B.

* At least 15 rows of B meet at most one row of P. Otherwise remove two
  rows meeting at least two each and prune B further to eleven. There
  are at most |P|−11 remaining meetings with P, so eleven P-rows
  avoid B. The [all-eleven cut](Eleven.md) is violated.
* Independently prune B to seven rows L with at most |P|−13 meetings
  with P. Of the 15 low-meeting rows at least eight are outside L.
  Split eight such rows into four pairs. Each pair with L makes a
  nine-row selection disjoint from at least eleven P-rows. Only the P
  choices can depend on the pair. The A- and Q-rows are fixed.
* Count incidences of A-rows with selections whose supports they meet
  in at least two points. Per selection the count is at most eleven.
  With twelve such rows, both sides use exactly two shared points, by
  the two-hit argument on the two clean ends. The middle sum would be
  at least 12+9 = 21, violating the shared support cap.
* Each A-row is counted at least three times. If it fails twice, the
  two singleton traces have a common point because the A-row meets L.
  Their union gives a singleton trace on eleven rows, impossible.
  This requires at least 45 incidences against a capacity of 44.

## Conditional experiments at 78 rows

A five-group partition is proved for a hypothetical counterexample of
order 79. No such theorem at order 78 is assumed in the unconditional
bound. Here we **impose** five groups to measure the remaining obstruction.
The degree floor d is 28 from meeting50. Floors 29 and 30 are sensitivity
tests. For group sizes p, potential degrees D and missing counts m as in
[Bound78](Bound78.md), impose

    ∑p = 78,    d ≤ Dᵢ ≤ 34,
    mᵢ + mᵢ₋₂ ≤ pᵢ(Dᵢ−d),    2340 + 2∑m ≤ ∑pᵢDᵢ.

[ninepath.py](ninepath.py) applies the cuts to all full group paths
in both orientations. It starts with path11, then adds use79, then
path20_26. The first search branches on a side of each disjunction.
It drops coordinatewise larger vectors with identical obligations left,
since every future cut can be met by increasing coordinates as needed.
The second search tests a Cartesian product of all threshold values.
Rounding a coordinate down to the preceding threshold preserves its
comparisons and cannot increase the required degree budget. The two
sets of minimal vectors must agree in every case.

| Degree floor | Ordered sizes before cuts | After path11 | After use79 | After path20_26 | Last step raises the minimum |
|---:|---:|---:|---:|---:|---:|
|28|1420|1280|1280|1280|525|
|29|735|410|410|410|350|
|30|185|5|5|5|5|

[The CSV](../../results/disjoint-ninepath.csv) gives one row per rotation
and reflection class and the orbit size. Each stage entry is the least
total missing count or −1 for no feasible vector. The last column gives
one minimizing vector in the final stage. The counts are exact for these
inequalities. Feasibility says nothing by itself about realizability.

For the example above, altering just one or two more edges by deletion
does not evade all these inequalities. In the five allowed bipartite
graphs the unique distribution of three extra deletions that does so is
(1,0,1,1,0). Deleting matchings of sizes (13,0,12,12,0) gives an
explicit graph meeting the tests. The script also constructs a graph
with minimum degree 30 on groups (14,17,15,15,17). Both are controls for
the limits of these tests. Each has directed degree sum 2358. The [row-level obstruction](SparsePath.md) rules out both matching patterns for four-sets.

## Verification

The directory-local Coq build and the separate source-only build produced
identical assumption reports for these [12 declarations](../../results/disjoint-ninepath-review.txt)
and the preceding [71](../../results/disjoint-g79-review.txt). The
[combined imports](../../results/disjoint-ninepath-joined.txt.gz) check
615 declarations under all 207 graph modules, then check assumptions for
the two final bounds and path20_26. [Controls](../../results/disjoint-ninepath-tests.txt)
include compiling the original proof and confirming three changes cause
arithmetic proof failures. These mutations test the argument. Their
rejection does not establish that every threshold is optimal.

The clean tree started from an archive of 23caf1c2 with new mathematical
sources added. It used coq_makefile and make -j3 from the repository root
with repository-relative paths. No prior compiled objects were copied.
The final modules were compiled incrementally in that tree. Coq records
source paths in some objects. For example, Frame embeds ./Frame.v in the
directory-local build and ./research/mean42/proof/Frame.v in the root
build. All 187 sources for SeventyEight matched. 73 of those objects
were identical across the two path conventions. The [separate inventory](../../results/disjoint-ninepath-clean-objects.csv)
records the root build through NinePath.

The [second SeventyEight run](../../results/disjoint-g79-clean-kernel.log.gz)
covered 402 libraries, including 187 project modules. The [NinePath run](../../results/disjoint-ninepath-kernel.log.gz)
covered 403 libraries, including 188 project modules. Each used recursive
coqchk with bytecode compilation enabled. The latter is the strengthened
13-row version. The source-only compilation and tests were run in stages.
[source78.sh](source78.sh) collects the steps in one replay from a clean
source directory. It uses Coq 8.18.0 and Python 3.12.14 here.

    bash research/mean42/search/disjoint/source78.sh

For the archived evidence only run `python3 review_ninepath.py` in this
directory. The previous bound can be audited with `python3 review_g79.py`.
