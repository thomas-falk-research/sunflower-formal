# A maximum of 49 meetings

[Meeting49.v](Meeting49.v) proves `Meeting49.meeting49 : MeetingBound 4 49`.
For **any** finite family of distinct four-sets with no three-member
sunflower, each member meets at most 49 members, itself included.
Equivalently the disjointness graph on n rows has minimum degree
at least n − 49. At 77 rows this gives 28. At 69 it gives 20.
A [49-row example](Sharp49.md) attains the upper bound and rules out a universal cap of 48.

## Proof

1. The earlier [bound of 50](Graph50.v) leaves only equality to exclude.
   [RootShapes49.v](RootShapes49.v) puts that case into one of 21
   projections up to permuting the root. The [search note](Root49.md)
   describes the finite check and both terminal tests.
2. [RootMap49.v](RootMap49.v) moves the root to 0, 1, 2, 3 by an
   injection with a left inverse. Subsequent changes of labels fix
   every label below the current frontier n. Sorting the known
   exterior points and giving new points consecutive labels from n
   realizes one of the choices made by the search.
3. [RootCell49.v](RootCell49.v) proves that two rows in the same
   pair cell have different intersecting exterior pairs. Disjoint
   pairs would make a sunflower with the root. A third pair cannot
   use their common point by the triple codegree bound. It must join
   the two remaining points. [RootPack49.v](RootPack49.v) handles
   the order of the labels and all three choices of the common point.
4. [RootAdd49.v](RootAdd49.v) shows that no genuine next row can
   trigger either incremental rejection. [RootWalk49.v](RootWalk49.v)
   proves by induction that the successful boolean check contradicts
   the existence of a normalized family with the prescribed counts.
   The invariant keeps actual representatives of every stored row
   and exact counts on all still unused traces.
5. The occupied triple cells are obtained from the actual family.
   Each contains just one row. The sum over all trace sizes gives
   the guard of the search. The theorem follows by taking the branch
   corresponding to that actual subset of occupied cells.
   The same computation as `all_cases49` is repeated as `direct49`
   with its outer quantifier explicit to avoid expensive conversion.

The independent enumerators, mutation tests, and counts of search
paths are diagnostics. The theorem uses neither a Python output nor
an assumption about the structure of the disjointness graph.

## Verification

Run `bash source49.sh` here for a source-only build, recursive kernel
check, all 76 assumption reports, seven negative controls and both
enumerators. The command prints the build path for comparing hashes
with `python3 review_meeting49.py --rebuilt DIR` on the pinned toolchain.

* [50 additional assumption reports](../../results/disjoint-meeting49-review.txt)
* [Joint import of 239 graph modules](../../results/disjoint-meeting49-joined.txt.gz)
* [Six new object hashes](../../results/disjoint-meeting49-objects.csv)
* [Recursive kernel log](../../results/disjoint-meeting49-kernel.log.gz)
* [Three additional negative controls](../../results/disjoint-meeting49-tests.txt)
