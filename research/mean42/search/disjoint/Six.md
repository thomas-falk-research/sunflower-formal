# Six cycle choices at order 69

The formal result in [Six69](Six69.v) is

```coq
Theorem six69 F : Regular 4 F -> length F=69 ->
 six_types F /\ forall r,In r F -> 19<=num r F<=34.

Theorem via_six :
 (forall F,Regular 4 F -> length F=69 -> six_types F ->
   (forall r,In r F -> 19<=num r F<=34) -> False) -> GAtMost 4 68.
```

Here [six_types](SixChoice.v) asserts existence of a cycle ABCDE in intersection order. Consecutive rows meet, nonconsecutive rows are disjoint, and up to rotation and reflection the consecutive widths give one of

    11111   11112   11113   11122   11212   12122

Every member of F misses at most two seeds and has between two and four points in their union. Regularity means distinct four-sets with no three forming a sunflower, including one with empty core. There is no hypothesis on support size, point degrees or the mean. The universal implication inside via_six is still open.

## Why another cycle is forced in the 11222 case

Start with [the seven-choice theorem](Seven.md). Assume none of the six choices occurs, and take a cycle of type 11222. The following coordinates are forced up to relabeling.

    A = {0,6,7,8}     B = {0,1,9,10}     C = {1,2,3,11}
    D = {2,3,4,5}     E = {4,5,6,7}

[BlocksSix](BlocksSix.v) splits off the consecutive intersections and the remaining points of each seed. The support-size identity proves that the concatenated labels are distinct. [AnchorSix](AnchorSix.v) plants the five rows using a numbering constructed in [NumberSix](NumberSix.v). This works for arbitrary ground labels and arbitrary list order. No extremal choice of a cycle is needed.

For an arbitrary row R, project onto the numbered points by taking the preimage of R. The cost tests use only points in this projection. A trace below the required cost can be discarded if it forms a sunflower with two planted rows, or if four planted rows and R give one of the six desired cycles. [ProjectSix](ProjectSix.v) and [ScreenSix](ScreenSix.v) justify both alternatives on actual members of F. The cycle tests only need to try a specified list of four-row paths. Each positive test witnesses a real cycle. Missing a path can only weaken the test. [ApplySix](ApplySix.v) covers every projection of size at most four, including empty projections and the planted rows themselves.

### The prices

All prices are counts of rows of the entire family, including seeds. Write M(P) for rows meeting P, T(S) for rows containing S and X(P,S) for rows meeting P exactly in S. Use the following upper bounds, proved and transported in [TicketSix](TicketSix.v) and [PaySix](PaySix.v).

| Count | Upper bound |
| --- | ---: |
| M(P) at a planted row | 50 |
| T(S), for one point | 20 |
| T(S), for a triple | 2 |
| T(S), for four distinct points | 1 |
| X(P,S), for a singleton | 10 |
| X(P,S), for a pair | 3 |

A bonus for P raises the cost required at the planted row P by one. Repeated bonuses are counted with multiplicity. In the table below i ranges over {2,3}, j over {6,7}. Let i′ and j′ be the other choices. U denotes a sixth planted row.

| Stage | Price available | Required cost | Next traces on the initial 12 points |
| --- | ---: | ---: | --- |
| Initial | 208 | 3·69 + 2 = 209 | {i,j} or {i,j,8} |
| U has trace {i,j} | 208 | 3·69 + 2 = 209 | None |
| U has trace {i,j,8} | 274 | 4·69 = 276 | {i,j} for some choices of i,j |

The exact [price lists](TableSix.v) are short.

* Initially use M at A,B,C, point counts at 4,5, triple counts at {0,6,7}, {0,9,10}, {1,2,3}, {1,9,10}, {2,3,11}, {6,7,8}, and X at C for {2,11}, {3,11}. Give B two bonuses.
* For the two-point case use M at A,B,C,U, T at {2,3,11}, {6,7,8}, {i,4,5,11}, {4,5,j,8}, D, E, and a bonus at each of A,C.
* For the three-point case use M at A,B,C,E,U, T at {1,2,3}, {1,9,10}, {2,3,11}, {6,7,8}, {4,5,j′,8}, {1,i′,9,10}, E, and X at A for {0} and at E for {4,5}.

If there were no next trace, summing the checked lower bounds over 69 rows would exceed the price available. A forced trace chooses an actual row U. [NewLabels](NewLabels.v) appends precisely its previously unseen points, keeping every old label fixed. The new tests therefore allow all possible overlaps of further rows with U, including overlaps outside the first twelve labels. [PivotSix](PivotSix.v) pulls the next trace back to the original labels, ruling out two-point traces first and then three-point traces. Finally [SixChoice](SixChoice.v) handles the ten orientations and constructive decidability of the six-choice predicate.

The conclusion concerns the existence of a cycle among the six. A family with another suitable cycle could also contain a 11222 cycle.

## Replay and scope

Run `bash research/mean42/search/disjoint/fresh.sh` from the repository root. The independent ordinary-set calculation in [count_six.py](count_six.py) uses all choices of four planted rows and all cyclic orders. It covers 794 initial projections, four sets of 1,471 two-point extensions and four sets of 1,093 three-point extensions. These 11,050 tests count projections in the nine stages with multiplicity across stages. [six_controls.py](six_controls.py) checks positive statements against three corrupted calculations. The [results](../../results/) with prefix disjoint-six- record the object hashes, tests, closed declarations and recursive kernel check.

The separate [two-row search](Joint.md) motivated these prices. This Coq proof is independent of the numerical optimizer, its ordering rule, and its trace deletions.
