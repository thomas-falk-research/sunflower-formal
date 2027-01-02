# A three-petal sunflower among 74 distinct four-sets

[SeventyThree.v](SeventyThree.v) proves both statements in Coq.

```coq
Theorem g4_73 : GAtMost 4 73.
Theorem upper_bound_4_3_74 : UpperBound 4 3 74.
```

The bound applies to arbitrary finite families of distinct four-element sets. The points are named by natural numbers, with no limit on the number of names. Three disjoint sets count as a sunflower. The [joint audit](AuditBound73.v) prints both definitions, the set-based distinctness and common-core conditions, and the final statements. Neither an intersecting bound of 27 nor a mean meeting bound of 42 is assumed. This improves the [previous upper bound](Bound74.md) by one. It leaves the target of 68 and the general sunflower conjecture unresolved.

## From the graph to two counts

Take 74 rows of any proposed counterexample. For a member R, its score is the number of members meeting R, including R itself. The disjointness graph forces a member of score at least 47. [Cap69](Cap69.v) excludes higher scores, so [Window69](Window69.v) forces equality. There are 27 rows disjoint from R.

A singleton group at a point consists of the rows whose intersection with R is exactly that point. Deleting the point gives exterior triples. Order the four points of R and write s for their four group sizes and p for the six pair counts in order 01, 02, 03, 12, 13, 23. The [first reduction](Shapes47.md) leaves 123 shapes of (s, p). The following split exhausts the list.

* For six shapes the second largest singleton group has size six. [Six47.v](Six47.v) checks all possible choices of occupied triple cells consistent with the total 47. [RootSearch49](RootSearch49.v) adds rows with old or fresh labels. The proof in [RootWalk49](RootWalk49.v) guarantees that an actual family has a path in this search. The [independent replay](check_g73.py) tries 286,441 one-row additions, reconstructs the same 198 signatures as the grouped enumeration, and checks a cover at point zero for each. Four of the six shapes have no surviving signature.
* For the other 117, [PairGoal47.v](PairGoal47.v) extracts the following demands. Name the two large singleton points a, b in increasing order of group size x, y. Let c, d be the other two. Write t for the cd pair count and L for the sum of the singleton counts at c and d plus t. The family V avoiding both a and b consists exactly of the 27 rows disjoint from R and these L additional rows.

| x, y | Shapes | Minimum L | Minimum t | Minimum size of V |
|---|---:|---:|---:|---:|
| 7, 10 | 10 | 15 | 1 | 42 |
| 8, 9 | 11 | 15 | 1 | 42 |
| 8, 10 | 89 | 14 | 0 | 41 |
| 9, 9 | 7 | 14 | 0 | 41 |

## Shared names and the four types of covers

[TwoGroups73.v](TwoGroups73.v) applies the proved triple catalogue to both groups. The first support has six or seven points. The second has six. Their intersection can be an arbitrary partial identification. [SharedNames73.v](SharedNames73.v) derives it from the actual point names. [OrbitSound73.v](OrbitSound73.v) and [LiftOrbit73.v](LiftOrbit73.v) check the permutations and coverage. [Representation73.v](Representation73.v) constructs a single injection from the union of the two labelled supports into the original ground set. In particular, the 13 coordinates in [PairOrbit73.v](PairOrbit73.v) constrain only these two supports.

Project a row W in V onto this union, obtaining a trace w. If exterior triples A and B from the two groups satisfy

```
A ∩ w = B ∩ w = A ∩ B
```

then W and the two original singleton rows form a sunflower. Every actual trace avoids this equality. For each remaining trace in the range of a plan, the certificate supplies a nonempty subset T of the trace. The maximum number of rows through T for sizes 1, 2, 3 and 4 is respectively 20, 6, 2 and 1. Subtract the two groups' known uses of T, truncating at zero. Summing over the supplied subsets bounds the number of eligible rows. [MaskTransfer73.v](MaskTransfer73.v) and [MapTickets73.v](MapTickets73.v) prove this for rows carrying any additional exterior names.

| Plan | Eligible traces | Contradiction proved by [ApplyPlan73.v](ApplyPlan73.v) | Plans |
|---|---|---|---:|
| All73 | All sizes through four | Price below the required size of V | 3,866 |
| Short73 | Size at most three | All L rows meeting R qualify, and the price is below L | 31 |
| Rare73 | Nonempty | Price at most three. A singleton witness has at most 34 disjoint neighbors, so V has size at most 37 | 20 |
| Tiny73 | Size at most two | The cd rows qualify. Their price is zero although at least one is required | 9 |

[OrbitData73.v](OrbitData73.v) contains 30 checked Boolean identities for 15 pairs of catalogue types. Their 3,926 representatives cover 272,823 partial identifications. [SeventyThree.exclude74](SeventyThree.v) combines the two branches. The proof of the upper bound takes a 74-row subfamily from any larger counterexample.

## Verification

Run `bash source_g73.sh` here with Coq 8.18.0 for a fresh build from source, recursive kernel check, report comparisons, negative controls and Python replays. The script prints its build directory. For a faster check of the saved reports use `python3 review_g73.py`. Adding `--rebuilt /path/to/build` compares the source bytes and hashes of the compiled objects.

* [Recursive kernel transcript](../../results/disjoint-g73-kernel.log.gz) covers 494 libraries, including [279 project modules](../../results/disjoint-g73-objects.csv).
* [97 assumption queries](../../results/disjoint-g73-review.txt) cover the lemmas and theorems in the 13 modules added after Shapes47. The [joint import](../../results/disjoint-g73-joined.txt.gz) also checks the previous bound. The [compiler controls](../../results/disjoint-g73-tests.txt) include 15 rejected changes.
* [Demand check](demands47.py) verifies two implementations of the price computation. [Generator](orbit73.py) reads the older external overlap list. Neither Python nor any external search result is a proof premise. [Set-based replay](check_g73.py) reads the actual Coq plans and checks the automorphisms, every partial identification, and all 748,839 relevant traces. See the [count summary](../../results/disjoint-g73-counts.txt) and [replay results](../../results/disjoint-g73-replay.txt).
