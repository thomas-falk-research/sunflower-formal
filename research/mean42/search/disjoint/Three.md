# Three cycle choices at 69 rows

[Three69.v](Three69.v) proves

```coq
Theorem three_choices F : Regular 4 F -> length F=69 -> cycle_in three_reps F.

Theorem three69 F : Regular 4 F -> length F=69 ->
 three_types F /\ forall r,In r F -> 19<=num r F<=34.
```

In a hypothetical family of 69 distinct four-sets without a three-sunflower, there is a pentagon of type **11111, 11112 or 11212**. The digits are consecutive intersection sizes in intersection order, up to rotation and reversal. Nonconsecutive pairs are disjoint. Each row misses at most two seeds and has between two and four points in the seed union. Disjoint degrees are between 19 and 34.

The statement via_three gives `GAtMost 4 68` if one can contradict the remaining three choices under these hypotheses. The unrestricted upper bound remains open. There is no assumption of a mean meeting bound.

[Selected69](Selected69.v) numbers the three alternatives. See the [simultaneous triangle bounds](Triangles.md) and [common-neighbor search](Heavy.md) for subsequent restrictions.

## From actual families to a checked enumeration

[Quad.md](Quad.md) describes the general rules. [QuadRows](QuadRows.v) selects four actual extra rows missing AB, BC or CD. Each has at most one point outside the seed union. Coq numbers the union of the exterior points and takes four different entries in the full list of eligible rows. The check is over every four-subset, including those using fewer than four exterior points.

| Type | Extra traces | Full rows on four new labels | Four-subsets | Rejected by sunflower | Rejected by earlier cycle | Matched to an excluded planting |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 11122 | 28 | 34 | 46,376 | 26,828 | 16,768 | 2,780 |
| 12122 | 28 | 46 | 163,185 | 90,527 | 47,704 | 24,954 |

The counts by reason describe the hints emitted by [emit_quad.py](emit_quad.py). [QuadMatch](QuadMatch.v) checks one suggestion per four-subset in the order of choose_rows. A hint identifies two planted rows and a third, an ordered pentagon, or an index and a permutation. Eight hints are packed in a word. Every requested rejection is tested on the actual list. A missing word with groups left to check fails. The proof checks the label permutation and membership of every image, including the five seeds. It needs no group order, orbit size or symmetry of the hypothetical family.

## Elimination rounds

[QuadPrice](QuadPrice.v) proves the integer price inequality, with the same caps and planted bonuses as [the earlier rule](Six.md). The prefix is fixed while all subsets of newly numbered labels of permissible size are appended. The checker accounts for every planted member too. A deficient payment requires a forbidden triple, an earlier cycle or a checked use of an earlier result. In the last case expose the remaining points of the proposed member. A permutation must embed a previously excluded planting in this enlarged planting. This implements the four-subset consistency test directly. No circular reference within a round is available.

| Type | Representatives | Initial price exclusions | First consistency round | Second consistency round | Remaining after these rounds |
| --- | ---: | ---: | ---: | ---: | ---: |
| 11122 | 207 | 185 | 19 | 0 | 3 |
| 12122 | 1,007 | 984 | 22 | 1 | 0 |

[Rounds11122](Rounds11122.v) closes the last three by 20, 6 and 8 additional trace exclusions followed by three final prices. [Rounds12122](Rounds12122.v) ends at the second consistency round. In total 241 and 1,007 price records are checked. The proofs compare the lists of resulting plantings to the coverage catalogs by exact equality. [Bundles.md](Bundles.md) describes the original search and separate numerical replay.

[Kill11122](Kill11122.v) uses the absence of 11111, 11112 and 11212 to contradict the numbered 11122 case. [Five69](Five69.v) then leaves one of those three or a numbered 12122 case already excluding the five earlier choices. The latter is impossible by denied12122. These arguments reduce the list of choices. A 11122 or 12122 cycle coexisting with one of the three choices is not ruled out.

## Additional counting constraint

Let x_i count the extra rows missing the two endpoints of edge i, and let z count rows meeting every seed. These five classes of extras are disjoint. Write d_i for the disjoint degree of seed i. [HeavyPair](HeavyPair.v) proves

```
sum x_i >= sum d_i + z - 74 >= 21.
```

A row misses at most two seeds. If two, they are consecutive. Start by allowing one miss per row and subtract the z rows with none. At most five second misses come from the seeds themselves. This proves the inequality since each d_i is at least 19. One adjacent pair must therefore have at least five common extras. This constraint holds for every pentagon.

## Replay

Run `bash research/mean42/search/disjoint/fresh.sh` from the repository root. From this directory `python3 emit_quad.py` regenerates the Coq text in memory and requires exact agreement. `python3 bundle_check.py` uses a separate enumeration and verifies integer arithmetic. [quad_controls.py](quad_controls.py) tests the Coq rules on an invalid permutation, an empty table of fees, a missing prior round, missing coverage and a wrong representative.

The [build log](../../results/disjoint-three-build.log) describes the staged verification, the [object list](../../results/disjoint-three-objects.csv) records the exact digests, and the [kernel log](../../results/disjoint-three-kernel.log.gz) records the 43 incremental module checks. See also the [new assumptions audit](../../results/disjoint-three-review.txt) and [tests](../../results/disjoint-three-tests.txt).
