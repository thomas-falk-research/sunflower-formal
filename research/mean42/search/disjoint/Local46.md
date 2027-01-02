# A pair and a triple cover the last exterior cases

The external searches at orders [73](Frontier73.md) and [72](Frontier72.md) originally finished by checking 17 and 31 simultaneous placements respectively. They needed that step for four and five exterior signatures. All nine occurrences have score 46. They can instead be rejected by one local argument with three small configurations. The earlier pair filter still uses shared labels between singleton groups.

## The local bound

Let R be a four-set with a marked point i. Write S for the rows in the family meeting R exactly at i. Suppose every row in S contains the pair P or the triple Q. Both must be sets of the indicated sizes. If two distinct rows outside S already contain P, then

```
|S| ≤ (6 − 2) + 2 = 6.
```

Indeed at most six rows contain a fixed pair, and at most two contain a fixed triple. Overlap of the two charges is harmless. [MixedCover46.mixed_count46](MixedCover46.v) proves this for arbitrary P and Q.

For the applications, name the root points 0, 1, 2, 3, let i be 0, and take P = {0,4} and Q = {0,5,6}. The following rows suffice in the eight-row configuration.

```
0 1 7 8     0 1 7 9     0 1 8 9
0 2 7 8     0 2 7 9     0 2 8 9
0 3 4 5     0 3 4 6
```

The last two rows use P. An additional row in S avoiding P and Q would form a sunflower with two displayed rows. To test that statement it suffices to retain the additional row's trace on the displayed exterior labels. Other points cannot affect any of its intersections with displayed rows. [MixedCover46.local_lift46](MixedCover46.v) proves this projection step for a row with any fresh points. Coq checks all traces of size at most three. The procedure also checks that the two rows using P are distinct up to set equality and are outside S.

[LocalBases46.three_local_caps46](LocalBases46.v) proves the bound for the eight-, five- and six-row configurations listed in that file, under any injective choice of names. The relabelling list fixes only the named points. The rest of the family can use arbitrary natural numbers. Every occurrence in the replay requires seven rows at the marked point.

## Proof boundary

| Order | Signatures after the pair filter | Earlier single-point covers | Additional mixed covers by configuration | Remaining |
|---|---:|---:|---:|---:|
| 73 | 7,238 | 7,234 | 2 + 1 + 1 | 0 |
| 72 | 16,839 | 16,834 | 3 + 1 + 1 | 0 |

The table is an external calculation. [check_local46.py](check_local46.py) reads the three configurations from Coq, compares the catalogue and profile dump, replays the pair filter and the independent exterior enumeration, and constructs all nine embeddings. It checks the covering implication on actual four-sets including up to three fresh names, and rejects all 19 single-row deletions from the displayed configurations for this fixed test. No general minimality is claimed.

The Coq theorems establish the three local bounds whenever the indicated rows occur. A full order-73 exclusion still needs the score-46 profile reduction, the applicable pair capacities, and coverage of all exterior cases connected to arbitrary families. The [unconditional bound](Bound73.md) is 73.

## Verification

Run `bash source_local46.sh` to build from source and replay these checks. This uses the recursive verification of SeventyThree and checks the two added modules separately. All 343 inherited libraries in the incremental transcript were in the recursively checked closure. A [joint assumption report](../../results/disjoint-local46-joined.txt.gz) imports SeventyFour and the 34 modules added from NineContact through LocalBases46, covering 195 declarations. The [review script](review_local46.py) accepts `--rebuilt /path/to/build` to compare objects.

[External replay and point maps](../../results/disjoint-local46-counts.txt) · [Seven closed statements](../../results/disjoint-local46-review.txt) · [Four rejected changes](../../results/disjoint-local46-tests.txt) · [Incremental kernel transcript](../../results/disjoint-local46-kernel.log.gz) · [Object hashes](../../results/disjoint-local46-objects.csv)
