# Five common extras

[Selected69](Selected69.v) proves in Coq that every putative 69-row family admits the numbering of **11111**, **11112** in the absence of 11111, or **11212** in the absence of both. The [three numbering lemmas](ThreeAnchors.v) use the actual intersection blocks of a circuit. The fixed masks in the search have this numbering. These choices agree with minimum total intersection size and then largest canonical string. In particular 11122 has *lower* priority than 11212 at equal sum. This matters when replacing seeds.

[HeavyPair](HeavyPair.v) forces 21 or more common extras in total over the five adjacent pairs, with at least five on some pair. Below, a group for pair AB consists of extra rows disjoint from both A and B. The five seeds themselves are excluded. The seven local counts and the upper bounds below are **computational results with integer replay**. They have no Coq coverage proof yet.

## All seven edge classes

Number the intersections from 0 in cyclic order. The symmetries displayed in the [ledger](../../results/disjoint-heavy-five.csv) preserve the width string. They act on the seed family by matching intersection blocks and private points of equal size. No invariance of the rest of the family is assumed.

| Type | Edge indices | Traces | Rows on ten exterior labels | Local triples | Local five-subsets |
| --- | --- | ---: | ---: | ---: | ---: |
| 11212 | 0,1 | 21 | 93 | 64,415 | 3,746,679 |
| 11212 | 2,4 | 46 | 181 | 519,112 | 185,863,772 |
| 11212 | 3 | 25 | 177 | 284,054 | 41,015,323 |
| 11112 | 0,3 | 48 | 263 | 933,421 | 290,332,792 |
| 11112 | 1,2 | 46 | 181 | 519,112 | 185,863,772 |
| 11112 | 4 | 89 | 403 | 3,165,784 | 1,870,567,693 |
| 11111 | All | 89 | 403 | 3,165,784 | 1,870,567,693 |

Each line counts one marked pair. Ten exterior labels suffice to name five rows of visible width at least two. [heavy_five.py](heavy_five.py) allows any identifications between rows. Each pair in the group must intersect, since a common missed seed would otherwise give an empty-core sunflower. A pentagon in intersection order has clique number two. Consequently a newly created earlier pentagon needs at most two extras. Testing pairs and triples therefore suffices for these local conditions.

For each sorted multiset of three traces, the program exposes old exterior labels individually and weights the choice of fresh labels by a binomial coefficient. Every extension count depends only on the incidence pattern on the used labels. Multiply by the distinct trace orderings to count ordered triples, then count compatible unordered pairs of completions by bit intersections. Each unordered five-set is counted 5 × 4 × 3 times. Small instances are checked by direct enumeration. **Every local triple has a local five-row extension** in each line. Thus the bare demand for two more rows does not prune any such triple.

## Edge 0 of 11212

Here the visible set has 13 points and all 21 traces have width three or four. Five exterior labels already suffice for five rows. [heavy_check.py](heavy_check.py) enumerates all subsets on these labels by ordinary sets and independently closes each orbit under exterior transpositions and the swap of visible points 2 and 3. The resulting 248,049 labelled groups form 5,559 classes. Relabelling each exterior support on ten labels gives the first line of the table. The [initial prices](../../results/disjoint-heavy11212.json.gz) exclude 3,372 classes by 3,723,997 projection checks.

[descent_check.py](descent_check.py) replays the [subset and price passes](../../results/disjoint-heavy-descent.json.gz). For a group, retain all full visible rows and the **multiset** of blocks of visible triples incident with each used exterior label. This determines the group up to exterior relabelling, since each row uses at most one exterior label. Also allow the visible transposition. Deleting a row may leave a gap in the labels. Only nonempty blocks count.

Start from the 2,187 unpriced five-sets. For each surviving representative of size m, try each visible four-set and every allowed triple with each of m+1 exterior labels. Keep groups for which every deletion is in the preceding catalogue. A real larger group must arise this way by numbering one of its m-subsets first. There is no size-nine group. Descend in the opposite order. A proposed further row missing A and B must give a surviving group one level higher. A deficient projection of width three in this class gets one fresh point before the lookup. All other deficient payments need the ordinary sunflower or earlier-cycle checks of [bundle_check.py](bundle_check.py).

| Size | Subset pass | Strict prices | Left after descent | Left after final prices |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 0 | 0 | 0 | 0 |
| 8 | 7 | 7 | 0 | 0 |
| 7 | 94 | 92 | 2 | 0 |
| 6 | 761 | 694 | 67 | 0 |
| 5 | 2,187 | 1,456 | 731 | 684 |

[pivot_check.py](pivot_check.py) replays the [last prices](../../results/disjoint-heavy-pivots.json.gz) in order 7, 6, 5. When there is no possible larger group, every further row must meet A or B. For each proposed pivot meeting A or B, append its unseen points, check the price on that larger planting with no other pivot exclusions, then use the resulting exclusions in the final price. The two size-seven groups each use eight pivots and both prices give 8063/117 < 69. The 67 size-six groups use 921 pivots in total. The last size-five pass uses only direct prices and eliminates 47 more.

Thus the checked computation bounds each of edges 0 and 1 by five extra rows. Reflection exchanges these edges. At least eleven common extras are needed across edges 2, 3 and 4 together. The 684 classes are possible inputs for further tests. None is asserted to extend to order 69. The other edges and both other cycle types remain open.

## Reproduction

From this directory, with assertions enabled, run

```sh
python3 heavy_five.py > /tmp/disjoint-five.csv
cmp /tmp/disjoint-five.csv ../../results/disjoint-heavy-five.csv
python3 heavy_check.py
python3 descent_check.py
python3 pivot_check.py
```

The independent replay uses the standard library. The discovery programs [find_heavy.py](find_heavy.py), [extend_heavy.py](extend_heavy.py) and [pivot_heavy.py](pivot_heavy.py) each take one output file and use SciPy. They may find different dual witnesses. The latter two read the corresponding earlier archived data. See the [checks](../../results/disjoint-heavy-tests.txt), [assumptions](../../results/disjoint-heavy-review.txt), [object hashes](../../results/disjoint-heavy-objects.csv) and [incremental kernel logs](../../results/disjoint-heavy-kernel.log.gz).
