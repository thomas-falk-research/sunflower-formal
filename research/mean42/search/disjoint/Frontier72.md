# Order 72 with the correct outside count

**Later reduction.** [Intersecting four-point tickets](Score72.md) exclude score 47 at order 72. The [unconditional bound of 71](Bound71.md) excludes score 46 by a different reduction.

**Later local proof.** [Three small configurations](Local46.md) suffice for every case that required assigning labels to the base in the experiment below. Coq checks the local bounds. The coverage calculation is still external.

[ThresholdNine.large_meeting72](ThresholdNine.v) forces at least one
score of 46 or more at order 72. [Cap69.cap47_at69](Cap69.v) rules out
every score above 47 at this order. The external search below tests both
remaining scores. It also reruns 48 and 49 as cross-checks.

The [order-73 experiment](Frontier73.md) has the same score floor.
However a root of score m has 72 − m outside rows here. Reusing the
larger demand 73 − m would discard possibilities without justification.
The [generator](frontier72.py) uses the order-independent pair table
from order 73 and recomputes the demands, exterior rows and placements.

| Score | Labeled records | After pair tests | Shapes |
| ---: | ---: | ---: | ---: |
| 49 | 33,088 | 0 | 0 |
| 48 | 80,895 | 4 | 1 |
| 47 | 176,100 | 119 | 16 |
| 46 | 350,235 | 1,097 | 80 |

After relabeling the root and freeing the triple labels there are 97
shapes. At order 73 the corresponding counts were 743 labeled records
and 64 shapes, compared with 1,220 and 97 here.

The generator tried 75,395,244 individual additions. The separate
[replay](check_frontier72.py) enumerated 51,303 bundled bases. Both
produced 16,839 signatures summed over the shapes. Of these, 16,834
have a cover of insufficient capacity for a single group. The other
five occur at score 46. Write the pair counts in order 01,02,03,12,13,23.

| Singleton counts | Pair counts | Positions tested together | Surviving placements before checking shared labels |
| --- | --- | --- | ---: |
| 6,6,7,10 | 3,3,2,3,2,2 | 2 and 3 | 1 |
| 7,7,7,9 | 2,3,2,3,2,2 | 0 and 3 | 9 |
| 7,7,7,9 | 3,3,2,3,2,2 | 0 and 3 | 9 |
| 7,7,8,9 | 0,2,2,2,2,2 | 0 and 3 | 9 |
| 7,7,8,9 | 0,3,3,3,3,0 | 0 and 3 | 3 |

All 31 placements fail when the two groups must use the same exterior
labels as the base. The replay checks all 12,147 pair orbits covering
430,399 raw overlaps, compares the catalogue and 31,532 inputs with a
[Coq printout](PrintPair46.v), constructs candidate rows as sets, checks
every recorded cover and runs both positive and corrupted controls.
The 75,395,244 figure records the generator's work. The replay compares
signatures and uses a different construction order.

**Proof boundary.** This leaves no computational survivor. Coq uses a separate coverage proof for the [bound of 71](Bound71.md). The signature totals here describe the external search.

For reproduction use the directory printed by
`bash source_window69.sh` as BUILD. From this directory run

```sh
graph=research/mean42/search/disjoint
(cd "$BUILD" && coqc -Q coq Sunflower -Q research/mean42/proof '' -Q "$graph" '' "$graph/PrintPair46.v" > exact46.log)
python3 check_frontier72.py --coq "$BUILD/exact46.log"
```

To regenerate the [compressed records](../../results/disjoint-frontier72.json.gz),
run `python3 frontier72.py --emit` before replaying. See the
[recorded checks](../../results/disjoint-frontier72-tests.txt).
