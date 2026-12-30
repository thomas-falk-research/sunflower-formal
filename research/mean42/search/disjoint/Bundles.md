# Four extra rows at once

This is a computational reduction with independently replayable integer prices. The lower bound on the number of rows needed is proved in Coq. Coverage by the specific labelled configurations and the subsequent deletion rounds remain to be formalized. [Five69](Five.md) gives the current kernel-checked boundary.

## Four common neighbors

Let A,B,C,D,E be an induced cycle in intersection order. Call a row outside these five a common extra if it misses both members of AB, BC or CD. In the disjointness graph it is a common neighbor of the pair. The [four_extras](FourExtras.v) theorem assumes regularity, 69 rows, a circuit and disjoint degree at least 19 at each row. The last assumption is supplied by [floor19](Graph50.v).

Count misses among the first four seeds. The total is at least 76. A row misses at most two, and any two it misses are consecutive, since otherwise three rows would be disjoint. Only A,D,E among the seeds can miss two of the first four. Thus the total is at most 69 + 3 + the number of common extras. At least four different extras are necessary. This argument works in each rotation.

## Choices and coverage

Use the [same order](Joint.md) as in the trace experiments. A test on 11122 assumes absence of 11111, 11112, 11212. A test on 12122 assumes absence of these and also 11113 and 11122. These conditions suffice for all earlier-cycle rejections used here. No assumption about cycles of larger total width is needed. For 12122 the domain includes the three [certified trace cuts](TraceCuts.md).

| Type | Seeds | Extra traces missing AB, BC, CD | Labelled four-row configurations | Representatives |
| --- | --- | --- | ---: | ---: |
| 11122 | 0567 0189 12AB 234C 3456 | 7, 14, 7 | 2,780 | 207 |
| 12122 | 0678 0129 123A 345B 4567 | 7, 14, 7 | 24,954 | 1,007 |

Point strings use hexadecimal. The three classes are disjoint because no row misses three seeds. All 28 traces in either case have width three or four. Four additional point names suffice to lift any four of them. The [generator](find_bundles.py) introduces new labels on first use and orders the visible traces. The [independent checker](bundle_check.py) instead creates all full rows on the four additional labels and tries every unordered set of four distinct rows. It tests sunflower and earlier-cycle constraints on the nine planted rows. It checks the actions of point permutations within equal seed-incidence classes, including the four exterior labels, and the reversal ABCDE to DCBAE. It exhausts the resulting labelled domain by the supplied representatives. This is a symmetry of the problem instance. No symmetry of a solution is required.

## Prices and consistency across different groups of four

Apply the [integer price tests](Six.md) to each nine-row planting. In the data, T denotes containment of a specified subset, M a meeting with a planted member, X an exact cell. Each record has an integer scale, total net of planted bonuses, weighted charges and a bonus list. The checker recomputes the net total, requires it to be strictly below 69 times the scale and verifies coverage of each possible member, including all seeds and extras. It enumerates a preimage on the original union and every compatible subset of the newly visible points. A shortfall requires a forbidden sunflower or earlier cycle, or a justified prior exclusion.

The next observation makes the first price round much stronger. For a proposed fifth common extra U together with an active group of four, **every** four-subset of these five rows must be active. When U still has a private point, it can be represented by the first fresh label. The replay checks the label range and keeps all previously exposed points fixed. In one round every deletion uses only the survivors at the start of the round. The check removes the entire batch after verifying all its prices.

| Type | Initial prices below 69 | After initial round | After first consistency round | After second consistency round |
| --- | ---: | ---: | ---: | ---: |
| 11122 | 185 | 22 | 3 | 3 |
| 12122 | 984 | 23 | 1 | 0 |

Counts in the last three columns are remaining representatives. The 11122 calculation stops iterating once the round would make no change. Its three survivors are fully visible. In each case no fifth common extra survives the consistency test. A final sequence assumes another trace, exposes its missing labels, and uses a price to eliminate that trace. The following table lists the zero-based record IDs and the prices after these deletions.

| ID | Four additional rows | Trace cuts | Final price including all planted rows |
| ---: | --- | ---: | ---: |
| 59 | 3457 3567 456C 457C | 20 | 274/4 |
| 88 | 3457 5678 356C 357C | 6 | 137/2 |
| 127 | 3457 356C 347C 357C | 8 | 136/2 |

The combined check has 1,248 price records and 851,042 projection tests with multiplicity. It leaves zero representatives in both selected cases. This supports concentrating the next searches on 11111, 11112 and 11212. It supplies no unconditional 68 and no Coq reduction to three. A remaining proof obligation is to take any four actual common extras, obtain a covered labelled group, and justify the use of every price and every four-subset lookup in Coq. The restriction to a selected cycle is essential.

## Reproduction

Run `python3 bundle_check.py` from this directory. It reads the two disjoint-bundles JSON archives and disjoint-bundle-steps under [results](../../results/). Its controls remove a representative, duplicate a representative, alter a net total and remove a charge list. All final checks use integer arithmetic. Optional discovery with `python3 find_bundles.py /tmp/four-search` uses SciPy HiGHS. Compare the resulting files against the archived inputs. The generator order and the particular dual returned by an optimizer can vary by version.
