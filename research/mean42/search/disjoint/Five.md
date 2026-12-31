# Five cycle choices at order 69

[Five69](Five69.v) proves the following statements in Coq.

```coq
Theorem exclude11113 F : Regular 4 F -> length F=69 ->
 oriented F [1;1;1;1;3] -> cycle_in earlier11113 F.

Theorem five69 F : Regular 4 F -> length F=69 ->
 five_types F /\ forall r,In r F -> 19<=num r F<=34.

Theorem refine_five F : Regular 4 F -> length F=69 ->
 cycle_in earlier11113 F \/ final12122 F.
```

A regular family consists of distinct four-sets with no three forming a sunflower, including one with empty core. Consecutive widths count intersections in cyclic order. Nonconsecutive seeds are disjoint. The five choices are 11111, 11112, 11122, 11212 and 12122 up to rotation and reversal. Every member of the family misses at most two seeds and has two to four points in their union.

Here earlier11113 lists the first four choices. If none occurs, any 11113 cycle would force one by the first theorem. A remaining 12122 cycle therefore satisfies all five absence conditions in [the trace cut proof](TraceCuts.md). The predicate final12122 includes a numbering of the twelve visible points and requires every projected row to be a seed or one of the 559 surviving preimages. [Oriented](Oriented.v) handles the ten orientations, [Anchor11113](Anchor11113.v) and [Anchor12122](Anchor12122.v) supply these numberings from the actual cycles. The results concern existence of suitable cycles. A 11113 cycle could coexist with another choice.

## The 11113 proof

Start with the 53 certified exclusions and seeds 0456, 0178, 129A, 23BC, 3456 in hexadecimal notation. Require absence of the four earlier types. [Search11113](Search11113.v) first tests the following traces, all disjoint from the first two seeds, in this order.

| Trace | Integer price checks on the presence branch |
| --- | ---: |
| 23 | 11 |
| 39B | 22 |
| 3AB | 21 |
| 39C | 11 |
| 3AC | 10 |
| 239A | 11 |

The final absence branch uses one more price. The proof checks 87 prices in total. At a branch on t there are two possibilities.

* If an actual row realizes t, expose all its unseen points by extending the numbering. Its exact four-set becomes a planted member. Further tests charge occurrences on those newly named points, and allow every possible new overlap.
* Once this possibility has been contradicted, add t to the forbidden list with the **current prefix length**. Every further numbering agrees on that prefix. A hit on an earlier exclusion may have additional points beyond it.

[BranchPrice](BranchPrice.v) proves simultaneous correctness of this recursion for every regular family with the stated numbering and exclusions. Every leaf uses [the integer price rule](Six.md). A row falling short of the price must form a sunflower with two planted rows, witness an earlier cycle with four planted rows, or match a previously justified exclusion on its prefix. The summed lower cost then exceeds the available upper bound. No trace needs to be assumed present and no symmetry of the ambient family is assumed.

The largest leaf has eight planted rows and the largest prefix has sixteen labels. [Independent replay](verify_branch.py) checks 136,731 projections with multiplicity across the 87 leaves, including 1,099 uses of prefix exclusions. [Coq controls](tree_controls.py) test the prefix length, unauthorized early use of a cut and removal of the parent table. [The data](../../results/disjoint-branch11113.json) encode each split by its positive child, followed by the next split on the negative branch.

## Remaining target

The theorem via_five implies `GAtMost 4 68` given a contradiction for all regular families of 69 rows satisfying five_types and the degree interval. That contradiction remains open. The subsequent [four-row proof](Three.md) reduces the list to three. [The global tests](Global.md) include every previous six-way branch, including 11113.

Run `bash research/mean42/search/disjoint/fresh.sh` from the repository root for the clean Coq and certificate replay. The price discovery commands are optional. From this directory run `python3 find_trace_prices.py /tmp/trace-search` and compare both JSON files with the copies under ../../results. The generator uses the discovery order of the original 53 and 3 cuts. For the tree it tries omitting the full set of traces missing the first two seeds and restoring one trace at a time while a strict price remains. A successful optimizer run alone has no proof status.

## Evidence

The [case ledger](../../results/disjoint-five-cases.csv) separates the Coq conclusions from the two bounded solver runs and the four-row prices. Blank cells denote cases outside the four-row experiment. The [build report](../../results/disjoint-five-build.log) records the staged clean build, with [object digests](../../results/disjoint-five-objects.csv), [assumptions](../../results/disjoint-five-review.txt) and [tests](../../results/disjoint-five-tests.txt). The [main kernel log](../../results/disjoint-five-kernel.log.gz) covers 128 roots including Five69. The [other kernel log](../../results/disjoint-five-pair-kernel.log.gz) covers TriadExterior and FourExtras.
