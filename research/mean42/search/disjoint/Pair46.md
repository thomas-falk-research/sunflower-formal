# Two-group tests for score 46 at order 72

Let R meet 46 rows, including itself. Choose points a and b of R
with singleton group sizes x ≤ y. For the other two points c and d
write L for their two singleton counts plus the number of rows
meeting R in exactly the pair {c,d}. Then L + 26 rows avoid a and b.

The following sufficient conditions for a contradiction have been
proved in Coq. The orders, root score and pair demands are hypotheses.

| x, y | Minimum L | Minimum count on {c,d} | Proof |
|---|---:|---:|---|
| 7, 9 | 15 | 1 | [seven_nine46](SevenNine.v) |
| 7, 10 or 8, 9 | 14 | 1 | [strong_pair46](StrongPair46.v) |
| 8, 10 or 9, 9 | 13 | 0 | [strong_pair46](StrongPair46.v) |
| 9, 10 | 12 | 0 | [strong_pair46](StrongPair46.v) |

## Two ways to rule out simultaneous charges

A four-point ticket specifies a whole row outside R. The [score-47
proof](Score72.md) used this observation to discard tickets disjoint
from one used ticket. [MatchedTickets.v](MatchedTickets.v) groups
consecutive tickets into pairs. When two four-point tickets in a
pair are disjoint, keeping the greater of their two prices suffices.
This saves a unit on each such pair. The [new data](TicketData46.v)
supply 59 additional representatives for sizes 9 and 10, and
24 replacements at prior overlaps. [Reprice46.v](Reprice46.v)
checks each replacement directly on the same overlap.

[ClashSound.v](ClashSound.v) also permits a pair when the two distinct
four-point tickets and a known singleton row have identical pairwise
intersections. In this case the singleton row supplies the third petal.
The proof reconstructs the actual row from its exterior triple, checks
the three rows are distinct and transfers all three intersections into
the shared coordinates. [ClashData.v](ClashData.v) contains all 8,144
overlap representatives for the size-seven and size-nine groups.

## Verification

The [independent replay](check_pair46.py) checks complete orbit
coverage and all traces for the chosen plans. It reports 286,150
overlaps in the first table and 130,922 in the second. In the second
table 29 plans need a discount, with 24 using a third row in the
given ordering. This counts the plans used in this proof. It makes
no optimality assertion.

Run `bash source_pair46.sh` with Coq 8.18.0. The [kernel check](../../results/disjoint-pair46-kernel.log.gz)
uses the same 497 inherited libraries as the score-47 proof and checks
[eight new modules](../../results/disjoint-pair46-objects.csv).
[37 closed statements](../../results/disjoint-pair46-review.txt) ·
[Eight original compilations and six mutations](../../results/disjoint-pair46-tests.txt) ·
[Replay totals](../../results/disjoint-pair46-counts.txt).
