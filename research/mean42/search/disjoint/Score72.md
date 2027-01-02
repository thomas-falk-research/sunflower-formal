# A 72-row counterexample must have maximum meeting count 46

[Score72.v](Score72.v) excludes a row meeting 47 rows at order 72.
Combining that exclusion with [Window69](Window69.md) gives
`cap46_at72` and `exact46_at72`. Every row would have at least 26
disjoint neighbors and some row would have exactly 26. The
[unconditional bound](Bound72.md) remains 72.

## Intersecting tickets

The [earlier proof](Bound73.md) supplies 3,926 orbit representatives,
with simultaneous coordinates for the two singleton groups. For each
representative the original plan covers the allowed traces by tickets.
An actual row pays for a ticket by containing all its points. The
price bounds how many rows can do this, after subtracting known uses.

[IntersectTickets.v](IntersectTickets.v) uses the fact that a four-point
ticket contained in a four-set specifies the whole row. All coordinates
are outside the root. Thus every row using such a ticket misses the
root. Two such rows cannot be disjoint, as they and the root would form
a sunflower with empty core. Injectivity of the coordinates transfers
the resulting intersection back to the masks.

If no four-point ticket is used, keep only the shorter tickets.
Otherwise choose any used four-point ticket and discard all four-point
tickets disjoint from it. The proof tests every possible choice.
For instance, for catalogue indices 60 and 71 with overlap
`[5,7,7,7,7,7]` the price drops from 41 to at most 37. At least 40
rows need coverage.

## Accounting for the changed demand

The root has 25 disjoint neighbors. The [two-demand lemma](PairGoal47.v)
still applies at this order. With singleton sizes summing to 17, the
full demand is at least 40 and the complementary meeting demand is at
least 15, including a row meeting the complementary pair. With sum 18
the respective demands are 39 and 14.

* Of the original plans, 14 full covers meet or exceed the new price
  threshold. Starting from the [order-73 revision](Exact46.md) gives
  the reviewer's count of ten.
* [Reprice72.v](Reprice72.v) starts directly from the original plans.
  Seven of the 14 pass after the intersection test. Five use the
  three-point trace bound and two use the two-point bound.
* The [independent replay](check_score72.py) checks all 748,839 traces
  of the original 3,926 plans and retests the replacement covers.
  [Detailed counts](../../results/disjoint-score72-counts.txt).

Run `bash source_score72.sh` to check the [recursive bound](Bound72.md)
and this extension. The [incremental kernel check](../../results/disjoint-score72-kernel.log.gz)
loads 494 libraries from the bound at identical paths and checks
[three additional modules](../../results/disjoint-score72-objects.csv).
[Eleven closed statements](../../results/disjoint-score72-review.txt)
and [six rejected changes](../../results/disjoint-score72-tests.txt)
complete the record. Excluding score 46 at this order remains open.
