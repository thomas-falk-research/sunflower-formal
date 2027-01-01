# A 133-class necessary condition at 77 rows

[Count77.classify77](Count77.v) assumes a sunflower-free family of 77
distinct four-sets **and a partition into five nonempty cyclic groups
with each neighboring union intersecting**. Its ordered size vector
must be in `profiles77`, and the least code over rotations and
reflections must be in `codes77`. Coq checks lengths 1,250 and 133 in
[counts77](Count77.v). These lists describe necessary conditions. No
surviving size vector is asserted to be realizable.

The partition itself remains open at 77. The unconditional upper bound
is [77](Bound77.md). The separate [Wagner obstruction](Wagner77.md)
excludes complete blow-ups even in the absence of a five-group partition.

## A reverse estimate for one diagonal

Take three groups P,A,B with P+A and A+B intersecting. A B-row costs
one unit for each P-row it meets. Suppose each B-row costs at most k
and every P-row meets at most l rows of B. Write p,b for the sizes.
[Reverse77.reverse_upper77](Reverse77.v) says that if

    k ≥ 0,   p ≥ 11 + k,   p > 3k,   b ≥ 11 + 2l,   b > 4l,

each A-row uses at most two points from the support of B.

Apply [two_way_upper](TwoWay.v) backwards. Each A-row r uses at most
two points from the support of P. Neither of those points can occur
in a B-row. If a B-row contained one, remove all P-rows it meets. At
least eleven remain, and r can meet them through at most one point.
This contradicts [touch_twice](PathProjection.v). Since r needs two
points to meet P, it has at most two left for B.

## Charging several thresholds at once

An offer from A towards B is a subfamily of at least eleven B-rows
whose support every A-row sees in at most two points. Opposite offers
across the same neighboring pair are impossible by
[clash78](CostPath.v). In the absence of an offer, write c(k) for an
upper bound on the number of B-rows costing at most k. Use the first
applicable line below.

| Test | c(k) |
|---|---:|
| p ≥ 11 + 3k | 10 |
| p ≥ 11 + 2k and p > 4k | max(10, 3l) |
| p ≥ 11 + k and p > 3k | max(10, 10 + 2l, 4l) |
| Otherwise | b |

The first two lines implement the multilevel estimate from the external
review of 344d10e6. The third follows by applying the reverse estimate
to the cheap subfamily. If h bounds every cost then b ≤ c(h). For b ≥ 11
the total number of meetings across the diagonal is at least

    p − 10 + Σ_{0 ≤ k < h} max(0, b − max(11, c(k))).

The first eleven cheapest rows cost at least p − 10 by
[blocked78](CostPath.v). Among the remaining rows, each threshold k
counts one unit for each cost above k. [peel_all77](Reverse77.v)
proves the inequality by removing a most expensive row. The sum
decreases by at most its cost, since higher thresholds already have
c(k) ≥ b. [price_paid77](Reverse77.v) combines both conclusions.

[Five77.sizes77](Five77.v) applies the price in both directions on
all five paths. The degree floor is 27, the neighboring sum cap is 34,
and the directed degree sum is at least 77·29 = 2,233. The last bound
is equivalent to 2,234 by parity. [Count77](Count77.v) enumerates five
neighboring sums from 27 to 34 adding to 154, reconstructs the sizes
and tests the five decisions simultaneously. The digits of each
base-35 code lie between 9 and 23. Taking the least of the ten encodings
identifies exactly the rotations and reflections. The Python replay
also checks each orbit directly, including duplicate detection.

## Numerical checks and priorities

[five77.py](five77.py) compares an independent enumeration with the
[ledger](../../results/disjoint-five77.csv). It sums costs both by
sorted row position and by threshold. The first line below uses the
proved global bounds. Each other line is a sensitivity test with an
**unproved** improvement. All lines assume the partition.

| Maximum meeting count | Mean cap | Intersecting cap | Initial classes | Earlier price | Multilevel | With reverse test |
|---:|---:|---:|---:|---:|---:|---:|
| 50 | 48 | 34 | 252 | 157 | 150 | 133 |
| 50 | 47 | 34 | 252 | 25 | 25 | 25 |
| 50 | 48 | 33 | 109 | 85 | 84 | 79 |
| 49 | 48 | 34 | 154 | 5 | 4 | 2 |
| 49 | 47 | 34 | 154 | 0 | 0 | 0 |

Under the proved global bounds the ordered counts are 2,380, 1,480,
1,415 and 1,250. At a hypothetical meeting cap of 49 the remaining
representatives are (14,15,16,14,18) and (15,15,16,15,16). This gives
a reason to study [the meeting-50 records](Overlap.md). Eliminating
them would also raise the minimum disjoint degree to 28 and restore
the strict corner inequality 14 > 7. The rest of the order-78 argument
would still need verification at the new parameters.

## Frames with missing edges, exploratory calculation

[frame77.py](frame77.py) reproduces the external review's arithmetic
for a maximum-surplus full frame. With 0 ≤ sᵢ ≤ 7 and S = ∑ sᵢ ≤ 15,
the expression 105 + 12S − L from the order-77 version of
[the charge](Wheel78.md) reaches 273. Here L sums sᵢsⱼ over ordered
positions j outside the three consecutive positions centered at i.
Of 438,834 ordered vectors, 362,547 pass the threshold of 155. This is
only an evaluation of that expression.

For the special case in which **every row hits three frame positions**
in the disjointness graph, the eight possible triples give eight
classes. Two classes sharing a hit must have an intersecting union,
by triangle-freeness. Pairs on a Wagner edge may now meet. Each class
has a representative with no such missing edges, namely its frame
position. Indeed, each representative hits an independent triple of
the frame and cannot hit any position sharing a frame neighbor with it
in the triangle-free extension. Its only possible triple is its own
Wagner neighborhood.

For sizes wᵢ and sᵢ equal to the template degree minus 27, the budget
for missing edges is (∑ wᵢsᵢ − 155)/2. Each class has at most
(wᵢ − 1)sᵢ incidences with missing edges. For each of the 192 paths
on class supports, apply the prices to the two diagonals if all four
groups have at least eleven rows. A stricter l is available on a
subfamily of P by keeping only the representative of a class with
sᵢ > l. The no-offer condition on A,B is unaffected by this restriction.
Similarly all classes with sᵢ ≤ k and all representatives are cheap.
When both diagonals are possible, their union must pay at least the
smaller price. When only one is possible it must pay its own price.
Demands on disjoint sets of template edges can be added.

The replay rules out 4,622 of 5,954 template orbits by individual
path costs and 317 more by disjoint demands. It leaves **1,015**
unresolved. The complete-blow-up theorem excludes the zero-missing-edge
realization within each orbit. This calculation is external to Coq.
It omits frames with a row hitting fewer than three positions and
configurations with no such full frame.

## Replay

Run `bash source77.sh` to rebuild from source, check the kernel,
compare assumption reports and run the order-77 tests. Use
`python3 review_five77.py --rebuilt DIR` to compare object hashes on
the pinned toolchain. [PrintProfiles77.v](PrintProfiles77.v) prints the
two lists for exact set comparison by `five77.py --coq FILE`.

* [24 assumption reports](../../results/disjoint-five77-review.txt)
* [Joint import of 228 graph modules](../../results/disjoint-five77-joined.txt.gz)
* [New object hashes](../../results/disjoint-five77-objects.csv)
* [Recursive kernel log](../../results/disjoint-five77-kernel.log.gz)
* [Profiles, frame tests and negative controls](../../results/disjoint-five77-tests.txt)
