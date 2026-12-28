# Seven exceptional links are necessary in the 18-point band

**Theorem.** Let F be a sunflower-free family of 69 distinct four-sets on exactly 18 support points. If every point has degree 13 through 16, **at least seven points have exceptional links**. This holds for every meeting count. The proof starts from the original family definitions. See [Seven.at_least_seven](proof/Seven.v).

The [incoming branch tip](https://github.com/thomas-falk-research/sunflower-formal/commit/929d633f6a38355751238bdf774f47eb51b15558) already excluded four and five. [Named.md](Named.md) describes that argument, the original integer model and the historical failures. The new exclusion of six has three parts. A shared pair cut bounds the exceptional degree deficit by two. Three sets of integer prices force all six exceptional degrees to be 16. Finally, the four links at each row must agree on which replacement points are exceptional. That agreement gives a contradiction with a margin of 96.

## Scope and notation

A sunflower here is a triple of distinct rows with equal pairwise intersections, including the empty core. Write n for the size of the union, d(x) for the point degree and M for the number of ordered meeting pairs including the diagonal. The link at x consists of the triples remaining after deleting x from its rows. It is exceptional if two disjoint triples both meet a third triple there. Equivalently `splitb F x = false` by [SplitLinks.obstruction](proof/SplitLinks.v). All other support points are called split.

| Symbol | Meaning |
|---|---|
| e, D | number of exceptional points and sum of their degrees |
| h, δ | number of exceptional points of degree 13 and total exceptional deficit 16e − D |
| A | number of rows all four of whose points are exceptional |
| saturated | every exceptional point has degree 16 |

The general bounds below require `Regular 4 F` and `in_band F`. The last one also requires saturation. They do not require a fixed support size or row count.

* [FaceBound.face_bound](proof/FaceBound.v) gives **240 |F| − 840 n + 36 A ≤ 69 D − 840 e + 25 h**.
* [PeakBound.peak_bound](proof/PeakBound.v) gives **600 (4 |F| − 14 n) + 304 A ≤ Σ exceptional loss(d)** for each of the three price lists below.
* [Seven.saturated_bound](proof/Seven.v) gives **1000 (4 |F| − 14 n) + 496 A ≤ 3984 e** when saturated.

At length 69 the following are consequences of [Seven.v](proof/Seven.v). No separately assumed enumerations of exceptional links enter these statements.

```coq
at_least_seven F : Regular 4 F -> length F = 69%nat -> in_band F ->
  mass (points F) = 18 -> 7 <= mass (exceptions F).

mean_with_six F : Regular 4 F -> length F = 69%nat -> in_band F ->
  mass (exceptions F) <= 6 -> total_meetings F <= 42 * mass F.

seven_reduction : mean42_at69 <-> forall F, ~ seven_frontier F.

conditional_seven68 : IotaAtMost 4 27 ->
  (forall F, ~ seven_frontier F) -> GAtMost 4 68.
```

The mean corollary has **no support-size premise**. [Band.band_obstruction](proof/Band.v) would force a violation to have support 18. The unrestricted mean theorem and `IotaAtMost 4 27` are both open here. No unconditional upper bound of 68 follows.

## From named rows to a common pair cut

Fix R = {a,b,c,d}. Let p(i,j) count rows meeting R in exactly {i,j}. Each p is between 0 and 3 by [Frame.pair_cap](proof/Frame.v). Let z(i) be the unique outside replacement for i keeping the other three points, or absent if there is none. Nonzero codes in the row test record equality of present replacements. A fresh z(i) is present and unequal to all the other labels. The code 0 denotes absence, independently of the natural numbers used as actual point names.

Write k(i) for the size of the meeting neighbourhood of R without i in the i-link, including the triple itself. Write s(i) for the number of disjoint triples. Then

```text
k(i) = 1 + Σ_{j≠i} p(i,j) + #{j≠i with z(j) present}
s(i) = d(i) − k(i).
```

For a split y and a replacement z(d) = q, every row in the {y,d} cell contains q. In the y-link the replacement and that row both meet the image of R, so must meet one another. The shared point can only be q. If two split positions have distinct present replacements their common cell has size at most one, since both outside points would be forced.

Now suppose a,b,c are split and q exists. In **all three cells together**, delete d and q. Every remaining edge crosses the cut between R and its complement. They form a sunflower-free graph because they are a pair link of a subfamily. Such a bipartite graph has at most four edges. Indeed each vertex has degree at most two. The edges missing any one edge are intersecting, and an intersecting bipartite subgraph has at most two edges. At most three edges touch the chosen edge. Five edges would force every used vertex to have degree two, impossible since degrees on either side sum to five. Thus

```text
p(a,d) + p(b,d) + p(c,d) ≤ 4.
```

[CrossBudget.bipartite_four](proof/CrossBudget.v) and [SharedCut.shared_cut](proof/SharedCut.v) prove both steps, including disjointness of the three cells. The test uses the identity of the replacement across links. The [graph controls](results/cut-controls.txt) compare graph traversal with direct enumeration of bipartitions on all 121,884 labelled five-edge graphs on 5 through 8 vertices. The four-cycle passes. A triangle plus a two-edge path passes, while a five-edge path fails despite the same q = 5 and the same six named endpoint multiplicities (2,2,2,2,1,1). The cut alone accepts some other invalid graphs, so sunflower separation is retained.

## The degree restrictions at six exceptions

The common accounting method sums one signed price per incidence, first by point, then by row. A split link separates into two intersecting blocks with disjoint supports. The [72-entry catalogue](proof/TripleCensus.v) is used **only for intersecting subfamilies**. A split incidence price reads its three counts, flags of the other row points and equality pattern of the visible replacements. The fresh option can lower a block price only if all relevant singleton cells at split neighbours admit a common exterior point avoiding the visible replacements. See [ExteriorPay.shared_exterior](proof/ExteriorPay.v) and [the original construction](Named.md). A row test instead knows the true freshness of the fourth label.

### Bound the total deficit

[FacePrice](proof/FacePrice.v) and [FaceRows](proof/FaceRows.v) give a lower bound 240(b − 7) on a split block of b triples, and an upper bound zero on each row. Each exceptional incidence pays −36 except for an additional −20 at k = 5. A full row therefore costs at most −144. An exceptional point has s ≤ 8, so k = 5 requires d = 13 and s = 8. Every other such triple must meet this one. Indeed a disjoint triple can miss at most the five triples outside the intersecting eight. This bounds the additional debits at that point by 5 · 20.

[FaceDebit.exclusive_charges](proof/FaceDebit.v) proves the cap and rules out the earlier tetrahedral surcharge at such a point. Two related results are [FacePacking.four_bounded_faces](proof/FacePacking.v), at most four distinct tetrahedron faces with all three vertex degrees at most five in a regular triple family of size at least nine, and [FacePeak.eight_no_tetra](proof/FacePeak.v), no tetrahedron if a regular triple family of size at least 13 has a triple with exactly eight misses. The latter uses a checked catalogue test that each triple of the eight misses shares two vertices with another. The narrow debit cap suffices for the numerical inequality.

Comparing the bounds on the same sum and dividing by four gives `face_bound`. At 69 rows and n = 18 this says

```text
1440 + 69 δ + 36 A ≤ 264 e + 25 h,     3 h ≤ δ.
```

For e = 6, [six_degrees](proof/FaceBound.v) concludes D ≥ 94, h = 0 and 2δ + A ≤ 4. The [independent tests](results/face-checks.txt) find 77 failed row inequalities without the shared cut and 322 without the k = 5 premium.

### Force saturation

If exceptional i and split j have different present replacements with p(i,j) > 1, then s(i) ≤ 7. Otherwise its meeting neighbourhood is intersecting by the eight-miss lemma `cross_inter`, forcing the same endpoint rule as at a split point. Set k′ = k − 1 if there is any such failure at i and k′ = k otherwise. We always have d − 8 ≤ k′. This is the argument of [PeakRows.local_consistent and peak_incidence](proof/PeakRows.v).

The block target becomes 600(b − 7) with a shift added for b ≤ 6 and subtracted for b ≥ 10. If either block needs the subtraction, the other has size at most six since d ≤ 16. Each price list uses a nonincreasing debit. The row test may use the smaller debit at k′, while the actual exceptional account pays the negative debit at d − 8. This gives the loss 600(d − 14) + d · debit(d − 8).

| List | Shift | Debit at 5, 6, 7, ≥8 | Loss at degrees 13, 14, 15, 16 |
|---|---:|---|---|
| Low | 240 | 360, 150, 150, 78 | 4080, 2100, 2850, 2448 |
| Middle | 240 | 600, 300, 96, 78 | 7200, 4200, 2040, 2448 |
| Top | 294 | 600, 360, 300, 76 | 7200, 5040, 5100, 2416 |

The left side of `peak_bound` is 14,400 + 304 A. One degree 14 gives 14,340 on the right using Low. One or two degrees 15 give 14,280 or 13,872 using Middle. Six degrees 16 give 14,496 using Top, so A = 0. These are all possibilities by the deficit cap. [PeakBound.six_rigid](proof/PeakBound.v) proves the pointwise saturation and the empty list of full rows. See [integer replay and ablations](results/peak-checks.txt).

## The last 96 units

Mark each replacement z(i) if present and itself an exceptional point. In the i-link, the visible flag is the OR of the marks at the **other three positions**. [SignalBook.warned_tr](proof/SignalBook.v) transports the flags through catalogue relabeling, including the exterior points. Only five of the 566 positional keys need a nonzero change Δ when the flag is true. The same change applies to both freshness choices.

Across a row, no marks activate no changes, a single mark activates all except its own, and two or more activate all. Use Δ = 0 at exceptional positions. The largest possible extra cost, even allowing arbitrary marks, is

```text
max(0, Σ Δ + max(0, −Δa, −Δb, −Δc, −Δd)).
```

[SignalRows.worst_ok](proof/SignalRows.v) proves this upper bound. For example, take three split positions first, z = (0,1,2,0) and p = (2,2,2,0,2,2) in order ab, ac, ad, bc, bd, cd. The changes are (24,−24,−24,0). The common flags cost at most zero. Choosing the four flags independently would allow 24.

[SignalCheck](proof/SignalCheck.v) checks the integer [tables](proof/SignalRates.v) on painted blocks and normalized row data. Each block costs at least 1000(b − 7) with shift 520 as above. A saturated exception pays −124 per incidence. Every row costs at most zero, and a full row costs −496. [SignalRows.signal_row](proof/SignalRows.v) proves the row bound for actual families, where k′ ≥ 8 and the shared cut holds. The 12,000 allowances for a failed guard in the finite test vanish there. Unlisted split signatures default to −12,000. Transfer to a real split block uses the catalogue proof.

Comparing the star and row sums yields `saturated_bound`, since each saturated exception loses 2 · 1000 + 16 · 124 = 3984. At six exceptions it would imply **24,000 + 496 A ≤ 23,904**. This contradicts A ≥ 0. At seven saturated exceptions the same inequality leaves A ≤ 7.

The [literal replay](search/seven/replay.py) tests 5,785 painted blocks and 707,648 row profiles passing the initial guards, including all five split counts. It uses all 52 normalized replacement words and 4,096 count tuples, and enumerates all 16 flag assignments with caching. [Ablations](results/seven-checks.txt) give 15 failed row tests with independent signals, 120 without the shared cut and 232 without the failed-edge adjustment. Removing the correction breaks 13 block tests. Allowing the fresh price everywhere breaks 1,914. A one-unit alteration to a tight block is detected. These are failures of inequalities on local inputs.
