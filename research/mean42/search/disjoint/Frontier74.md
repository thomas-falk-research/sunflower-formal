# A forced large meeting at orders 69 through 74

**Subsequent proof.** The [size-dependent bound](Window69.md) excludes
48 and 49 meetings at this order in Coq. The text below describes the
earlier reduction and its external tests.

The unconditional [bound is 74](Bound74.md). If a sunflower-free family of
74 distinct four-sets exists, some member meets **47, 48 or 49** rows,
counting itself. The graph reduction and the [maximum of 49](Meeting49.md)
are Coq theorems. The search below gives candidate exclusions for all three
scores. The transfer from those computations to arbitrary families is open.

## Proved in Coq

Let G join disjoint rows. For an order n between 69 and 74 inclusive,
[Capacity74.sparse_vertex74](Capacity74.v) gives a row with G-degree at
most 27. Its corollary `large_meeting74` gives a row meeting at least n − 27
rows. In particular, the required scores from order 69 through 74 are at
least 42, 43, 44, 45, 46 and 47.

Suppose all degrees were at least 28. In the auxiliary graph H two rows
are adjacent if they have no common G-neighbor. Three pairwise adjacent
rows would require 84 disjoint neighborhood slots. An eight-position
frame would require at least 224 hits but every row hits at most three
positions, giving at most 222. For two induced independent edges of H,
a G-edge between opposite common neighborhoods would produce such a
frame. With these edges excluded the corner union is intersecting, which
contradicts the corner bound. [Band74.v](Band74.v) applies this argument
to force five groups. [Capacity74.v](Capacity74.v) applies the path cost
and capacity bounds at all five rotations. The external count of ordered
profiles with the degree constraints is 0, 1, 15, 70, 210 and 470
respectively, with no survivors. At order 74 lowering the degree floor to
27 leaves six symmetry classes in this relaxation.

The statement of `Capacity74.g4_73_of_cap46` includes the premise

```coq
forall F R, Regular 4 F -> length F = 74%nat ->
  In R F -> (length (Meeting R F) <= 46)%nat
```

Its proof takes a 74-row subfamily. The unrestricted maximum cannot be
lowered this way because [a 49-row example](Sharp49.md) attains 49.

[MissTickets.v](MissTickets.v) provides a second reusable lemma. Suppose V
consists of the rows avoiding a and b, X is a row contained in {a} ∪ S,
and D consists of distinct rows containing b and disjoint from X. Then

    |V| + |D| ≤ 34 + |Meeting S V|.

Indeed every member of V missing S is disjoint from X. Together with D
these are distinct members of the disjoint neighborhood of X, an
intersecting family of size at most 34. With D empty, at most three members
of V meeting S imply |V| ≤ 37. This argument does not require classifying
the other two singleton groups.

## External search at order 74

Take a root R of meeting score m. For each i in R write sᵢ for the count
of rows meeting R just at i and pᵢⱼ for the count meeting it exactly at
i,j. Sort the four indices d,c,a,b by increasing singleton counts, breaking
ties by index. Projecting the root profiles and subtracting all allowed
singleton losses gives the following counts before exterior tests.

| m | Labeled records | Sent to the exterior search | Shapes after dropping triple labels |
| --- | ---: | ---: | ---: |
| 49 | 33,088 | 0 | 0 |
| 48 | 80,895 | 7 | 3 |
| 47 | 176,100 | 172 | 28 |

For the paired test require s_c ≥ 6. Use the pairs of sizes (9,9), (9,10),
(10,10), (8,10) and also (7,10) when L = s_c + s_d + p_cd ≥ 15 and
p_cd > 0. Exactly L rows of V meet R. The remaining 74 − m are disjoint
from R. Thus |V| = 74 − m + L.

Remove a or b from its singleton rows to get two families of triples A
and B. Let S be their joint support. Any trace T on S of a row of V with
T ∩ X = T ∩ Y = X ∩ Y for some X in A, Y in B would give a sunflower.
For the surviving traces use containment covers, charging each nonempty
ticket the cap for its size (20, 6, 2, 1) minus the rows already using it
in A and B. The four tests are as follows.

* **All traces.** The total cost is strictly below 74 − m + L.
* **At most three labels.** The cost is strictly below L. Every member of
  V meeting R has at most three positions in S.
* **At most two labels.** No such trace survives and p_cd > 0. A row
  meeting R at c,d would need one of these traces.
* **Empty trace allowed.** All nonempty possibilities together cost at
  most three. The lemma above gives |V| ≤ 37, below 74 − m + L in these
  cases. The checker also compares the older transversal bound.

The [earlier check](Pair49.md) supplies 9,216 placements. For the two
additional size pairs there are 9,960 placements on at most 13 labels.
The all, short, two-label and empty-allowed tests respectively account for
9,599, 258, 96 and 7 of the new placements. The second implementation
generates the relabelings by adjacent transpositions and looks for a
forbidden pair for each uncovered trace.

For the other 179 records, forget triple-cell labels and enumerate all
choices again. The program stores 1,741 bases with a cover contradicting
the smallest singleton count. The replay makes 1,521,296 attempted
one-row insertions and finds the same 296 signatures summed over the 31
shapes. A signature records, for each exterior label, its multiset of root
cells. Before identifying states, the checker reconstructs the full row
set from these multisets. For each saved cover it tries every exterior
triple on the used labels and three fresh ones.

**Remaining proof obligations.** Formalize the score split through 47,
the enlarged placement test including seven- and eight-triple types, and
the exterior cases. Prove that actual groups can be named simultaneously
in the enlarged domain, then transfer each cover and the two-label
obstruction to the original rows. A successful external replay alone
does not supply the premise of `g4_73_of_cap46`.

## Reproduction

Run `bash source_frontier74.sh` from this directory with Coq 8.18.0,
OCaml 4.14.1 and Python 3.12. The script builds the required sources,
runs recursive checks, compares assumptions, runs mutation tests and
regenerates the [external certificate](../../results/disjoint-frontier74.json.gz)
in memory. [PrintPair47.v](PrintPair47.v) prints the input data for
[check_frontier74.py](check_frontier74.py). The independent parser checks
the 72 catalogue entries, processes 21,022 inputs and compares the
projected exceptional records and all thresholds with the certificate.
The [test log](../../results/disjoint-frontier74-tests.txt) distinguishes
the ordered counts from symmetry classes.

| Coq module | Assumptions | Recursive check | Object hashes | Mutation tests |
| --- | --- | --- | --- | --- |
| Capacity74 | [26 closed](../../results/disjoint-band74-review.txt) | [415 libraries](../../results/disjoint-band74-kernel.log.gz) | [200 project modules](../../results/disjoint-band74-objects.csv) | [5 rejected](../../results/disjoint-band74-tests.txt) |
| MissTickets | [4 closed](../../results/disjoint-miss34-review.txt) | [382 libraries](../../results/disjoint-miss34-kernel.log.gz) | [167 project modules](../../results/disjoint-miss34-objects.csv) | [2 rejected](../../results/disjoint-miss34-tests.txt) |

The closures overlap. The [joint import](../../results/disjoint-frontier74-joined.txt.gz)
checks compatibility with the previous results. Run
`python3 review_frontier74.py --rebuilt DIR` on the printed build directory
to check the archived digests against the new objects.
