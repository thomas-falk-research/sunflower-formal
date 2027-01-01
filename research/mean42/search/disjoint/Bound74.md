# A three-petal sunflower among 75 distinct four-sets

[SeventyFour.v](SeventyFour.v) gives the following unconditional Coq theorems.

```coq
Theorem g4_74 : GAtMost 4 74.
Theorem upper_bound_4_3_75 : UpperBound 4 3 75.
```

Thus a family of distinct four-element sets with no three-petal sunflower
has at most 74 members. A sunflower with empty core counts. There is no
restriction on the size of the ground set. The proof uses neither the target
mean of 42 nor an intersecting bound of 27. Both remain open in this project,
as does the target of 68. This result concerns rank four and three petals.

## Excluding 48 meetings in a large family

Count the member R itself among the members meeting R. The
[previous bound](Bound75.md) rules out 49 meetings at every order at
least 75. To exclude 48, order the four points of R and form the four
singleton groups of triples as in [Pair49.md](Pair49.md). Each group
comes from rows meeting R in precisely the corresponding point.

The independent [replay](g74.py) gives the following counts at score 48,
before imposing the compatibility of the actual exterior labels. The two
selected points are a and b. The last column counts rows meeting R but
avoiding a and b. If c and d are the remaining points, this count is
the sum of the two singleton sizes at c and d and the number of rows
meeting R exactly in the pair {c,d}.

| Selected sizes | Labeled ordinary records | Minimum remaining meetings |
| --- | ---: | ---: |
| 9, 9 | 851 | 15 |
| 9, 10 | 12,250 | 14 |
| 10, 10 | 67,715 | 13 |

Exactly 79 of 80,895 records need the other test in this replay.
Three of the 67,718 records with selected sizes 10, 10 have only five
rows in each other singleton group. The other exceptions are 72 with
sizes 8, 10 and four with sizes 6, 10.

* [TopPair48.v](TopPair48.v) and [Search48.v](Search48.v) prove the
  disjunction from the original family. The 79 exceptional records give
  14 shapes after reordering and freeing the triple labels. The proof
  checks every compatible exterior extension of the rows meeting R at
  least twice, allowing fresh points at each step. None supports enough
  rows in the first singleton group. Two independent enumerations compare
  65 bundled bases with 63,392 one-row search leaves via 29 distinct
  signatures **summed over the shapes**. The search orders retain
  different amounts of symmetry.
* [Link48.v](Link48.v) checks the short-trace covers again at the lower
  thresholds. Of the 9,216 placements in the external replay, short
  covers cost at most 13 and 11 for sizes (9,9) and (9,10) respectively.
  No short cover is needed for (10,10). For the other tests at least
  27 rows miss R and at least 27 + 13 = 40 avoid both selected points.
  The full covers cost at most 39 and the rare-trace argument bounds the
  number missing R by 25.
* [At75.cap47_at75](At75.v) follows by the simultaneous label transport
  from the previous proof. The bound of 47 here is a **maximum** restricted
  to order at least 75. The unrestricted [average bound](Average47.md)
  and the [example attaining 49](Sharp49.md) are consistent with it.

## The one missing incidence

Suppose now there are exactly 75 rows. Let G be their disjointness graph,
which is triangle-free, and put an edge in H between rows with no common
G-neighbor. G is contained in H. Every G-degree is at least 28.
[Floor75.v](Floor75.v) shows that H is triangle-free, and that any two
rows with a common G-neighbor have at least 3 × 28 − 75 = 9 of them.

The [graph reduction](Groups75.v) either gives a partition into five
groups or leads to an eight-position frame in H. Its cyclic positions
have edges between consecutive and opposite positions. The completion
argument uses two opposite common neighborhoods, each of size at least
nine. If no disjoint edge joins them, their contribution to the deficit
would already exceed one.

Here is the detailed argument for a completed frame. Write a hit for
a G-edge from a row to a frame position, and use indices modulo eight.
A row's hit positions form an independent subset of the frame. The
maximum is three, and every independent triple has the form

    Nᵢ = {i−1, i+1, i+4}.

There are at least 8 × 28 = 224 hits and at most 3 × 75 = 225.
The possible difference of one is essential. Assuming all rows have
three hits at this point would leave a gap.

1. **Exchanging positions.** A row v joined in H to all positions
   of Nᵢ can replace position i. For any r joined to v in H, every
   common G-neighbor of r and i loses a hit in the replacement.
   There can be at most one such loss. A nonempty common neighborhood
   would have size at least nine. Thus r is joined to i in H.
2. **Every row has three H-neighbors on the frame.** For each i the
   number of rows whose G-hits are Nᵢ is at most ten. To see this,
   give each row the number of its hits in {i−1,i,i+1} minus one plus
   its hit deficit from three. This is nonnegative and equals one for
   rows of type i. Its sum is 150 minus the five other G-degrees,
   hence at most 10. Each G-neighbor of r with three hits can be
   charged to an H-neighbor i of r by step 1. Two H-neighbors could
   account for at most 20 + 1 rows, short of 28. Triangle-freeness
   gives the reverse bound. [Exchange75.v](Exchange75.v) proves both steps.
3. **Every required frame edge is a G-edge.** The frame positions
   themselves can hit only their three displayed neighbors. A missing
   edge would leave two distinct positions short, exceeding the budget.
   Replacing one position as above proves that all three H-hits of any
   row are G-hits. [Edges75.v](Edges75.v) proves this without assuming
   the frame is induced.
4. **Recovering the classes.** [Cells75.v](Cells75.v) groups rows by
   their hit triples. Exchanging one position preserves its H-neighborhood
   in both directions. Applying step 3 in the new frame gives all G-edges
   between consecutive and opposite classes. The relevant triples of
   other classes are intersecting since their rows share a G-neighbor.
   With all rows now hitting exactly three times, class i has size

       d(i−1) + d(i) + d(i+1) − 75,

   where d denotes the G-degree of the frame position. All classes have
   at least nine rows. One position must have degree 29, so its class has
   at least ten. The rotated size vector is (10,10,9,9,9,9,9,10).
5. **Incompatible common points.** The class of size at least ten and
   either class at distance two have combined size at least 19.
   [WRing.edge_bond77](WRing.v) forces a common point on each of the two
   pairs. The two outer classes have disjoint supports, so the central
   class would share two different points. At most six rows can contain
   any fixed pair. [Saturate75.no_full75](Saturate75.v) finishes this case.

The remaining five-group case fails the [path price and capacity
test](Prices75.v). The independent enumeration rejects all 826 ordered
profiles, or 92 classes under rotation and reflection. The proof takes a
75-row subfamily to handle every larger order.

## Verification

Run `bash source74.sh` here for a source-only build through SeventyFour,
recursive kernel checking, assumption comparisons, independent replays and
mutation tests. With Coq 8.18.0 and OCaml 4.14.1, run
`python3 review_g74.py --rebuilt DIR` on the printed directory to compare
all project sources and object digests. Running without `--rebuilt`
checks archived evidence and source inventories.

| Evidence | Scope |
| --- | --- |
| [Recursive kernel check](../../results/disjoint-g74-kernel.log.gz) | 471 libraries, including 215 Coq libraries |
| [Object hashes](../../results/disjoint-g74-objects.csv) | 256 project modules in the dependency closure |
| [Assumptions](../../results/disjoint-g74-review.txt) | All 79 new lemmas and theorems closed |
| [Joint imports](../../results/disjoint-g74-joined.txt.gz) | 284 graph modules, 1,123 declarations checked, 19 assumption reports |
| [Replays and controls](../../results/disjoint-g74-tests.txt) | 72 decoded types, 13,224 inputs, all 14 exceptional shapes, all 9,216 placements and eight rejected changes |

The wider joint import is a compatibility check. Only the recursive
dependency closure is required by the theorem. All finite searches used
as premises are proved sound and checked inside Coq. The external counts
in this note describe independent tests.
