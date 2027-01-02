# A maximum of 47 meetings at every order from 69 onward

**Later results.** [The bound of 71](Bound71.md) excludes orders 72 and above. [The cap of 46](Cap46.md) removes score 47 at all remaining orders in this table.

[Cap69.cap47_at69](Cap69.v) proves in Coq that for any family of at
least 69 distinct four-sets with no three-petal sunflower, each member
meets at most 47 rows including itself. The hypothesis on family size
matters. The [unrestricted maximum of 49](Sharp49.md) is attained.

[Window69.score_window69](Window69.v) combines this with the
[graph argument](ThresholdNine.md). If a family of the indicated order
exists, its largest meeting count must be in the following range.

| Order | Possible range allowed by these bounds |
| ---: | ---: |
| 69 | 44–47 |
| 70 | 44–47 |
| 71 | 45–47 |
| 72 | 46–47 |
| 73 | 46–47 |
| 74 | 47 |

No entry asserts existence. In particular, `exact47_at74` produces a root
of score 47 under the 74-row hypothesis. The theorems
`g4_73_of_no47` and `g4_68_of_window69` have explicit premises. They ask
respectively for exclusion of 47 at order 74 and of 44 through 47 at
order 69. [The subsequent proof](Bound73.md) closes the order-74 premise and proves the unconditional bound of 73.

[Exact46](Exact46.md) further reduces the order-73 window to the single value 46.

## Two changes to the large-pair argument

Fix a member R with score m equal to 48 or 49. Write sₐ for the number of
members meeting R only at a and p_cd for the number meeting R exactly at
c and d. The earlier [48](Bound74.md) and [49](Bound75.md) proofs reduce
to an ordering a,b,c,d of R with both sₐ and s_b in {9,10}. The exceptions
at 48 are excluded by the same exterior search already proved in Coq.
Put e = 20 − sₐ − s_b. For the rows V avoiding a and b, the count of
members of V meeting R is L = s_c + s_d + p_cd. Those earlier projections
give L ≥ 13 + e + (m − 48), hence |V| = n − m + L ≥ 34 + e.

**Cheaper covers.** Use the simultaneous labeling of the two singleton
groups from [SharedNames49.v](SharedNames49.v). On their joint support S
the placement certificate can cover all of V, just the L members meeting
R, or just the members meeting S. A row meeting R has at most three points
in S. [Reprice49.v](Reprice49.v) replaces three full covers of costs 39,
37 and 35 by short covers of costs 14, 12 and 10. Coq checks each new
cover and all other placements. These are the largest resulting costs.

| Sizes | Representatives | Full cover | Short cover | Nonempty trace cover |
| --- | ---: | ---: | ---: | ---: |
| 9,9 | 411 | 33 | 14 | 2 |
| 9,10 | 59 | 31 | 12 | 1 |
| 10,10 | 18 | 30 | 10 | 0 |

The columns describe alternative tests. The first two costs are strictly
below |V| or L, respectively. In the last case at most e members of V
meet S. An a-singleton X lies in {a} together with S. Every member of V
missing S is therefore disjoint from X. This gives |V| ≤ 34 + e, which
still allows equality.

**An additional disjoint neighbor.** In this equality case |V| ≤ 36.
At most 20 rows contain a, and at most ten meet R just in b. These two
classes and V account for at most 66 rows. Thus some W contains b, avoids
a, and contains at least one more root point. The at most two points of
W outside R cannot hit all the triples of the a-singleton group, whose
transversal number is at least three. Choose X to miss W. Now W is an
additional disjoint neighbor outside V, giving at least 35 such neighbors
in total. This contradicts the intersecting-neighborhood bound of 34.
[Extra69.v](Extra69.v) and [Pair69.v](Pair69.v) formalize this argument.

## Checks

Run `bash source_window69.sh` in this directory. The archived recursive check covers 478 libraries including 263 project modules. The source-only build
checks the full dependency chain recursively, runs the positive and
negative compiler tests and compares proof reports and object hashes.
[Independent price replay](check_window69.py) reads the Coq data, tries
each trace as a set and checks coverage and costs for all 488
representatives. [Results](../../results/disjoint-window69-counts.txt) ·
[14 closed declarations](../../results/disjoint-window69-review.txt) ·
[Joint import](../../results/disjoint-window69-joined.txt.gz) ·
[Recursive check](../../results/disjoint-window69-kernel.log.gz) ·
[Project object hashes](../../results/disjoint-window69-objects.csv) ·
[Eight rejected mutations](../../results/disjoint-window69-tests.txt)
