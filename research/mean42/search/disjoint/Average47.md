# An average of at most 47 meetings

For a finite family F of set-distinct four-sets containing no
three-petal sunflower, [Average47.average47](Average47.v) proves

    sum over R in F of |Meeting(R,F)| ≤ 47 |F|.

Each row meets itself. The empty family is allowed. This strengthens
the [previous mean of 48](../../proof/Transfer48.v). The independent
[maximum bound of 49](Meeting49.md) controls every row separately.

## Where the improvement comes from

Fix R. At each point x of R write s for the number of rows meeting R
only at x, k for the number containing x and meeting R elsewhere as
well, and m for the maximum singleton count taken over all choices of
the root through x. Mark x if m ≥ 9 or s ≥ 8. The old weight of x at
this root is s − k if m ≥ 9, zero otherwise. Let G(R) be the sum of
these weights at R. The [split-link argument](../../proof/Weights.v)
and [summation lemma](../../proof/WeightedRoot.v) give ∑ G(R) ≤ 0.

[Profiles.score](../../proof/Profiles.v) adds the numbers of rows
meeting R in two or three points to four upper bounds on the weighted
singleton contributions. The root itself contributes a further one.
The old score bound is 47. If the stronger local bound

    |Meeting(R,F)| ≤ 47 + G(R)

fails, integrality forces score 47 and equality in all four individual
bounds. In particular every unmarked point has singleton count equal
to its tabulated upper bound. This last implication requires its weight
to be zero, which follows from being unmarked.

## Testing equality

The [table](AverageTable47.v) uses the same admissibility predicate
as the original proof. It reverses the root order so the first position
is unmarked whenever any position is unmarked. Reversing the six
pair counts in order ab, ac, ad, bc, bd, cd gives cd, bd, ad, bc, ac, ab.
[reverse47](Average47.v) checks this permutation on actual counts.

Each marked position carries a flag. The two multi-point rows in a
marked link cannot meet only there, by intersection of the appropriate
part of the triple link. A flag of eight in the search need not be the
actual singleton count. [AverageMove47.v](AverageMove47.v) keeps
these two facts separate and transports the flags by injective maps.
The search allows every occupancy subset of the prescribed number of
triple cells and all exterior label identities.

If all points are marked, the search must exhaust the branches before
its terminal test. Otherwise the test covers the unmarked singleton
cell by triples at a cost strictly below its forced size. The search
never uses a large-support rejection on an artificial flag.
[AverageWalk47.v](AverageWalk47.v) proves the application to genuine
families. [local47 and average47](Average47.v) give the local and summed
inequalities.

## Independent checks

[average47.py](average47.py) constructs admissible local data from
ordinary sets of triples. The 29 equality records agree entry for entry
with [the Coq projection](PrintAverage47.v). There are 4, 13, 6 and 6
records with one, two, three and four marks respectively. Forgetting
triple identities and unused bounds gives 24 search inputs.
The whole-cell search sees 351 triple labelings and saves 50 bases.
The individual-row mask search tests 109,874 additions, reaching
1,216 leaves. Both give 32 distinct exterior incidence patterns
summed over inputs. The independent check tries all possible exterior
triples including up to three previously unused points.

Run `bash source47.sh` for a rebuild, recursive kernel check, assumption
reports, mutation tests and independent enumeration. Use the emitted
directory with `python3 review_average47.py --rebuilt DIR` for the
pinned-toolchain object check.

* [Equality records, bases and covers](../../results/disjoint-average47.json)
* [Comparison and three negative controls](../../results/disjoint-average47-tests.txt)
* [16 assumption reports](../../results/disjoint-average47-review.txt)
* [Joint import of 243 graph modules](../../results/disjoint-average47-joined.txt.gz)
* [Four new object hashes](../../results/disjoint-average47-objects.csv)
* [Recursive kernel log](../../results/disjoint-average47-kernel.log.gz)
