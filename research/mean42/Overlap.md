# Shared-link certificates for the 18-point case

The universe here is the support of 69 distinct four-sets without a three-petal sunflower, including empty core. All 18 points have degree 13 through 16. No mean violation is assumed for the structural theorems.

## A point that fails to split

Remove x from each row containing it to form its triple link. Call x **exceptional** if two disjoint triples in its link both meet a third triple there. [SplitLinks.v](proof/SplitLinks.v) gives an executable test, the equivalence with this witness and a proof that each exceptional link has maximum disjointness degree at most 8.

Otherwise, take any triple Y in the link. Triples meeting Y form one intersecting block. Triples disjoint from Y form another, since a disjoint pair among them would give three mutually disjoint triples. A cross-intersection would give the forbidden witness to exceptionality. Thus the blocks have disjoint supports. Every triple sees exactly its own block as its meeting neighbourhood. The 72-entry triple catalogue applies separately to each block. This argument does not impose any assumption on how the blocks at different points line up.

## Uniform charge

For a row R and point x in R consider its three other positions b, c, d. For each such position b record the number of rows meeting R exactly in {x,b} and the exterior label in a row replacing b, using zero for absence. In Coq nonempty labels are singleton masks, including for exterior point 0. Only equality and presence matter. If two split positions have distinct nonzero replacement labels then any row meeting R in exactly that pair must contain both exterior labels. Consequently there is at most one such row. This uses both links. See [PairRows.v](proof/PairRows.v).

[The optimizer](search/overlap/optimize.py) uses 86 permutation classes and one uniform penalty. [Ledger.v](proof/Ledger.v) proves a block of r rows contributes at least 240(r−7) for the stored rates, including all orderings and relabelings. A split link contributes at least 240(d−14). Each exceptional incidence contributes −174. [JointTable.v](proof/JointTable.v) checks 52 label patterns times 4⁶ pair-count vectors. At most two split positions cost at most 2·120−2·174 = −108. The total on any row is nonpositive.

Let e be the number of exceptional points, D their degree sum, and H the number of rows with at least two exceptional points. Summing both ways gives [Across.compatibility](proof/Across.v).

    240(4|F| − 14|support|) + 108H ≤ 414D − 3360e

Here the constant term on the left is 5,760. This forces e ≥ 2. At e = 2 it forces D ≥ 31. If D = 31 the two links can share at most three rows. Nine exact rational multipliers in [dual.json](search/overlap/dual.json) show the charge 174 cannot be lowered in this particular uniform-price system. Python verifies the row indices and the rational combination. Coq proves the resulting nine-inequality arithmetic implication. Optimality in this system does not imply attainability by four-sets.

## One distinguished neighbour at a time

For e = 2 both exceptional degrees are at least 15. Each such link sees at least 15−8 = 7 meeting triples through any one of its triples. The [second optimization](search/overlap/fit_changes.py) assigns 19 nonzero corrections according to which neighbour is exceptional. For each fixed neighbour the correction must sum to at least zero over the whole block. This is proved for arbitrary relabelings in [Correction.v](proof/Correction.v) and [Balance.v](proof/Balance.v).

The corrected three-position ceiling is 149 at the seven-triple minimum. With two split positions each can cost at most 120+2·14 = 148. The other cases are covered in [MarkedRows.v](proof/MarkedRows.v). This yields [OverlapBound.marked_compatibility](proof/OverlapBound.v) whenever all exceptional degrees are at least 15.

    240(4|F| − 14|support|) ≤ 389D − 3360e

For two exceptional links the right side is at most 5,728. Thus **at least three exceptional links are necessary**. The mean bound follows in the degree band with at most two exceptions. [The next certificate](Colour.md) strengthens this result to at most three. The remaining families are retained explicitly in the reduction. The additional intersecting-family hypothesis for the bound of 68 remains in the statement.

## Verification and controls

Run `bash check.sh` here for the complete proof and controls. [OverlapTests.v](proof/OverlapTests.v) exhibits two valid degree-16 stars with peak 8, one split and one exceptional. Neither example is a 69-row family. [The independent checker](search/overlap/verify.py) tests the rates, exact dual, every profile, real families and 4,529 histograms. Dropping the edge checks admits 1,187 excess-price profiles. Dropping the seven-triple minimum gives 18 failures of the corrected ceiling. The initial paired-block search underpaid two size-two templates. The stored rates correct this, and the test reinstates the bad rates to confirm rejection. Solver proposals can differ in ties.

Optional search with NumPy 2.3.5 and SciPy 1.17.0 uses `python3 search/overlap/optimize.py` and `python3 search/overlap/fit_changes.py`. The stored tables can be regenerated with `python3 search/overlap/ledger.py` and `python3 search/overlap/adjust.py`. No solver is used in the Coq proofs. The [independent controls](results/overlap-tests.log), [solver run](results/optimization.log), [compiler mutations](results/mutations.log) and [kernel transcript](results/overlap-kernel.log.gz) record this checkpoint.
