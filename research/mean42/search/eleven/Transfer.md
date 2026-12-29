# Checking the theorem statements and testing two-row spectra

## What transferred

I inspected the [gln repository at 9924a353](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451).
Its [comparison configuration](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/comparator.json)
separates [challenge statements](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean)
from a [solution module](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/All.lean).
I found no statement in that challenge that directly constrains this
finite set system. This inspection did not include a Lean build or a
verification of the number-theoretic claims. No Lean code, mathematical
claim from that repository, or additional axiom enters the Coq proofs.

The useful idea here is to specify the public results separately.
[Expected.v](Expected.v) starts with the set-family definitions and a
finite sum. It spells out the support, the ordered meeting count, the
degree band and the test for an exceptional point. [Contract.v](Contract.v)
assigns 13 existing constants directly to these types. Coq checks the
types by conversion. The component payments, price functions and
remaining predicate are explicit parameters where appropriate. This
checks the surrounding statement while leaving their implementation
to the corresponding modules.

Six changed specifications must fail, even when logically weaker.
They change the minimum, fee, threshold or exception cutoff, add a
support restriction, or remove the intersecting-family hypothesis.
This complements [assumption checks](../../results/eleven-assumptions.txt)
and recursive kernel replay. Neither of those alone would identify a
closed proof of the wrong statement.

## Would a spectral inequality distinguish the surviving cases?

Consider a matrix on the 3,060 four-subsets of an 18-set whose entries
depend only on the intersection size t of two rows. Write B_s for the
matrix with entry binomial(t,s), with s from 0 to 4. These five matrices
span all such tests because their values on the five possible t form
a triangular matrix with diagonal entries 1.

For a 69-row family let S be the sum of squared point degrees, M the
ordered meeting count including the diagonal, and R six times the sum
of squared unordered triple multiplicities. The five quadratic forms
on the indicator of the family, multiplied by six, are

    6·4761,  6S,  6S − 6M + R − 414,  R,  414.

This uses the existing [meeting identity](../../proof/Identities.v).
Under the band and support hypotheses, a violation would satisfy

    4236 ≤ S ≤ 4260,  2899 ≤ M ≤ 3105,  1656 ≤ R ≤ 3312.

The first interval follows by summing 31d−240 ≤ d² ≤ 29d−208 over
the 18 points. The last uses triple multiplicities at most two and
four triples per row.

[PairSpectrum.v](PairSpectrum.v) proves the intervals and strict
positivity of the five transformed scores throughout this entire box.
It proves that any integer combination of the five forms with the
specified nonnegative eigenvalues has nonnegative value. Denominators
can be cleared for rational coefficients.

The matrix interpretation has a separate [exact Python check](intersection.py).
It constructs five symmetric projections scaled by 1,113,840, checks
their products, sum and eigenvalues against the inclusion matrices,
and rejects five single-entry changes. For a matrix product the middle
row ranges over all 3,060 choices. One pair of endpoints suffices per
intersection size since permutations identify the four Venn regions.
Four small domains also check this grouping against every ordered pair.
The Coq sign calculation is independent of the Python calculation.

The [output](../../results/eleven-spectrum.txt) gives smallest unscaled
scores of 529/340, 1/140, 14655/6188, 1999/420 and 1244/35. These are
individual minima of affine functions over the box. Consequently these
positive semidefinite sign tests alone exclude **zero** of the 1,411
remaining histogram pairs. This does not give a realization of any
pair. A test conditioned on a named point, a shared pair or a third
row can retain information missing from this calculation.

Run `python3 search/eleven/intersection.py` from `research/mean42` for
the matrix check. The full `bash check.sh` replay includes both checks.
