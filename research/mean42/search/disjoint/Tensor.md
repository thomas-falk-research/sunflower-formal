# A numerical three-petal specialization of the planar argument

This is a hand derivation using external results. It is separate from all Coq claims on four-sets. The numerical target below is a concrete admissible constant **assuming the Euclidean spectral point theorem and the comparison machinery of the cited preprint**. I have not verified the preprint's full proof, run its formalization, or established priority or an improvement over other explicit constants.

The [pinned OpenAI source](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/An-exponential-bound-for-sunflowers-November-24-2026/build/) supplies the comparison and Euclidean prices (words.tex), the segment lemma and implication rules (plane.tex), and the broadcasting and matching recursion (filter.tex). See also intro.tex, history.tex and recurrence.tex. The file paper.sha256 identifies the six source texts. The parameter choices, unequal coordinate lengths and numerical estimates below specialize these arguments. All logarithms are base two.

## Five sites

Work over an algebraic closure of the field with two elements. Use the paper's spectral point φ and write price h = log φ for nonzero tensors. Write G_P(N) for a diagonal label of size N shared on sites P. Its price is w(P) log N, where w is the semiperimeter of the convex hull divided by the semiperimeter of the whole placement. For a segment use its length.

Take A at (0,0), (0,1), B at (6/5,0), (6/5,1), and Z at (3/5,0). Write S for these five sites. Then D = 11/5, w(A) = w(B) = 5/11, w(Z) = 0 and the shared-word surplus is ρ = 1/11. Each of A, B and Z reads one word.

We want to reject any column with just two equal symbols. Use the segment lemma for (A,B) → Z on the two bottom endpoints, followed by the local comparison at Z. With modulus three the net cost is (6/11) log 3 < 1 by 3⁶ < 2¹¹. For (A,Z) → B take P = A ∪ Z and T = B, reading a common symbol within each side whenever the implication needs testing. For (B,Z) → A reflect the picture. In both cases

    w(P) = (8 + √34)/22
    g = w(P) + w(T) − 1 = (√34 − 4)/22 > 83/1000.

Indeed (4 + 22·83/1000)² < 34. Only rejection on a failed implication and the prescribed return when all symbols agree are needed.

## Two controlled broadcasts

Encode a symbol in b ≥ 1 bits, padding the alphabet. Each direction has a sources, c = 5 − a targets, with a either two or three. We use N = 2ᵇ and the following integers

    n = ceil(√b / 256),  d = 48 + n,  h₀ = 9 + 2n
    i = a − 1,  W = b + i(2d + h₀),  m = ceil(W/d).

Make a box with m coordinates, each having 2 to the power dⱼ entries numbered from zero. The first m − 1 lengths in bits are d, the last W − (m − 1)d. Its volume is 2 to the power W. Since h₀/d ≤ 2,

    m ≤ b/d + 2i + ih₀/d + 1 ≤ (65536/49 + 9)n² ≤ 2048 n² ≤ 2^h₀.

The last inequality follows from n ≤ 2^(n−1) by induction. Squared norms and inner products each take at most 1 + m(2ᵈ − 1)² ≤ 2^(2d+h₀) values. Choose N vectors H on one norm shell. For each u in H choose an ordered list Vᵤ of N distinct box vectors with common inner product with u. When a = 3 also demand common norm in Vᵤ. Both selections exist by pigeonholing, independently for each u. When a = 2 the second norm constraint can be dropped.

On common input u ask the source sites to output indices of vⱼ in Vᵤ and each target to output a label g_z in H. Impose

    Σ_z g_z = cu + Σ_{j=2}^a vⱼ − (a−1)v₁.

Taking the inner product with u forces every g_z = u by equality of norms. With two sources this already gives v₁ = v₂. With three sources, v₁ is the midpoint of the other two, and equality of norms forces all three equal.

For coordinate j use the odd modulus Lⱼ = 4(2^dⱼ − 1) + 1. The absolute discrepancy is smaller than Lⱼ. Use the product of these cyclic groups as Γ. Supply G_S(|Γ|) indexed by characters χ. The targets sum over labels with phase χ(g_z). Sources j ≥ 2 sum over vector indices with phase χ(−vⱼ). The first source uses χ((a−1)v₁ − cu)/|Γ|. Character orthogonality implements the displayed equation exactly and the group order is invertible. This returns a diagonal G_sources(N) on the ordered indices and the required basis label at each target. The diagonal is fixed even though the vectors behind the indices depend on u.

For one direction log |Γ| ≤ W + 2m. Across the two directions the dimensions sum to at most 2b/d + 14. Subtracting the returned source diagonals of total price (1 + g)b gives the following bound on the correction price

    (1 − g)b + 6d + 3h₀ + 4b/d + 28
    ≤ (1 − g)b + 343 + 12n + 4b/49
    ≤ (1 − 1/1000)b + 358.

The last line uses 12√b/256 ≤ b/4096 + 9/4, by squaring √b/64 − 3/2, and 4/49 + 1/4096 + 1/1000 < 83/1000.

## Summing the equality recursion

Use the equality test in filter.tex. For p a nonzero b-bit vector, compress x to the (b − 1)-bit index of its matched pair {x,x+p}. For equal inputs all matching labels survive, while for unequal x,y exactly p = x + y survives. The main branch returns the matching diagonal of size 2ᵇ − 1 on equal inputs. The two broadcasts let all sites learn x,y, erase the copied controls and subtract precisely the spurious basis term on unequal inputs, giving zero from the correction branch for equality. The return tensors of the previous step and of the correction are carried through the opposite branches. The direct sum in the paper thus has spectral input/return ratio f₀ = 1 and

    f_b ≤ f_{b−1} + 2^((1−1/1000)b + 358)/(2ᵇ−1)
        ≤ f_{b−1} + 2^(359 − b/1000).

Grouping the increments in blocks of 1000 yields f_b ≤ 1 + 2000·2^359 < 2^370. A one-symbol alphabet needs no test. Hence the three tests cost less than 741 per coordinate. The comparison proposition gives log |W| ≤ 8151 k for sunflower-free words of length k. Random coloring keeps an expected k!/k^k ≥ exp(−k) fraction of a k-uniform family as transversals. Padding shorter sets with private points preserves pairwise intersections. Thus a sufficient three-petal set bound by this hand calculation is

    |F| ≤ (2^8153)^k.

No claim of numerical sharpness is intended. The lower benchmark √10 already yields 100 at uniformity four. Even attaining that base for every uniformity would be insufficient for 68 by this substitution alone.

## Restricted patterns and the open quantitative step

Suppose a chosen list across all columns contains u segment implications and v of the other two kinds. Suppose also that a scalar tensor on word triples has rank R, equals one on the diagonal and vanishes on every nonconstant word triple that violates none of the chosen implications. Use a full diagonal of size R to select the rank-one summand, with one site in each group locally applying its scalar factor. The surviving tensor is exactly the shared diagonal times the fixed returns. The comparison proof then gives

    log |W| / 11 ≤ u + 370v + log R.

In particular any gap on the right without the last term forces a corresponding lower bound on the rank of an error mask. This is a conditional constraint for restricted patterns. It provides no classification of near-extremal families. The hypothesis on the mask matters, since a repeated **pair** of words can also give an off-diagonal triple.

For the general r argument, intro.tex and recurrence.tex give H = log(2r), L = log(2H), resource O(H³L²) and inverse surplus O(H√L). Their enlarged placement has surplus 9ρ/10. To establish a linear base by that comparison alone would require the cost per coordinate divided by the surplus to be at most log r + O(1), with leading coefficient one. A cost ratio bounded by an arbitrary constant times log r would only give a polynomial base. The specialization above does not supply a uniform estimate in r. Character orthogonality and the spectral point remain essential inputs to this calculation. A purely combinatorial proof also remains open here.

Run `python3 tensor.py` for rational bounds, ceiling tests, finite shell identities and a counterexample to dropping the second norm condition at three sources. These tests do not verify the infinite-dimensional or spectral inputs.
