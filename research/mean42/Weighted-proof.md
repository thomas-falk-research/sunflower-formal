# Structural transfer for the weighted meeting inequality

Consider a finite family \(F\) of distinct four-element sets, with no three distinct members having the same pairwise intersection. Write \(N(R)=\{A\in F:A\cap R\ne\varnothing\}\). A member counts itself. The formal statement counts ordered pairs, including the diagonal.

**Theorem.** \(\displaystyle \sum_{R\in F}|N(R)|\le 48|F|\).

The proof establishes the exact earlier interface [Bridge.Transfer](proof/Bridge.v) and then applies its summation theorem. [Transfer48.v](proof/Transfer48.v) gives the final statements. This note explains the mathematical steps. The Coq terms are the authoritative proofs.

## From a partial witness to a bound on a whole link

Fix \(x\) and take the triple family \(L=\{A\setminus\{x\}:x\in A\in F\}\). For \(Y\in L\), let \(D_Y\) be its disjoint members and \(K_Y\) its meeting members. Two disjoint members of \(D_Y\) would form a sunflower with \(Y\), so \(D_Y\) is intersecting. It inherits uniformity, distinctness, and sunflower avoidance. [TripleCensus.v](proof/TripleCensus.v) gives a representative \(H\) for it, via a bijection and mutual inclusion up to set equality. There are 72 catalogue entries and the size is at most ten. [Core.v](proof/Core.v) carries these facts into the link.

Each member of \(K_Y\) projects onto at most two points of the support of \(D_Y\). A projected trace that completes a sunflower with two members of \(D_Y\) is forbidden. For any \(A\in H\), keep just the remaining traces meeting \(A\). The partial proof action selects \(A\). Each residual obligation asks for a member of \(H\) containing that trace, which must have size two. A pair has degree at most two in the triple family, so a pair already in \(D_Y\) can occur at most once in \(K_Y\). Thus a list of at most \(b\) such traces certifies that some actual \(B\in D_Y\) meets at most \(b\) members of \(K_Y\). See [Trace.v](proof/Trace.v), [Plans.v](proof/Plans.v) and [Selected.v](proof/Selected.v).

[Links.v](proof/Links.v) proves that \(b=2\) works at size seven, \(b=0\) at eight, and at nine or ten every choice works with \(b=0\). For a maximizing \(Y\) write \(M=|D_Y|\). At seven or eight, at most \(M\) members of \(K_Y\) can be disjoint from the chosen \(B\). It follows that
\[
 |L|\le M+(M+b)\le16.
\]
This supplies both budget clauses in the earlier interface. At eight or above a free \(B\) forces \(K_Y\) to be intersecting. At nine or ten **every** member of \(D_Y\) is disjoint from **every** member of \(K_Y\). Both parts are intersecting, so changing the root within this link preserves the two parts up to exchange.

## Weights and root data

At \(R\ni x\) put \(s_x=|D_{R-\{x\}}|\), \(k_x=|K_{R-\{x\}}|\), and let \(M_x\) be the link maximum. If \(M_x\ge9\), give \(R\) weight \(s_x-k_x\) from \(x\). Other contributions are zero. On each of the two parts just proved, the value is the size of the opposite part minus the size of its own part. For sizes \(a,b\) the sum is \(a(b-a)+b(a-b)=-(a-b)^2\). The partition lifts back to the star at \(x\), and roots off the star get zero. This is the actual list of weights constructed in [Weights.v](proof/Weights.v).

Order the root points \(a,b,c,d\) with marked points first, marking a point when \(M_x\ge9\) or \(s_x\ge8\). Define \(p_{xy}\) to count members meeting \(R\) exactly in \(\{x,y\}\). For the triple \(R-\{x\}\) there is at most one row with precisely that intersection. Write \(T_x\) for it when present, \(z_x\) for its exterior point and \(h_x\) for its presence indicator. The root itself is the unique full intersection. [Frame.v](proof/Frame.v), [Book.v](proof/Book.v) and [Cells.v](proof/Cells.v) establish the partition and identities
\[
 |N(R)|=1+\sum_{x<y}p_{xy}+\sum_x h_x+\sum_x s_x,\qquad
 k_x=1+\sum_{y\ne x}p_{xy}+\sum_{y\ne x}h_y.
\]
Here each unordered pair occurs once in the first sum.

The meeting part of a marked link is itself an intersecting sunflower-free triple family. [Transport.v](proof/Transport.v), [Templates.v](proof/Templates.v) and [Atlas.v](proof/Atlas.v) transfer its actual pair counts and equality pattern of exterior labels to the checked representative. An exterior label from \(T_y\), when present, is forced into the rows counted by \(p_{xy}\) if \(x\) is marked. [Force.v](proof/Force.v) and [Caps.v](proof/Caps.v) bound the resulting multiplicities, including coincidences with the other labels. [Colors.v](proof/Colors.v) compresses exterior labels while preserving equality and absence. It proves invariance of the compatibility tests. These are statements about arbitrary families, with no global bound on the point names.

## Why the exceptional cap is three

For the special predicate, exactly \(a,b\) are marked and \(p_{ab},p_{ac},p_{ad},p_{bc},p_{bd}\) all equal two. Both \(T_c,T_d\) exist with distinct exterior labels \(r,t\). Exchange \(a,b\) if necessary to make \(T_b=acdq\) present, with \(q\) different from \(r,t\). Concatenation denotes a set of points.

The marked views each force six pair rows. Their centers agree because the shared \(ab\)-row must contain \(q\). [Tips.v](proof/Tips.v) proves the extraction and agreement. To see why any \(S\) meeting \(R\) only at \(c\) must contain \(t\), suppose \(t\notin S\). The following four cases need only four distinct witness rows in total.

| \(r\in S\) | \(q\in S\) | First witness | Second witness | Common core with \(S\) |
|---|---|---|---|---|
| yes | yes | \(acqr\) | \(bcqr\) | \(cqr\) |
| yes | no | \(acqr\) | \(bcrt\) | \(cr\) |
| no | yes | \(acdq\) | \(bcqr\) | \(cq\) |
| no | no | \(acdq\) | \(bcrt\) | \(c\) |

Every line gives a forbidden sunflower, independently of any fresh points of \(S\). Now \(abct,acrt,bcrt\) already contain \(ct\). Removing \(ct\) from all rows containing it gives a sunflower-free family of distinct pairs, of size at most six by the repository's [F23.v](https://github.com/thomas-falk-research/sunflower-formal/blob/daee186ad4f28b7ee6006cdca1749c5b76534dad/coq/F23.v). At most three places remain. Exchanging \(c,d\) proves the other cap. See [Block.v](proof/Block.v), [Three.v](proof/Three.v) and [Special.v](proof/Special.v).

## Closing the inequality

The link bounds, transported signatures, and exceptional cap supply all four point records. [Accept.v](proof/Accept.v) proves compatibility for all six actual pair counts, [Order.v](proof/Order.v) supplies the ordering, and [Encoding.v](proof/Encoding.v) reconstructs both \(|N(R)|\) and the signed gain exactly. The previously proved [profile calculation](proof/Profiles.v) considers 52 label patterns, five mark counts and 4,096 vectors, a domain of 1,064,960 tuples. It gives a score at most 47 for every compatible tuple. Adding the root itself and the point contributions gives
\[
 |N(R)|\le 48+\operatorname{gain}(R).
\]
The total gain is nonpositive. Summing proves the theorem, including the empty family. A nonempty family therefore has some root of meeting count at most 48. The proof establishes an average and an existential conclusion. It gives no pointwise cap of 48 on every root.

## Explicit lower bound and local sharpness

[Sharp.v](proof/Sharp.v) checks a 50-member family on points 0 through 15. Its construction is reproducible using [witness.py](search/witness.py). Encode a row by the sum of \(2^i\) over its points.

* Begin with masks \(15,30,43,71,51,83,53,101,89,105,54,102,90,106,29\). The root is 15.
* For each triple mask \(h\) in \(7,11,21,26,28,38,41,44,49,50\), add both \(128h+1\) and \(128h+2\).
* Use all three edges on points 13, 14, 15. Join each edge to each pair mask from \(68,40\), giving 41 members. A one-row search then supplies the nine further rows from joining the same edges to \(12,48,80\). All nine can coexist.

Coq checks the hypotheses and exceptional predicate at both sizes. For the 50-member example \(s=(10,10,3,3)\), \(M=(10,10,6,6)\), and the six pair counts are \((2,2,2,2,2,3)\). The root meets 44 members with gain zero. Both exceptional caps are attained simultaneously, so even requiring *one* of the two counts to be at most two fails. The full sum is 1,640, giving \(164/5=32.8\). Consequently the optimal integer mean bound is between 33 and 48 inclusive. The example and the universal bound leave that gap open.
