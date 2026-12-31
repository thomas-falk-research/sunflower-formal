# Simultaneous exterior triangles

[Selected69](Selected69.v) starts from an arbitrary sunflower-free family of 69 distinct four-sets. It selects one of three numbered pentagons. Write V for the seed union. A cell t consists of the members whose intersection with V is t. For |t| = 2 an **exterior triangle** consists of the rows t ∪ {x,y}, t ∪ {x,z}, t ∪ {y,z} for distinct points outside V.

[Triangle69](Triangle69.v) proves the following restrictions on the selected pentagon. The results apply to any numbering satisfying the indicated exclusions. They do not assume a degree band, a support bound or a bound on the mean.

| Selected type | Shapes excluded throughout the family | Two-point traces | Cells with exterior triangles, at most | Cells with three or more rows, at most | Rows of width two, at most |
| --- | --- | ---: | ---: | ---: | ---: |
| 11111 | None | 5 | 2 | 2 | 12 |
| 11112 | 11111 | 3 | 1 | 1 | 7 |
| 11212 | 11111 and 11112 | 5 | 1 | Open here | Open here |

The last column uses [WidthTwo](WidthTwo.v), theorems two11111 and two11112. Width is the size of the intersection with V. Every row has width between two and four, so at least 57 and 62 rows respectively have width three or four, including the seeds. Each row count is for a single selected pentagon. A certificate excluding two cells with triangles does not preclude two triangles in the same cell.

## Why saturation forces a triangle inside a seed

[Saturated](Saturated.v) proves this for a general visible set V. Suppose a member s is contained in V and contains the two-point trace t. For any two distinct members of this cell the two exterior pairs meet. Otherwise they form a sunflower with s. Pick a common exterior point for each pair among three occurrences. These three points are different, since three members containing t and the same third point violate the triple degree bound of two. Each occurrence has only two exterior points, hence the three rows form the triangle.

Every cell of width two in the first two charts lies inside a seed. [WidthTwo](WidthTwo.v) also charges such a cell against the exact intersection with that seed, giving a cap of three. Let h count cells of multiplicity at least three among m cells. Summing gives at most 2m+h occurrences, yielding the last column. For 11212 the traces have integer masks 3, 36, 40, 68 and 72. Only mask 3 lies inside a seed.

## Coverage and prices

[TriangleCover](TriangleCover.v) picks k distinct traces in the order of the computed trace list. It processes one triangle at a time. If m points are already numbered, including n visible ones, select up to three labels from n through m−1. Append the remaining points as consecutive fresh labels. The proof of tri_extend renumbers actual points, preserving every old label and proving that the new triple has the required three distinct exterior points. The lemma glue_sound transports all three rows of each triangle and all earlier plantings. No disjointness between different supports is assumed.

The actual Coq search lists 8 supports for each ordered pair of cells and 173 for each ordered triple. For example the second triangle may reuse 0, 1, 2 or 3 labels of the first. These choices give 1, 3, 3 and 1 possibilities. The corresponding counts of choices for the third are 42, 26, 15 and 8. Thus the triple list has size 42 + 3×26 + 3×15 + 8 = 173.

| Type | k | Groups | Direct sunflower rejections | Checked mappings | Priced representatives | Earlier pivot prices |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [11212](TriLimit11212.v) | 2 | 80 | 42 | 38 | [6](TriPrice11212.v) | 0 |
| [11112](TriLimit11112.v) | 2 | 24 | 0 | 24 | [8](TriPrice11112.v) | 17 |
| [11111](TriLimit11111.v) | 3 | 1,730 | 0 | 1,730 | [78](TriPrice11111.v) | 0 |

The counts separate the suggested proof steps. Each successful mapping identifies a previously denied planting by an explicitly verified permutation of labels. [QuadPrice](QuadPrice.v) verifies all 92 final prices and 17 prior prices. The 17 prior exclusions are used for the 11112 planting with equal exterior supports at traces 3 and 6. Its final cost is 206/3. [Triangle69.triangle69](Triangle69.v) combines the coverage, prices and numbering. The theorem via_triangles gives a sufficient remaining obligation for 68. **All three shapes are still open.**

## An obstruction to extending the 11212 argument

[price_limit.py](price_limit.py) gives an integer witness against using a single direct price for one planting. Plant six rows at trace {2,5} (mask 36) using disjoint exterior triangles on {13,14,15} and {16,17,18}. This eleven-row planting passes the local tests. The witness adds 58 different projections. Each separately admits a completion respecting all planted pairs and earlier pentagon tests. Together with the eleven planted members they satisfy every point, triple, four-set, meeting and exact cell capacity used by a direct bid. A nonnegative sum of those charges cannot pay a unit on each of 69 rows with a strict upper bound below 69. Refunds for planted rows cancel on the two sides.

The witness is infeasible for the original problem. Masks 225, 282 and 7172 are fully visible pairwise disjoint four-sets. Changing exterior labels cannot fix this collision. This obstruction concerns a single direct price without prior exclusions. It leaves open methods that jointly test several new rows, such as the [common-neighbor descent](Heavy.md).

## Verification

From the repository root use `bash research/mean42/search/disjoint/fresh.sh`. The [discovery program](find_triangles.py) uses SciPy and takes one output file. The [archived integer data](../../results/disjoint-triangles.json.gz) are sufficient for all checks. From this directory the commands below use only Python's standard library.

```sh
python3 triangle_check.py
python3 price_limit.py
python3 emit_triangles.py
python3 emit_tri_cover.py
```

The first command independently enumerates ordinary three-subsets of a common exterior universe and uses integer arithmetic. The two emitters compare all six generated Coq files byte for byte. [triangle_controls.py](triangle_controls.py) tests missing support coverage, unavailable permutations and missing prior prices in Coq.

The [tests](../../results/disjoint-triangle-tests.txt), [object hashes](../../results/disjoint-triangle-objects.csv), [incremental kernel logs](../../results/disjoint-triangle-kernel.log.gz) and [assumptions report](../../results/disjoint-triangle-review.txt) extend the [previous checkpoint](Heavy.md).

### Checking the archived evidence

[review_triangles.py](review_triangles.py) compares the recorded object hashes across stages, checks library coverage in the recursive and incremental kernel logs, and matches the closed assumption reports to the order of declarations in check.sh. Run `python3 review_triangles.py` from this directory. With `--objects` it also compares the 273 local .vo files in a matching in-place build. With `--baseline DIR` it additionally checks the source and objects of the 218 older modules in a second repository tree. With `--checked-graph DIR` it compares the 55 new objects against the flat directory used as input to the incremental kernel checks.

See the [verification record](../../results/disjoint-triangle-verification.txt) and [repeat assumptions audit](../../results/disjoint-triangle-recheck.txt.gz). Comparing receipts checks their consistency. Use fresh.sh to rerun the underlying proofs from source.
