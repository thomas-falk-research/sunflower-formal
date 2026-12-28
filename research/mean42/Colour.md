# Four exceptional links are necessary

[ColourBound.at_least_four](proof/ColourBound.v) proves the following statement for **every** sunflower-free family of 69 distinct four-sets on exactly 18 support points, with all point degrees between 13 and 16.

At least four points have a triple link containing disjoint triples B and C and a third triple meeting both. We call these points exceptional. The assertion holds independently of the mean. A counterexample to the mean bound in the degree band would require exactly 18 points and at least four exceptional links. These conditions are only necessary.

The separate corollary `mean_with_three` proves the mean bound of 42 throughout the band when at most three points are exceptional. [ColourBound.colour_reduction](proof/ColourBound.v) keeps all other cases and the earlier compatibility inequality explicit. Neither the full band nor the unrestricted bound of 68 is resolved.

## From individual neighbours to simultaneous constraints

The [first two certificates](Overlap.md) used a price per split position and then an adjustment for each exceptional neighbour separately. The third certificate allows the price to depend on the entire pattern of exceptional neighbours at once. This changes how much weight can be assigned to several incidences sharing the same link.

In a split link, consider a triple with ordered positions b, c, d. For each position record its split status, its singleton intersection count in the block and the exterior label of its replacement, if any. The latter is the point outside the triple in another triple sharing the two other positions. No position has two such replacements since that would give a sunflower. Permuting the three positions and consistently renaming exterior labels leaves the price unchanged on catalogue entries. There are 566 signature classes across all block colourings.

[ColourBook.v](proof/ColourBook.v) assigns a Boolean to each **point** in a block. All occurrences of that point must use the same Boolean. The checker visits all 5,785 block colourings, including the empty block, and checks the transfer for all orders of the triple. [ColourPay.v](proof/ColourPay.v) transports this calculation to the actual link by composing the split test with the inverse point relabeling. Each block of size r pays at least 1,000r − 7,141. The two separated blocks at a split point therefore pay at least 1,000d − 14,282.

At an exceptional incidence let k be the number of link triples meeting its triple, including itself. The largest disjointness degree at an exceptional link is at most eight. Thus k ≥ d − 8. The negative incidence payments are determined by k.

| k | 5 | 6 | 7 | ≥ 8 |
|---|---:|---:|---:|---:|
| Payment | −540 | −430 | −333 | −250 |

[ColourTable.v](proof/ColourTable.v) checks joint rows using the same six pair counts and four replacement labels across all four positions. [ColourRows.v](proof/ColourRows.v) proves every actual row is covered, sorting the split positions first. The edge condition applies only to pairs of split positions. The independent replay found the following maxima over qualifying numerical profiles. The zero-split case is immediate from the payment signs in Coq.

| Split positions | Profiles satisfying the local tests | Maximum row sum |
|---:|---:|---:|
| 0 | 168,209 | −1,000 |
| 1 | 176,188 | −3 |
| 2 | 152,308 | −2 |
| 3 | 119,077 | −1 |
| 4 | 91,866 | 0 |

For d = 13, 14, 15, 16, the maximum shortfalls relative to the split lower bound are 5,738, 5,738, 5,713 and 5,718. Writing e for the number of exceptions, summing first by point and then by row proves `colour_compatibility`.

    4,000 |F| − 14,282 |support| ≤ 5,738 e
    18,924 ≤ 5,738 e
    5,738 × 3 = 17,214

This argument has no rounding assumption. [The search](search/overlap/fit_colours.py) used a floating linear program to propose weights. The cost of a proposed exceptional point is compared with the reference d − 14. At three exceptions there are 30 split blocks, so the objective per exception adds ten times the extra offset per block. A downward rounding of prices, upward rounding of penalties and a block offset leave room for an integer proof. The two previous searches used integer optimization. The final inequalities are checked directly on integers, independently of solver optimality.

## An integer solution that cannot be a family

[The assembly search](search/overlap/assembly.py) fixes four exceptional links at degree 16 and requires every row to have a split position. It matches the full coloured signatures between rows and blocks, pairing blocks by size and number of marked neighbours. This relaxation does not identify the individual points across blocks. The [saved counts](search/overlap/mock-assembly.json) are a counterexample to sufficiency of the matching constraints.

The counts use twelve copies of catalogue entry 60 and sixteen copies of entry 67, with indices starting at zero. They match 212 split incidences, leave 64 exceptional incidences, and give 2,899 ordered meetings in the accounting equations. The degree histogram has twelve points of degree 15 and six of degree 16. For each row the meeting expression counts itself, its exact pairs and triple replacements, and its singleton intersections. A split star with blocks of sizes a and b contributes 2ab singleton intersections in total.

Two checks expose the missing point identities.

1. If an exceptional pair occurs in q rows, it contributes q hits to its codegree class. [PairMultiplicity.pair_integrality](proof/PairMultiplicity.v) proves this for any q. The numerical solution has six hits of codegree five and ten hits of codegree six. Both counts fail divisibility.
2. Keeping all other row types fixed, the two counts must sum to 16. The only divisible choice is ten hits of codegree five and six of codegree six. It gives 2,903 meetings and only one unordered pair of codegree six. All positive split-to-exceptional codegrees are five. At each exceptional point, its 16 rows give 48 neighbouring occurrences. If every positive codegree is five or six, 5a + 6b = 48 forces b ≥ 3. [NeighbourControl.v](proof/NeighbourControl.v) proves this directly from the link incidence budget. The four exceptional points need at least twelve directed neighbours of codegree six. This adjusted profile has only two.

The general second integer run with pair divisibility reached its 45-second solver limit without a candidate. The two-count adjustment was instead searched exhaustively within the fixed profile. The two rejections concern these specific records. Other assignments, unequal exceptional degrees, and rows with four exceptional points still require analysis. A next search can impose the full codegree list separately at each exceptional point before assigning shared rows.

## Reproduction

From this directory use `bash check.sh` for the Coq build, recursive kernel checks, integer tests and compiler controls. The stored solution requires no Python packages. Optional solver runs use NumPy 2.3.5 and SciPy 1.17.0.

```sh
python3 search/overlap/fit_colours.py
python3 search/overlap/assembly.py
python3 search/overlap/colours.py
python3 search/overlap/check_colours.py
```

The first two commands propose candidates. The third exports the stored rates to Coq. The last verifies the actual data, including all block colourings and both rejected profiles. The exact numerical reconstruction of those profiles is in Python. The structural bounds and the two necessary counting laws are in Coq.

- [Integer checks](results/colour-checks.log), [solver output](results/colour-search.log) and [assembly experiment](results/assembly-run.log)
- [Coq audit summary](results/colour-audit.log), [pair kernel replay](results/pair-kernel.log.gz), [neighbour kernel replay](results/neighbour-kernel.log.gz) and [compiler controls](results/mutations.log)
