# The maximum meeting count at order 73 would be 46

[Exact46.v](Exact46.v) proves that in any family of 73 distinct four-sets without a three-petal sunflower every member meets at most 46 members, and some member meets exactly 46. Counts include the member itself. These are implications under the 73-row hypothesis. The [subsequent graph proof](Bound72.md) uses the upper half of this result to exclude order 73.

## The missing outside row

A member R of score 47 would have 26 disjoint neighbors here, down from 27 at order 74. The [123-shape reduction](Shapes47.md) and the [six local exclusions](Six47.v) already apply. For singleton groups of sizes x and y let L be the number of rows meeting R but avoiding the two chosen points. Their total complement has size 26 + L.

At the previous minimum demands, six full covers have price exactly 41 when 41 rows are required. Equality gives no contradiction. [Reprice73.v](Reprice73.v) rechecks the 3,926 representatives. [Tight73.v](Tight73.v) proves the following conditions suffice.

| x, y | Minimum L | Minimum complementary pair count | Minimum total | Handling of price 41 |
|---|---:|---:|---:|---|
| 7, 10 | 16 | 1 | 42 | Two full covers now suffice |
| 8, 9 | 15 | 1 | 41 | Three short covers of price 8, 7, 8 and one two-position cover of price zero |
| 8, 10 or 9, 9 | 14 | 0 | 40 | All full prices are at most 39 |

Of the 117 shapes with second largest group of size at least seven, 114 meet the stronger tests directly. In one more the sizes are (7, 7, 7, 10) and the pair counts are (1, 2, 2, 2, 2, 2). Switching the size-seven point leaves a complementary pair with count two and raises L to 16.

The last two shapes have sizes (6, 6, 7, 10) and pair counts (3, 2, 2, 2, 2, 2) or (3, 3, 3, 3, 3, 0). [LastTwo47.v](LastTwo47.v) checks the exterior search for both. The [independent replay](check_exact46.py) finds 18 signatures and verifies a cover for each. This excludes score 47 at order 73. [Window69](Window69.md) gives the lower bound of 46 and excludes higher scores.

## What is left

The statement `g4_72_of_no46` still requires a proof excluding a root of score 46 at order 73. [The earlier computational test](Frontier73.md) has 350,235 labelled records at that score, 662 after the pair filter and 55 shapes. The [local pair and triple covers](Local46.md) now give a simpler obstruction for the four hardest signatures. Coverage across those 55 shapes remains external. The graph proof of 72 bypasses those shapes.

## Checks

Run `bash source_exact46.sh` in this directory. The script builds from source, checks the full [SeventyThree dependency closure](../../results/disjoint-g73-kernel.log.gz), then checks each of the four extra modules using the same inherited objects. The [incremental transcript](../../results/disjoint-exact46-kernel.log.gz) loads all 494 previously checked libraries at the same paths plus four. It checks only the four additional modules. Their [object hashes](../../results/disjoint-exact46-objects.csv) and the [279 inherited project hashes](../../results/disjoint-g73-objects.csv) match a separate build. For a single recursive invocation in the resulting build directory use

```bash
coqchk -bytecode-compiler yes -Q coq Sunflower -Q research/mean42/proof '' -Q research/mean42/search/disjoint '' Exact46
```

[13 closed statements](../../results/disjoint-exact46-review.txt) · [Six rejected mutations](../../results/disjoint-exact46-tests.txt) · [Price and local checks](../../results/disjoint-exact46-counts.txt) · [Record verifier](review_exact46.py)
