# Reducing a meeting of 47 to 123 shapes

For a family of at least 72 distinct four-sets without a three-petal sunflower, choose any member R meeting exactly 47 members, including itself. [Shapes47.v](Shapes47.v) proves that its four singleton counts and six pair counts, after ordering R, belong to [this list](TopPair47.v). At order 74 the existence of such a member follows from [Window69](Window69.md). The existence statement at order 74 alone does not exclude that order.

Write x and y for two singleton counts of size at least 9, with x ≤ y. Write L for the sum of the complementary singleton counts and their joint pair count. Precisely L rows meet R but avoid the two selected points. Including rows disjoint from R gives at least 25 + L such rows. For these pairs [Link47.v](Link47.v) verifies the following prices on every possible overlap of the two exterior triple systems.

| x, y | Plans | Maximum price for all rows | Maximum for traces of size ≤ 3 | Maximum for nonempty traces | Exclude when L ≥ |
|---|---:|---:|---:|---:|---:|
| 9, 9 | 411 | 33 | 14 | 2 | 15 |
| 9, 10 | 59 | 31 | 12 | 1 | 13 |
| 10, 10 | 18 | 30 | 10 | 0 | 11 |

Each plan uses one of the three columns. The last column forces more than 33 rows and too many short traces for the first two alternatives. In the third, the extra witness from [Extra69.v](Extra69.v) saves a row from the bound of 34 plus the nonempty trace count. The proof uses the verified covers and rechecks prices. It does not assume that any supplied cover is optimal.

## Independent checks

- Run `python3 check_shapes47.py` for the [price and count replay](../../results/disjoint-shapes47-counts.txt). Of 176,100 labelled count records, the first applicable pair removes 17,395, 78,500 and 79,043 respectively. The other 1,162 give 123 shapes under relabelling. These are candidate counts, not counts of families.
- Run `python3 exterior47.py` for an [external cross-check](../../results/disjoint-shapes47-exterior.txt) using the larger Frontier73 table at the order-72 demand. The search examines 15,911 bundled bases and 5,875 signatures. Local covers reject 5,851. The remaining 24 in 18 shapes fail the pair test. This computation is separate from the Coq shape reduction.
- Run `python3 review_shapes47.py` with optional `--rebuilt /path/to/build` to compare the [14 assumption reports](../../results/disjoint-shapes47-review.txt), [four rejected mutations](../../results/disjoint-shapes47-tests.txt), [266 project objects](../../results/disjoint-shapes47-objects.csv) and [481-library recursive kernel check](../../results/disjoint-shapes47-kernel.log.gz). The build path is the directory containing coq and research.
