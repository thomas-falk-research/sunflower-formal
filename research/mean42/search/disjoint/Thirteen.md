# The intersecting 35 and a list of 13-triple systems

[Residual13.remaining69](Residual13.v) gives two alternatives for a regular family of 69 four-sets. One is a regular family of 13 triples, each missing at most six others, escaping the list in [Guards13.v](Guards13.v) even after relabelling. The other is the [eight-cycle alternative](Reduction.md#reducing-the-choice-to-eight-cycles) with minimum disjoint degree 19. A regular family here consists of distinct sets of the given size with no sunflower of three distinct members.

**Status.** Coq proves the reduction and excludes all 217 listed records in the intersecting branch. Two executable searches agree on the list. Neither search has a Coq proof of coverage. The exact outstanding statement is the first premise of Residual13.via_coverage_and_eight. The second premise excludes the eight kinds of cycle at order 69. The independent [calculation at 11213](Slack.md) narrows the computational extremal choices to seven.

## Why one label suffices

Take an intersecting family L of 35. The maximum point x supplied by Short35.intersecting35 has degree d between 13 and 17, and peak at most six. Take the first 13 triples G in the link at x. Taking a subfamily cannot increase the number of disjoint neighbours of a retained triple.

The table supplies a label y for each listed G. Let q be its degree in G. The [guard test](Guard.v) verifies that every transversal on the support avoiding y of size at most four has size exactly four. There are at most q of these transversals. Why this helps follows from two counts.

* Outside the star of x, at most d − q rows contain y. The star already uses y at least q times. All point degrees in L are at most d.
* Any remaining row must meet every member of G by intersection in L. Its restriction to the support of G is a transversal avoiding y. That restriction uses all four points, so the row is completely determined by its restriction. Distinct rows give distinct transversals. There are at most q such rows.

Thus |L| ≤ d + (d − q) + q = 2d ≤ 34. Guard.guarded_subfamily works for any regular subfamily satisfying the test up to bijective relabelling. Guards13.checked13 evaluates the specific table in Coq. Residual13.price13 and Residual13.must_escape put the bound and the first 13 triples together.

## Coverage argument for the executable searches

Choose a triple Y with the greatest possible number p of disjoint neighbours inside G. Peak zero is impossible by TripleCensus.triple_max, since an intersecting regular triple family has at most ten members. At positive peak, the p triples missing Y must be pairwise intersecting or they would form a disjoint triangle with Y. The verified triple census thus gives one of 58 nonempty entries at sizes one through six. Assign labels 0, 1, 2 to Y and shift the catalogue labels by three. These are the only initial labels. In particular there is no support ceiling imposed in the search.

Every remaining triple meets Y in a nonempty proper subset. At each step choose its old labels outside Y and use consecutive fresh labels for the remaining positions. Any completion can be put into this form, by naming unused labels in order of first occurrence. At most two new labels are needed at once. Even the loose bound 3 + 9 + 2·15 = 42 labels for the larger control runs fits a 64-bit mask. Distinctness, absence of a three-row sunflower and disjointness counts at most p are hereditary, so they can be checked after every extension.

1. [order13.cpp](order13.cpp) tries traces in increasing mask order, with all orders inside a trace and all assignments of the root labels. Each extension recomputes the relevant disjoint degrees. The sunflower test requires a point in exactly two of each three distinct rows.
2. [rooted13.cpp](rooted13.cpp) tries pair traces first, then singleton traces by nonincreasing group size after permuting Y. A given pair trace occurs at most once because Y already contains it. For a singleton trace the tails are intersecting pairs. A star of three such pairs is forbidden by the common pair in the triples, so there are at most three tails. Within a group take a remaining triple with fewest new labels, breaking ties by the smallest mask after provisionally naming fresh labels. The next mask must be larger. With no fresh label this follows by minimality. With one, any later choice using the same new label and an old point could have been chosen earlier, and a second fresh label gives a larger mask. With two, every other choice must use at least one further label. The implementation maintains the disjoint degrees incrementally and tests equality of the three literal pairwise intersections.

[The replay](rooted13.py) decodes every output as ordinary sets, checks the input prefix and all triples of rows, and compares both full output sets after normalization. Normalization permutes Y and the fresh labels, retaining the catalogue labels and the catalogue index. It does **not** produce an unrooted isomorphism count. Both implementations use the same verified census and the same first-occurrence principle. Small cases through ten rows include direct enumeration on fixed ground sets, with 13 positive and two negative jobs. Comparing the exact generated rows and the first successful y against Guards13.v prevents silently replacing the table by a shorter one. An absent label fails on every record. [The compiler control](guard_controls.py) also makes that change to the first record in Coq.

| Size | Grouped outputs | All-order outputs | Common normalized records |
|---:|---:|---:|---:|
| 13 | 411 | 6,793 | 217 |
| 14 | 30 | 942 | 21 |
| 15 | 0 | 0 | 0 |
| 16 | 0 | 0 | 0 |
| 17 | 0 | 0 | 0 |

The size-13 records split as 37 at peak five and 180 at peak six. The larger sizes are controls only. See [the search log](../../results/disjoint-rooted13.txt). The direct earlier degree-16 through 18 enumeration in literal.py also reproduces its stored output.

## Reproduction

From the repository root run `bash research/mean42/search/disjoint/fresh.sh` with Coq 8.18.0, Python 3 and a C++17 compiler named g++. The two native searches can also be replayed with `python3 research/mean42/search/disjoint/rooted13.py`. No optimizer is required for these tests. The search code is outside the trusted Coq proof. To complete the intersecting branch formally, prove that every eligible G has a relabelling into the displayed table, or give another proof of the one-label bound for all such G.

### Verification record

The [build transcript](../../results/disjoint-guard-build.log.gz) combines clean dependency and graph builds in separate directories. The 88 upstream sources came from 8d25344e, with every source and compiled object compared to the copies used for verification. The 53 graph modules were rebuilt from their final sources. All [141 project digests](../../results/disjoint-guard-objects.csv) matched. The [recursive check](../../results/disjoint-guard-kernel.log.gz) with `coqchk -bytecode-compiler yes` checked 356 libraries including every graph module. The [combined statement audit](../../results/disjoint-guard-all.txt) gives 198 closed assumption reports. These include the [112 reports](../../results/disjoint-guard-review.txt) from the modules added since the 54 checkpoint. The [eight compiler controls](../../results/disjoint-guard-controls.txt) each accept an original test and reject a changed one.

This was a staged replay of the disjointness dependency closure, with Python 3.12.14 and g++ 14.2.0. The two C++ searches were also rebuilt with `-fsanitize=undefined -fno-sanitize-recover=undefined` and reproduced the search transcript byte for byte. The historical degree-band searches outside this proof closure have separate verification records.
