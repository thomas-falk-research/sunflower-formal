# An unconditional bound for four-sets

[Eighty.v](Eighty.v) proves `g4_80 : GAtMost 4 80`. Thus every family of at least 81 distinct four-element sets has a three-petal sunflower, allowing the empty core. There is no restriction on the support, the point degrees or the number of exceptions. This is an upper bound. The value 68 remains a separate target.

The external review pointed out the immediate bound 82, now [g4_82](Eighty.v). A row meeting at most 48 members exists by [root48](../../proof/Transfer48.v). Its disjoint neighbors are intersecting and number at most 34 by [iota34](Coverage13.v).

## Why 81 rows are impossible

Take exactly 81 rows. Write d(v) for the disjoint degree of v. Three mutually disjoint rows are forbidden. Every row meets at most 50 rows, including itself, by [meeting50](Graph50.v), and the average is at most 48 by [average48](../../proof/Transfer48.v). Put s(v) = d(v) − 31. Then

    0 ≤ s(v) ≤ 3,     Σ s(v) ≥ 81(81 − 48 − 31) = 162.

Take a five-cycle from any 69-row subfamily by [eight69](Coverage13.v), then consider **all** five-cycles in the 81 rows. Order a, b, c, d, e by intersection, so a is disjoint from c and d. A row has at most two disjoint neighbors on the cycle. If it has two they are consecutive in this order. Write h(v) for the number of these neighbors and S for the sum of s over the cycle. Double counting gives

    Σ (2 − h(v)) = 2·81 − 5·31 − S = 7 − S.

Choose a cycle of maximum S. A row disjoint from c and d can replace a. Its surplus is at most s(a). All such rows meet both b and e. Since b and e are disjoint, their disjoint neighborhoods are disjoint. Hence at most 81 − d(b) − d(e) ≤ 19 rows can replace a, counting a itself. Rotate for the other four positions. The remaining rows have h ≤ 1, so each has surplus at most 19(2 − h). This gives

    Σ s(v) ≤ 19 S + 19(7 − S) = 133 < 162.

The formal proof uses descent on integer upper bounds for S. A cycle attaining a bound contradicts the preceding inequality. Starting at seven, eight steps would force S ≤ −1.

## Scope and replay

A triangle-free graph with five independent groups of 16, complete between consecutive groups in disjointness order, has disjoint degree 32, independence number 32 and mean meeting count 48. The graph estimates above therefore allow order 80. No realization by four-sets is asserted.

From the repository root run `bash research/mean42/search/disjoint/fresh.sh --bound` in a clean checkout with Coq 8.18.0 and Python 3. This rebuilds through Coverage13 and runs [bound_review.sh](bound_review.sh), including recursive kernel checking. The no-argument version covers the larger graph program. [eighty_check.py](eighty_check.py) independently tests all 32 hit patterns, the charging arithmetic, and the graph example.

The later [bound of 79](Path79.md) is now included in the same replay. The [assumptions](../../results/disjoint-eighty-assumptions.txt) and [recursive kernel record](../../results/disjoint-eighty-kernel.log.gz) are for Eighty and its dependencies. The run used Coq 8.18.0 with OCaml 4.14.1, recursive coqchk with the bytecode compiler enabled, and existing dependency objects checked against the preceding inventory. It covered 381 libraries in about 307 seconds. No external bound of 27, external graph theorem or oracle was added. No claim of priority is made.
