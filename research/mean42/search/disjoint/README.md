# Disjointness graph at 69 rows

Run `bash search/disjoint/check.sh` from research/mean42 after compiling the main proof dependencies through Energy. The top-level check also calls this test. Coq 8.18.0 is the reference toolchain.

For any family F of 69 distinct four-sets with no three-petal sunflower, `edges69` proves at least 1450 ordered disjoint pairs. `graph69` proves an intersecting subfamily of size 30 or a closed disjoint walk of length five. No restriction on point degrees, support or intersection number is assumed. In a loopless triangle-free graph this walk is necessarily an induced cycle. The formal classification of that cycle is a separate step.

The argument partitions at a maximum-degree vertex. Under the negation of both alternatives let X and Y be its first and second neighbourhoods, and Z the remainder. Both neighbourhoods are stable. Every edge touches Y or stays in Z. For maximum degree d equal to 22 or 23 this bounds twice the edge count by 1402 or 1436 respectively. For d at least 24 the stable subsets of Z have size at most k = 29 − d, yet |Z| ≥ 11 + k. The recursive bound in `small_order` deletes a vertex and its neighbours, and `residual` uses a second partition when the degree in Z exceeds two.

This is a necessary condition on a counterexample. Neither branch has been eliminated.
