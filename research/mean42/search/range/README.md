# Pricing different exceptional degree distributions

Run from `research/mean42` after the build in `search/nine`.

    python3 search/range/ledger.py
    python3 search/range/review.py

These scripts use only the Python standard library. The first intersects
three integer tests with every entry of the previous ledger and separately
enumerates the ten-exception cases directly from incidence. The second
recomputes all three charges on each of 562 literal links, 95,770 marked
components and the complete space of local row tests. The optional SciPy
discovery step runs with `python3 search/range/optimize.py`. Its output
is immaterial to the proof once A.json, B.json and C.json are fixed.

For a profile h of exceptional counts at degrees 13, 14, 15 and 16
respectively, the three thresholds on 18 points at 69 rows are

| Schedule | 13 | 14 | 15 | 16 | Required sum |
|---|---:|---:|---:|---:|---:|
| A | 960 | 1680 | 1500 | 1200 | 14400 |
| B | 330 | 1020 | 990 | 1120 | 10080 |
| C | 960 | 1540 | 1692 | 1200 | 14400 |

All schedules use 600 times the excess degree above 14. B reduces the
target by 120 per split component. Since a split link has two components,
subtract 240 at every point and adjust each exceptional coefficient by
the same amount. A and C allow a zero fee on exceptional degree-16
incidences. All-exceptional rows are included. Their minimum total fee
is zero. The earlier inequalities with positive fees still apply.

`Remaining.membership` proves that regularity, 69 rows, 18 support
points, the degree band, exactly ten exceptions **and these three
inequalities** imply membership in `remaining10`. Its length is 20.
The finite list uses the identity that the total degree deficit below
16 equals 12. The four counts in each group are nonnegative and sum to
10 and 8. Eliminating the last exceptional count and the last two split
counts leaves five integer indices. No optimality or feasibility claim
about an individual profile follows from list membership.
