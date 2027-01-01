# The maximum of 49 meetings is sharp

[Meeting49.meeting49](Meeting49.v) and [Sharp49.impossible48](Sharp49.v)
settle the best uniform upper bound on the number of members meeting
a fixed member of a sunflower-free family of distinct four-sets.
It is **49**, counting that member. The proof allows arbitrary support.

## The example

Use the root {0,1,2,3}. Add the four rows obtained by replacing 0 or 3
by 4 or replacing 1 or 2 by 5, one replacement per row. Add {1,2,5,x}
and {0,3,4,x} for x in {6,7}. The other 40 rows use the following
ten triples on six points, written as strings of digits.

    012 013 024 035 045 125 134 145 234 235

Translate all triples by 8 and attach either 0 or 3 to each. Translate
the original triples by 14 and attach either 1 or 2. Take both choices
of attachment in each case. This makes 49 rows on 20 points.

The Coq proof checks uniformity, set-distinctness and absence of
a sunflower using the reflected tests. The root meets every member.
The independent [set calculation](sharp49.py) matches the rows
[printed by Coq](PrintSharp49.v), examines all 18,424 triples of
rows and gives the meeting distribution below.

| Meetings | Rows |
| ---: | ---: |
| 26 | 40 |
| 28 | 4 |
| 39 | 4 |
| 49 | 1 |

## Why this example cannot grow

Every two-coloring of the six points has a monochromatic triple.
Consider a new row W missing the root. Color the points of a translated
system by membership in W. If W contains a triple, its two attached
copies and W form a sunflower with that triple as core. Therefore W
misses some triple in each system. Their attachments at 0 and 1 and
W are pairwise disjoint, another sunflower.

[Twin49.twin49](Twin49.v) proves the argument for arbitrary repeated
systems with the coloring and disjointness properties.
[Lock49.locked49](Lock49.v) applies it to this example.
The bound of 49 meetings rules out any additional row meeting the
root. The [joint import](../../results/disjoint-sharp49-joined.txt.gz)
typechecks both the conjunction of the sharp bounds and the application
of `size_lock49` to `meeting49`. The formal inclusion in this last
statement uses the listed representatives of the witness.

Independently, a new row has one of 6,147 possible traces on the support
after removing the 49 existing rows. Unused places can be filled by
distinct fresh points since intersections with old rows depend only
on the trace. Direct checks find a sunflower for all 2,517 disjoint
and 3,630 meeting extensions.

This settles the universal maximum-meeting question. It leaves open
whether *some other* 49-meeting configuration can occur in a family
of 76 rows. Ruling that out would raise the minimum disjoint degree
at order 76 from 27 to 28. In the [arithmetic tests](g76.py) this
higher floor alone eliminates all 1,190 eligible five-group profiles
at that order. No such restriction is used in the [proof of the
bound of 76](Bound76.md).

## Reproduction

Run `bash source_sharp49.sh` for a fresh build through Lock49,
a recursive kernel check, assumption reports, enumeration and
two negative controls. For the optional object comparison use
`python3 review_sharp49.py --rebuilt DIR` on the printed directory
with Coq 8.18.0 and OCaml 4.14.1.

* [Kernel log](../../results/disjoint-sharp49-kernel.log.gz)
* [14 closed assumption reports](../../results/disjoint-sharp49-review.txt)
* [Three object hashes](../../results/disjoint-sharp49-objects.csv)
* [Extension tests and negative controls](../../results/disjoint-sharp49-tests.txt)
