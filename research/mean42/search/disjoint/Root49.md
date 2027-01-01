# Testing equality in the fifty-meeting bound

## What is proved at the search checkpoint

* [RootTable49.v](RootTable49.v) and [RootShapes49.v](RootShapes49.v)
  prove that every root meeting 50 members of a regular four-uniform
  family (itself included) admits one of **21** ordered vectors of
  singleton and pair counts. The root can be permuted. We discard
  constraints on the equality of exterior labels of its triple cells.
* [RootSearch49.v](RootSearch49.v) proves by computation that
  `search49 = true`. It chooses the occupied triple cells, then
  processes traces 23, 13, 12, 03, 02, 01. For each cell the search
  reuses a subset of known exterior points and gives fresh points
  consecutive labels. It tests for sunflowers and for pairs meeting
  only in a root point whose singleton count is at least eight.
* [RootEnds49.v](RootEnds49.v) and [RootSound49.v](RootSound49.v)
  prove that either terminal test implies a contradiction for any
  normalized root with the indicated counts and any represented base
  of actual rows meeting it at least twice.

To combine these facts one still needs to prove that the search
represents every actual family through all its steps. **This checkpoint
alone does not prove the meeting bound of 49.**

## Why the terminal tests work

If both exterior points of a complementary pair row occur in other
multi-point rows at each of two large singleton cells, separation in
the links keeps both points out of both singleton supports. The
forced-hit bound then gives overlap six, hence equal supports.
Two such equalities on three large cells force three equal supports.
This contradicts the triple-overlap bound when one cell has size ten.

The other test covers all still possible rows of singleton cell 0
by triples consisting of 0 and a pair of exterior points. Each triple
costs two by the codegree bound, reduced to one when an already known
row uses it. Charging a row more than once can only increase the bound.
The projection proof allows the singleton row to use additional fresh
points. A successful cover costs strictly less than the required
cell size.

## Independent diagnostics

Run `python3 root49.py` and `python3 check_root49.py` from this
directory. The first compares the [saved bases](../../results/disjoint-root49.json)
with an enumeration by whole cells. Among 255 triple assignments across
21 shapes, ten shapes have surviving bases. Of 54 saved records, 46
use covers and eight use support equalities. The second derives
the shapes from 219 labeled records (24 classes before discarding
triple data), adds rows individually, and compares exterior incidence
patterns up to renaming. Repeated paths and repeated labelings have
different multiplicities in the two searches. Neither Python program
is a Coq premise.

* [Independent search and four mutations](../../results/disjoint-root49-tests.txt)
* [26 assumption reports](../../results/disjoint-root49-review.txt)
* [Joint import](../../results/disjoint-root49-joined.txt.gz)
* [Object hashes](../../results/disjoint-root49-objects.csv)
* [Recursive kernel log](../../results/disjoint-root49-kernel.log.gz)
* [Record checker](review_root49.py)

## Subsequent proof

[Meeting49.md](Meeting49.md) supplies the missing representation
argument and obtains the unconditional maximum of 49.
