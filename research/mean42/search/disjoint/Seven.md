# Seven cycle choices at order 69

The subsequent [11222 argument](Six.md) narrows this list to six.

[Seven69.seven69](Seven69.v) assumes only regularity of a family of four-sets and length 69. It gives disjoint degree in [19,34] at every member and the following existential conclusion. There are five members in cyclic intersection order with shape, up to rotation and reflection, in

    11111   11112   11113   11122   11212   11222   12122

Each family member misses at most two of these five and has between two and four points in their union. The upper degree bound follows by applying [iota34](Coverage13.v) to the intersecting family of rows missing a given row. The lower bound uses [meeting50](Graph50.v). The remaining premise of via_seven is to rule out a regular family of 69 with this cycle and these degree bounds. This leaves GAtMost 4 68 open.

## The change from eight to seven

Assume there is no cycle among the seven. The preceding reduction supplies a cycle ABCDE of type 11213. [SeventhChoice](SeventhChoice.v) checks both orientations and all starting positions. In the following explanation we name its points as in the earlier [integer calculation](Slack.md).

    A = {0,5,6,7}       B = {0,1,8,9}       C = {1,2,3,10}
    D = {2,3,4,11}      E = {4,5,6,7}

[CutFour](CutFour.v) keeps just the rows missing at least one of A,B,C,D. This preserves all five seeds and the disjoint neighborhoods of the first four. Write G for this subfamily. No row of G hits all four.

The following are upper bounds on the number of rows in G disjoint from the named pair. They follow from a replacement cycle and the codegree bound of two for a triple.

* **C,D at most two.** A replacement for A must share at least three points with B or E. Otherwise the new shape is among the seven. The triple E minus D already occurs in A and E. Only A of these misses D. The triple B minus C can occur in just one further row besides B.
* **B,C at most one.** A replacement for E shares at most two points with D and so needs three points of A. The triple A minus B occurs already in A and E, leaving E.
* **A,B at most six.** A replacement for D must contain 4, the sole point of E outside A. It also contains at least two of the three points of C outside B, since one gives the forbidden shape 11113. There are three pairs and two slots per resulting triple.

These statements are proved in [CornerCount](CornerCount.v), [Tip](Tip.v) and [SixBound](SixBound.v). The other three pairs among A,B,C,D cannot have a common disjoint neighbor. Counting misses, the sum of these four disjoint degrees is at most |G| + 9.

## Why B meets at most 47 rows of G

For a point x of B let the singleton cell consist of the rows meeting B exactly at x, with x removed. Write X for the support of these triples and s for their number. Suppose s is at least nine. The earlier census and design lemmas give six support points and coverage of every pair of them.

[Bare](Bare.v) proves that a singleton row missing A before removal of x must meet D at least twice. If it misses E as well, replace C to see this. If it meets E, it contains 4, and meeting D only there would make a sunflower with D and E.

X meets A. If x belongs to A, use A itself. Otherwise choose two support points outside D and realize their pair. The restored row has only one remaining place for D and must meet A. Now [ThreeTips](ThreeTips.v) shows that X avoids the common points 2 and 3 of C and D. Pairing either with a support point of A would hit all four seeds. Also x cannot be 1, because C would put 2 and 3 in X.

Consequently each triple meets {10,4,11} unless its restored row is A. This uses the C,D replacement above. [MustTip](MustTip.v) shows that all three points are in X if x is outside A or s is at least ten. If at most two were in X, few_hit gives a triple avoiding them. When x belongs to A and s is at least ten, one can require this triple to include a point outside A and the two points. This rules out the exception A.

[SplitPair](SplitPair.v) checks in the triple census that there is then a triple containing 10 and exactly one of 4,11. Its restored row hits B,C,D and so misses A. It meets D only once, a contradiction. Thus s is at most eight except at 0 where it is at most nine. [Limited](Limited.v) uses the checked [local score](FortySeven.v) and [Row47](Row47.v) to bound all meetings at B by 47.

Subtracting at least |G| − 47 misses of B from the four-degree sum leaves at most 56 for A,C,D, contradicting their combined minimum of 57. This proves that any occurrence of 11213 at order 69 forces another choice among the seven. It does not forbid coexistence with that choice.

## Validation

Run `bash research/mean42/search/disjoint/fresh.sh` at the repository root. The disjoint-seven files under [results](../../results/) contain the object manifest, rebuild record, printed assumptions, recursive kernel log and paired control results. The 47 threshold is checked on a compatible profile attaining that relaxed score. Lowering it to 46 fails. Replacing a required triple in a design by a repeated row breaks the split test. A 11111 cycle passes the choice test and the 11213 cycle fails it. The split predicate alone is weaker than a test for being a valid design. For example duplicating mask 44 in place of 49 in the nine-row entry still passes the split test. Validity and coverage come separately from the census.
