# Identifying a shared completion graph at a row

For points x,y the edges of the graph G are the pairs left after
deleting x and y from each row containing both. Take an ordered edge
(a,b) in G. Its other neighbour at a, if present, is the point that
can replace b in the row. The analogous neighbour at b can replace a.

[GraphFlags.read_pair](GraphFlags.v) proves the following for every
regular four-uniform family. No degree, support or family size
restriction is required. The report

* number of edges,
* degree of the other neighbour at a, with 0 for absence,
* degree of the other neighbour at b, with 0 for absence,
* whether the two endpoints have a common neighbour

determines the graph up to a relabelling that sends a to 0 and b to 1.
The theorem supplies a bijection of the point names and a unique
matching entry in a [list of 25 types](PairTypes.v). An edge is
represented by the sum of the two powers of two at its endpoints.
The names of unused support points play no role. A pair of codegree
zero has no distinguished edge and is handled separately.

To prove coverage, [RootPairs.v](RootPairs.v) takes the star at y in
the link at x. All its triples contain y, so it is an intersecting
sunflower-free triple family. This gives a chart from the old census.
[Anchored.v](Anchored.v) verifies an actual permutation for every
ordered edge in each relevant chart and checks that the descriptions
separate the types. The final transfer proves that the degrees and
common-neighbour indicator are computed correctly on the original G.

## Why the extra bits matter

All graph degrees are at most two. Knowing which replacements exist
and whether they coincide leaves two further yes-or-no questions.
Does the first replacement have degree two? Does the second? A
four-cycle and a five-vertex path rooted at an inner edge can have
identical old data. The two reports can be (4,2,2,false) and
(4,2,1,false), respectively. The [paired tests](check_pair.py) exercise
that distinction. All [six statements](../../results/short-pair-assumptions.txt)
are closed under the global context.

The [independent computation](pair_roles.py) compares the reports with
minimization over every relabelling away from the two endpoints.
It also directly checks all 287 simple graphs with edge 01 on six
labelled vertices, maximum degree two and no three disjoint edges.
Either omitted bit causes collisions. This finite control is independent
of the Coq coverage argument.

[Local comparison counts](../../results/short-pairs.txt) use each ordered
incidence once per representative, including all permutations of each
triple. The split side uses catalogue blocks of size at least three.
The two high exceptional sides use the six and three whole links.
For example, split versus degree 16 gives 125,744 matches of codegree,
53,824 on adding immediate replacement data and 25,600 on adding the
two bits. For 16 versus 16 the last two counts both equal 26,016.
These figures count choices of two local incidences. Matching the
whole graph for this pair cannot ensure that all other common points
have one consistent naming across the family. No profile exclusion
uses these counts. Run `python3 search/small/pair_roles.py` from
`research/mean42` to reproduce them.
