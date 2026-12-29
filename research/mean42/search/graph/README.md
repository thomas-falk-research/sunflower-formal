# Completion graphs on the named support

[The global integer model](labelled.py) extends [the labelled model](../named/model.py).
It keeps all 3,060 row selectors, 153 pairs, 816 triples, exact ordered
meetings including the diagonal, both directions of the exceptional predicate
and separation for every sunflower core. The threshold is 2,899. No
condition is placed on the number of all-exceptional rows.

For every pair x,y choose an entry of the [checked table](../small/PairTypes.v)
or code 0 for an empty graph. Give six distinct names from outside the pair
to the six available vertex positions. For every active edge ab in the table
require the selector of {x,y,name(a),name(b)} to be one. Inactive positions
look up a diagonal entry, fixed to zero. The entry's edge count equals q(x,y).
Injectivity and the count force equality with the entire graph of selected
rows through x,y. In particular, both endpoints and all four links of each
selected row see the same selector. For a real nonempty graph take any edge
in increasing order, apply [GraphFlags.read_pair](../small/GraphFlags.v)
and pad unused positions arbitrarily. The other ordered roots can be read
from the very same edges. There is enough room on a support of size at
least eight. Sorting the two distinguished labels loses no graph.

For each exceptional point of degree 15 or 16 impose the histogram of
unpointed graphs, including empty graphs, of one of the six or three
[representatives](../zero/RepData.v). The shared pair variables retain
the identities of all the neighbours. A profile orders the eleven
exceptional names first and sorts both groups by degree. This just chooses
a bijection from each of the eight classes to its interval of names.
The search is exploratory. No proof depends on symmetry breaking, lazy
separation, solver status or completeness of the implementation.

## Reproduction

Run from research/mean42 with Python assertions enabled and OR-Tools 9.15.

```sh
python3 search/graph/controls.py
python3 search/graph/labelled.py /tmp/graph-run.jsonl
```

Use a fresh output path. The 121 profiles are read in order from the
[prior list](../../results/short-remaining.csv). A single worker uses
seed 4269 and a 25 second limit per profile. Preprocessing and teardown
can make observed wall times larger. The initial model digest excludes
profile assumptions. The run keeps any separated valid cuts across cases.

The [solver controls](../../results/graph-controls.txt) pin the root at
01 for all simple graphs on six labels containing 01 with maximum degree
two. They exercise the same lookup and injection code as the large model.
The complete model also recovers the four fixed families, rejects a wrong
completion at unchanged q and separates a disjoint triple of rows.
