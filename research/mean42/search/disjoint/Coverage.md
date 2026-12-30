# Closing the intersecting branch

The later [11213](Seven.md) and [11222](Six.md) arguments narrow the eight choices below to six.

[Coverage13.v](Coverage13.v) proves the following statements over the original family definitions.

* Every regular family of 13 triples in which each member is disjoint from at most six members is listed up to a bijective relabeling in the [guarded table](Guards13.v).
* Every intersecting regular family of four-sets has size at most 34 (iota34).
* Every regular family F of 69 four-sets admits one of the eight cycle types of [NineSeeds.v](NineSeeds.v), with the trace constraints, and every member has at least 19 disjoint neighbors (eight69).

For the second conclusion, an intersecting family of size at least 35 would contain one of size 35. [The guard argument](Thirteen.md) then yields a 13-triple family evading every record. The first conclusion contradicts this. Applying the same coverage theorem in remaining69 gives the third conclusion. The bound of 68 still requires a cycle argument.

## Exhaustion without a trusted generator

Choose the least sorted sequence of row masks under relabeling, using the census library. [CensusNode](CensusNode.v) transports the degree bound. The least sequence has least prefixes by MinK_parent. Its initial labels have no gaps by MinK_no_gap. Thus the next triple can use only old labels and an initial segment of at most three new labels. The precomputed pools in [CensusStep](CensusStep.v) have a general fallback, so no maximum support is assumed.

[CensusAdvance](CensusAdvance.v) proves completeness of the increasing extension test. A genuine prefix cannot create a sunflower, miss a row already at disjoint degree six, or have a new row missing seven old rows. [CensusWalk](CensusWalk.v) proves that screening preserves the least sequence. Each nonzero instruction decodes to a proposed permutation. The checker verifies both that it is a permutation and that it strictly improves the sorted sequence before it can discard a child. Missing instructions keep children. The C++ search for instructions may be incomplete.

The first batch reaches depth five. Eighteen more batches continue those 181 nodes through depth thirteen. [CensusPaths](CensusPaths.v) proves that the combined output covers every eligible input. There are 83 children at the last depth before screening and 46 after. Coverage needs no claim that these are pairwise nonisomorphic.

[Identify](Identify.v) gives a table index and a permutation per leaf. The checker in Coverage13 requires equal list lengths, a valid index, a permutation and exact equality of the resulting sorted key. The proof composes the two relabelings. As a separate cross-check, the executable matcher also maps all 217 table records back to the leaves. Neither of the older rooted searches is required in the coverage proof.

## Replay

Run `bash research/mean42/search/disjoint/fresh.sh` from the repository root with Coq 8.18, Python 3 and a C++ compiler. The scripts orderly.py and identification.py regenerate and compare certificates by default. The coverage_controls.py pairs test removal of a frontier element, an invalid matching permutation, a missing leaf and an attempt to prune with a repeated-label map. Each original must compile and each corrupted equality must fail at conversion.

The files under [results](../../results/) with prefix disjoint-coverage- contain object hashes, the second build record, test counts, theorem types and assumptions, and the compressed recursive coqchk log. The 141 dependency objects were compared against the preceding clean graph build. The 26 new objects were independently compiled and compared byte for byte before review.
