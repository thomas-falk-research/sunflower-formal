# What the external review changes

The review identified [the correct sunflower checkpoint](https://github.com/thomas-falk-research/sunflower-formal/commit/415c79ab089e70ef44746bd70520d78d5627ba73) after its opening reference to an unrelated project. This assessment concerns that checkpoint and the results added after it. It addresses the claims that affect the research choice. It is not an independent certification of the reviewer's entire bibliography.

## Which problem has moved?

For a fixed petal count r, the general conjecture asks for one constant working at every rank. The [OpenAI Lean statement](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L39-L48) chooses C after r and **before** the uniformity, ground type and family. That is the general fixed-petal conclusion for uniform families. For sets of size at most k one may pad each set to size k with its own private points, preserving every pairwise intersection. The [release notes](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/An-exponential-bound-for-sunflowers-November-24-2026/README.md) distinguish the paper's dependence on r from the existence theorem in Lean. This assessment checked the source statement and the stated scope. It did not rebuild Lean or determine the status of peer review.

The [main README](https://github.com/thomas-falk-research/sunflower-formal/blob/daee186ad4f28b7ee6006cdca1749c5b76534dad/README.md#L27-L38) describes an older state. The reviewed research branch already contained [Tensor.md](https://github.com/thomas-falk-research/sunflower-formal/blob/415c79ab089e70ef44746bd70520d78d5627ba73/research/mean42/search/disjoint/Tensor.md), a conditional numerical specialization of that external paper. It was never part of the Coq proof. Even a uniform upper bound with base √10 would only give 100 at rank four. Conversely a result at rank four alone supplies no bound uniform in rank.

The finite problem is the maximum g(4) for three petals. Its lower construction has 54 members. [Babanskyy's manuscript and companion](https://github.com/aconsciousfractal/Four-Uniform-Three-Sunflower-Bound/tree/90c03c79bcf44eb8f61dff1b86091b822cc4cd3c) report 68. The [declared dependencies](https://github.com/aconsciousfractal/Four-Uniform-Three-Sunflower-Bound/blob/90c03c79bcf44eb8f61dff1b86091b822cc4cd3c/proof/DEPENDENCIES.md) and README identify the external intersecting bound 27 and Jin's strict graph theorem. The companion says it does not rerun the external calculation of 27. I checked these statements and have not reproduced that proof. No result here establishes priority, improves on 68, or determines the exact value.

## What was solid at the reviewed checkpoint?

The diff against daee186a under research/mean42 contained 1,047 added files, 111,352 lines and 401 Coq sources. The object and report inventories through WidthTwo matched the 437 recorded closed assumption queries. File counts measure work product. The mathematical results to track are these.

* The [mean of 48](../../proof/Transfer48.v), [maximum of 50](Graph50.v) and [intersecting cap of 34](Coverage13.v) are unconditional. The reviewer correctly derived 82, which deserved to have been reported directly. The branch's conditional 74 requires a bound of 27.
* [Three69](Three69.v) and [Selected69](Selected69.v) guarantee that a witness can be chosen among three cycle types. This existential conclusion alone does not forbid every occurrence of all other types in a family. Two earlier types, 11113 and 11122, also have union size 13, just like 11212.
* The new results [80](Eighty.md) and [79](Path79.md) use those unconditional numerical estimates. They do not require the expensive three-type calculations or a bound of 27. The new [circuit inequality](PathCut.v) applies to all five-cycles. A graph passing it at order 69 is included as a negative control.

## What the percentages conceal

The [five-subset counts](Heavy.md) are for one marked pair at a time with ten available exterior labels. The ratio 1,870,567,693 / 3,746,679 is about 499.3. These are raw counts before choosing a representation, imposing global compatibility and removing symmetries. There is no common denominator for the total work or the fraction of a mathematical argument remaining. The 684 survivors have a specified marked pair and load five. They do not constitute a residual list for the whole type. Likewise a small margin in a tested example of a deletion rule gives no asymptotic trend by itself.

[price_limit.py](price_limit.py) tests one 11212 planting with two exterior triangles. Its trace 36 meets the five seeds with multiplicities (1,0,1,1,1). It misses only the second seed, so it is outside every common-miss pair class. The 69-element relaxation vector passes the specified direct prices but includes the disjoint masks 225, 282, 7172. This locates the missing simultaneous-row constraint. It says nothing conclusive about stronger linear programs.

## Next decision

For the stated goal of an unconditional 68 in Coq, prioritize simultaneous restrictions on actual groups of rows. At 79 rows the bound of 50 gives minimum disjoint degree 29. The eight-vertex step would give 232 against 237, leaving five units of slack. The four corners would only be guaranteed 32 vertices in total, below the intersecting cap of 34. Resolve those two failures, or bypass the graph completion by finding a four-set obstruction valid for smaller groups. Test any proposal against the 69-vertex control before expanding a search. Measure progress by an improved unconditional bound, an independently reusable theorem or a finite residual with proved coverage.

If the primary objective is a general-rank contribution, the release changes the question. A smaller explicit three-petal constant, a simpler independent proof, or a stronger dependence on r would require a separate general-rank argument. No such improvement is claimed here.
