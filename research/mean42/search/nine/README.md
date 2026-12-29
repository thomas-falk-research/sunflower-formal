# Exceptional roots at degree 16

Run `bash search/nine/roots.sh` from `research/mean42` after the baseline build.
`FivePatterns.roots16` applies to **every** incident row at an exceptional
point of degree 16 in a regular family of four-sets.

Write the other three points in some order. Record a zero for each absent
replacement and name the exterior replacements in order of first appearance.
Alongside these names record the number of rows intersecting the given row
in exactly the centre and the corresponding point. Up to simultaneous
permutation and renaming, the possibilities are

| Exterior names | Pair counts |
|---|---|
| 1,0,0 | 0,3,3 or 1,3,3 |
| 1,1,2 | 1,1,2 or 1,1,3 |
| 1,1,1 | 3,3,3 |

`Names3` constructs the dictionary including coincident names. `Project3`
embeds its compulsory rows and all four remaining cell demands in the real
link. `Quick` proves equivalence to the existing slot search. `Term`
tests disjointness in a completed link, so an extension that only splits
cannot witness exceptionality. A task returning true excludes an exceptional
extension. The generator uses previous search counts only for load balancing.
`Shape` and `FivePatterns` check the coverage of the 105 tests in Coq,
using all six orders and the bound of eight on disjointness at a root.
