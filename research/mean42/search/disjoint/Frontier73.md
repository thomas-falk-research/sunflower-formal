# External test of the 73-row case

**Later local proof.** [Three small configurations](Local46.md) suffice for every case that required assigning labels to the base in the experiment below. Coq checks the local bounds. The coverage calculation is still external.

**Subsequent proof.** The [size-dependent bound](Window69.md) excludes
48 and 49 meetings at this order in Coq. [Exact46](Exact46.md) excludes
47, leaving the score-46 line of the table below. The text records the
earlier external computation for all four scores.

The [proved graph reduction](Frontier74.md) forces a meeting score of at
least 46 in any 73-row sunflower-free family of distinct four-sets.
[Meeting49](Meeting49.md) bounds it above by 49. The experiment below
finds no surviving record at those four scores. The [unconditional Coq bound of 73](Bound73.md) uses a smaller set of pair certificates checked in Coq. The 73-row exclusion below remains an external result.

## Starting data and projection

[PrintPair46.v](PrintPair46.v) prints the 72 catalogue entries and 31,532
count profiles with room for at least 46 meetings. The Python checker
compares every entry and profile against a separate generator before
enumerating singleton losses. Counts include the root.

| Score | Labeled records | After trying all usable pairs | Shapes for exterior enumeration |
| --- | ---: | ---: | ---: |
| 49 | 33,088 | 0 | 0 |
| 48 | 80,895 | 4 | 1 |
| 47 | 176,100 | 77 | 8 |
| 46 | 350,235 | 662 | 55 |

The counts are relaxed local records. Different rows of the table can
describe different roots in one putative family. The test starts afresh
at order 73 and uses no exclusion at order 74.

## Bounds from two singleton groups

Use the notation of the [order-74 test](Frontier74.md). Choose any two
root points a,b with at least seven singleton rows each and at least nine
on the larger side. The remaining root points are c,d. Let V be the rows
avoiding a,b and L = s_c + s_d + p_cd. Exactly L members of V meet the
root, and |V| = L + 73 − m for root score m. Write A,B for the two chosen
groups of exterior triples, with joint support S.

The catalogue gives 25 pairs of types, allowing equal types. A placement
is a partial injection from the labels of the second support into the
first. Unmatched labels are fresh and distinct. Acting on both sides by
automorphisms of their triple systems gives 12,147 orbits. The replay
checks disjointness of the represented orbits and their total size,
430,399, by summing the number of injections of every possible rank. The
fixed first group can have seven labels and the second has six.

For each placement the certificate records four upper bounds on |V|, L,
p_cd and max(s_c,s_d). The sentinel 100 disables a test. A trace on S is
eligible only if it passes the cross-group sunflower test. As before, the
cost of a collection of traces is the sum of residual codegree bounds of
its inclusion-minimal elements, when it does not contain the empty trace.

1. For each triple x of A, the attached row X consists of a and x.
   [MissTickets.two_group34](MissTickets.v) with S specialized to x bounds
   |V| by 34 plus the cost of eligible traces meeting x, less the number of
   triples of B missing x. The latter give known disjoint neighbors of X
   outside V. Try every x on both sides, exchanging a and b when needed.
   When the empty trace fails, also use the cost of all eligible traces.
2. If the empty trace fails, traces of size at most three bound L, and
   those of size at most two bound p_cd.
3. If no trace has size at most two, every exterior triple at c or d lies
   wholly on S. Within either singleton group these triples are distinct
   and pairwise intersecting, since a disjoint pair and the root would be
   a sunflower. The generator uses a clique search. The replay instead
   branches by deleting one endpoint of a disjoint pair.

A pair rules out a record only when **every** placement fails at least one
demand. The retained 743 records yield 64 shapes after relabeling the root
and freeing the triple labels. No assumption that the two largest groups
are the best choice is needed.

## Matching exterior labels

The generator inserts one multi-point row at a time and records its
incidences at each exterior point. It reconstructs the full row set before
identifying equivalent states. It tries 36,271,508 insertions. The separate
replay uses entire pair cells, each a single edge, a two-edge path or a
triangle. It finds 28,450 bases with the same 7,238 distinct signatures
summed over shapes. Both tests discard sunflowers and pairs intersecting
only at a root point with at least eight singleton rows, as in the
[meeting-49 proof](Meeting49.md).

For 7,234 signatures a cover at a single root point already contradicts
its singleton count. The replay tests all triples on the exterior labels
with up to three fresh points. The remaining four signatures all have
score 46. Use root indices 0,1,2,3 and pair order 01,02,03,12,13,23.

| Singleton counts | Pair counts | Placements of groups 0 and 3 still to test |
| --- | --- | ---: |
| 7,7,7,9 | 2,3,2,3,2,2 | 5 |
| 7,7,7,9 | 3,3,2,3,2,2 | 5 |
| 7,7,8,9 | 0,2,2,2,2,2 | 5 |
| 7,7,8,9 | 0,3,3,3,3,0 | 2 |

Each test uses a **single partial injection** between the base exterior
points and the joint support of groups 0 and 3. A branch can be discarded
when the already assigned incidences of an attached triple agree with no
possible trace against the base. At a leaf, all unused labels are distinct
and fresh. Check the whole union for a sunflower. Neither implementation
finds a compatible assignment in any of the 17 tests. A compatible small
base is a positive control.

## Reproduction and scope

[Generator](frontier73.py) · [Replay](check_frontier73.py) ·
[Certificate](../../results/disjoint-frontier73.json.gz) ·
[Run log](../../results/disjoint-frontier73-tests.txt)

From the repository root, set DIR to the build directory printed by
`bash research/mean42/search/disjoint/source_frontier74.sh`. Then run

```bash
graph=research/mean42/search/disjoint
cp "$graph/PrintPair46.v" "$DIR/$graph/"
(
    cd "$DIR"
    coqc -Q coq Sunflower -Q research/mean42/proof '' -Q "$graph" '' \
        "$graph/PrintPair46.v" > exact46.log
)
python3 "$graph/check_frontier73.py" --coq "$DIR/exact46.log"
```

To regenerate the certificate run `python3 "$graph/frontier73.py" --emit`
in a separate checkout and compare the compressed files with Python 3.12.
The two programs share the catalogue, canonicalization routines and
several earlier helpers. Their placement checks, trace cost calculations,
exterior enumeration and final shared-label checks use separate algorithms.

A formal proof would have to cover the enlarged profile and orbit domains,
verify the capacities including the intersecting-triple test, and prove
simultaneous transport of the final placements and base on arbitrary
support. In particular, the Coq input dump is a diagnostic. The external
tests do not prove either `GAtMost 4 73` or `GAtMost 4 72` in Coq.
