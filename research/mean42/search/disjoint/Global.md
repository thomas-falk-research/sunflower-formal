# Global exterior labels

For each of the six choices in [Six69](Six.md) this experiment uses the selection rule of [Joint](Joint.md). Choose a cycle of minimum total width, breaking ties by the largest canonical width string. The translated projection counts include the [certified cuts](TraceCuts.md) on 11113 and 12122. All tests in this note concern such a selected cycle. [Five69](Five.md) separately reduces the formal alternatives.

## A shared point forced by a path

Fix a visible set H. Join rows P and Q if a fully visible third row S satisfies

```
S ∩ P = S ∩ Q = H ∩ P ∩ Q.
```

If P and Q had disjoint exterior sets, their entire intersection would be the same set, a sunflower. Thus they share an exterior point. When P has just one exterior point, every such neighbor must contain it. This propagates through an arbitrary path of rows with one exterior point. It also covers all their neighbors, even those with two exterior points. There is no implication that the equality propagates *through* a two-slot row.

[SharedLabels](SharedLabels.v) proves edge_overlap, forced_point and attachment_limits on actual members of an arbitrary regular family. At most 20 attached rows can share that point, at most six of those can contain a given visible point, and at most two a given visible pair. Two joined rows with the same visible set coincide. The theorem two_slots gives the necessary identification among any three exterior labels demanded of a single width-two row.

[TriadExterior](TriadExterior.v) gives a second obstruction. Suppose three distinct width-three traces form a sunflower on the visible points. If two edges of the triangle have visible witnesses then all three exterior labels must agree. Adding the same point to the core preserves the sunflower. This contradicts the original family hypothesis. The two witnesses may be different seeds. The theorem uses the original ContainsKSunflower predicate and has no order-69 premise.

| Type | Extra traces | Width three | Pairwise viable triples with a single witnessing seed | Additional triples needing multiple seeds | Total forbidden triples |
| --- | ---: | ---: | ---: | ---: | ---: |
| 11111 | 1,095 | 175 | 8,720 | 14,960 | 23,680 |
| 11112 | 935 | 172 | 8,640 | 7,024 | 15,664 |
| 11113 | 683 | 132 | 3,716 | 830 | 4,546 |
| 11122 | 728 | 147 | 5,344 | 1,692 | 7,036 |
| 11212 | 747 | 156 | 6,498 | 4,254 | 10,752 |
| 12122 | 559 | 130 | 3,376 | 2,344 | 5,720 |

Here pairwise viability means that each of the three pairs can be added separately to the seeds respecting distinctness, sunflower exclusion and cycle order. The numbers count unordered triples of different traces. They are computational applications of the general obstruction. [triads.py](triads.py) iterates all triples, while [verify_global.py](verify_global.py) walks paths of length two and deduplicates the answers. They share the prior pair test. For each type and each witness class the first program actually builds three seven-row families and checks all five equality partitions of the three slots. Their [examples](../../results/disjoint-triads.csv) encode subsets by integer masks.

## The model

[global_slots.py](global_slots.py) keeps the multiplicities, incompatibilities, meeting conditions and pair charges of joint7. For every possible copy of a trace, activation is equivalent to its inclusion in the multiplicity. There are 64 extra rows, each with at most two exterior points. At most 128 labels suffice by injectively numbering the exterior union. Inactive slots carry zero but take no resources. Active slots are strictly increasing within each row. Sorting copies of a trace by their distinct base-128 codes removes copy permutations.

Every required exterior overlap between two active occurrences is enforced on their slots. The same integer label has the same meaning throughout the model. A minimum overlap of one for two width-three traces forces their equality and prohibits duplication of either. For other widths the model counts equalities across the two lists. With no repeats in a list, that sum is their intersection size. Unit intervals at the labels share capacities 20 globally, 6 for each visible point and 2 for each visible pair.

The solver enforces necessary conditions. If a full assignment is found, the program constructs actual four-sets and inspects every triple. When it finds a sunflower, at least one member must be omitted or some exterior equality between its rows must change. The program adds that disjunction and searches again. A relaxation model can pass the pair tests while failing this global check. A proposed actual family would still require independent validation.

The [first run](../../results/disjoint-global.jsonl) used five deterministic time units per type. The [second run](../../results/disjoint-global-triads.jsonl) used one deterministic time unit per type and installed all the triad inequalities and the four-extra constraint in every rotation. All twelve searches returned UNKNOWN. The two experiments use different budgets. No comparative speed conclusion follows. Logs include pool sizes, constraint counts, statuses, branches, solver version and measured times. Each run uses one worker and random seed 69. A search limit can be exceeded during a single solver operation. UNKNOWN supplies neither a witness nor a proof of infeasibility.

## Controls

[check_slots.py](check_slots.py) compares the slot engine with brute enumeration on all 20 size-three multisets from four selected traces of mixed widths in each of the six pools. They agree on 93 positive and 27 negative cases. The small tests check distinctness and all sunflower constraints. They do not impose order-69 counts. The old two 64-row projected witnesses already fail with just forced equalities and label capacities. Further tests accept loads 20, 6, 2 and reject 21, 7, 3.

For every pair of traces with exterior slots, including repeated traces, the same test constructs actual pairs for **every** possible overlap size. It compares distinctness, sunflower exclusion and cycle order with the minimum-overlap rule and blocked pairs. Across all six types the decisions agree on 149,435 cases, of which 117,675 are pairwise admissible. These counts concern pairs only. See the [control log](../../results/disjoint-five-tests.txt).

From this directory run `python3 triads.py` and `python3 verify_global.py` for standard-library replay. For the optimizer tests run the following in an environment with OR-Tools 9.15.6755.

```sh
python3 check_slots.py
python3 global_slots.py 11113 12122 11122 11212 11112 11111
python3 global_slots.py --triads
```
