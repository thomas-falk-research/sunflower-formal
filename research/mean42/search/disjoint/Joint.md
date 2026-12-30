# Testing two extra rows on all seven cycles

Update. [TraceCuts](TraceCuts.md) subsequently certified the 53 and 3 cuts in Coq under the stated cycle exclusions.

This note reports discovery experiments, exact integer replay and a counterexample to sufficiency of the relaxation. Only the separately proved [six-cycle reduction](Six.md) and the local [exterior equality lemma](ForcedExterior.v) below are new Coq conclusions in this part of the work. The extra trace cuts for 11113 and 12122 are computational.

## Ordering and projection

As in [the prior experiments](Experiments.md), choose minimum total intersection width, breaking ties in favor of the **largest** canonical digit string. Here the minimum is taken among all cycles in the family. The seven rows in the table are seven separate tests under this selection rule. The [seven-choice theorem](Seven.md) on its own gives an existential choice. The [six-choice theorem](Six.md) needs no tie-break. The counts of remaining projections under a particular choice cannot be applied to an arbitrary cycle of that type.

Take a row outside the five seeds and intersect it with their union. The trace has size 2, 3 or 4. Use the one-row restrictions of mincheck.generate, including the tests with two planted rows for a sunflower and the tests with four planted rows for a better cycle. For two extra rows of traces t and u let h be the number of common points outside the union. Once the trace sizes are fixed the possible overlaps are completely described by

    0 ≤ h ≤ min(4 − |t|, 4 − |u|).

For each h, reject identical rows, sunflowers with one seed and cycles earlier in the ordering with three seeds. With no surviving h the two traces are incompatible. If a trace is incompatible with itself, only one copy is possible. Otherwise the least surviving h lower-bounds the number of exterior incidences with a fixed row, and a nonempty visible intersection or positive least h forces a meeting.

[joint7.py](joint7.py) encodes 64 extra rows with integer multiplicities. The total number of meetings at a selected row is at most 50. Each exterior point on it can occur in at most 19 more rows. Seed meetings are between 35 and 50 by [Seven69](Seven69.v). The model includes point, pair, triple, exact seed-cell and subset degree bounds as in the earlier prices. [joint_counts.py](joint_counts.py) independently counts compatible pairs using ordinary sets and testing cyclic orders by permutations.

## Exact price checks

Fixing one trace provisionally, [cascade7.py](cascade7.py) removes traces incompatible with it and charges the others for forced meetings and exterior incidences. It subtracts the fixed row from every allowance it uses. A nonnegative price vector is rounded to integer units. Any remaining shortfall at a trace is charged at its full remaining multiplicity bound. A verified bound strictly below 69 permits deleting just that provisional trace and repeating. [joint_check.py](joint_check.py) tries literal representatives with fresh exterior labels, checks each price from scratch and replays the deletions in order. All fractions include the planted rows.

| Choice | Starting traces | Conflicting pairs including diagonal | Initial price | Traces deleted in this pass | Final price |
| --- | ---: | ---: | ---: | ---: | ---: |
| 11111 | 1095 | 109590 | 250/3 | 0 | 250/3 |
| 11112 | 935 | 72728 | 250/3 | 0 | 250/3 |
| 11113 | 736 | 48350 | 214/3 | 49 | 212/3 |
| 11122 | 728 | 45228 | 217/3 | 0 | 217/3 |
| 11212 | 747 | 43334 | 639/8 | 0 | 639/8 |
| 11222 | 547 | 22689 | 281/4 | 7 | 206/3 |
| 12122 | 562 | 22925 | 805/11 | 3 | 805/11 |

The seven strict steps on 11222 bound the family by 206/3 in four cases and 271/4 in three. The final price falls below 69. The later Coq proof uses its own counts on every projection and both orientations. It dispenses with the selection rule.

### Further probes for 11113

The seeds are A = {0,4,5,6}, B = {0,1,7,8}, C = {1,2,9,10}, D = {2,3,11,12}, E = {3,4,5,6}. After the 49 deletions, the only rows missing both B,C or both C,D are E or A respectively. For example the sum of the disjoint degrees at B,C,D,E is at least 76 and at most 69 + 1 + 1 + the number missing both D,E. This forces at least five common neighbors of D,E. The symmetric argument gives at least five for A,B. Every such neighbor meets the opposite end seed in its single point outside {4,5,6}.

Two further tests used the 687 survivors. In one, [reroot7.py](reroot7.py) allowed the same exclusions to be read on new 11113 cycles, using incidence columns and reflection to compare labels. This exploratory run found no further deletion in 687 probes. In the other, [joint_lift.py](joint_lift.py) planted a sixth row and named every one of its exterior points. All remaining traces can now use any admissible subset of those points. The new root gets its own exact cells and the enlarged support gets point, pair and triple capacities. [lift_check.py](lift_check.py) independently enumerates each possible extension and verifies the integer prices. The first pass gives four bounds of 68, 155 with integer part 69 and 528 with integer part 70. The four newly removed traces are {0,1,9}, {0,1,10}, {2,3,9} and {2,3,10}.

Repeating the named calculation on all 683 remaining traces found no additional price below 69. The two passes use the same scale of 10,000,000. This records what the particular prices establish. A value at least 69 does not establish feasibility of that trace.

## A false positive for the relaxation

The initial CP-SAT runs on the full pools returned INFEASIBLE on 11222 and UNKNOWN on the other six. Short-pool runs restricted to widths at most three returned INFEASIBLE on 11122, 11222 and 12122, and UNKNOWN on the rest. These statuses are diagnostics only. The main runs used one worker, seed 69 and a limit of eight deterministic time units per type. Short runs used three units and presolve.

A second search on 11111 imposes fivefold rotation symmetry on a vector of 65 added traces, then drops one and independently checks the remaining 64. [rotation7.py](rotation7.py) found witnesses starting from the shorter and the full pools. Both satisfy the relaxed constraints at 69. [components7.py](components7.py) tests every pair against every seed and checks both projections with ordinary sets. Both witnesses use only width-three traces.

Consider a planted row S and width-three traces a,b, so their restored rows are a plus one exterior point x, and b plus one exterior point y. If the three visible intersections are equal, then x and y must coincide. Otherwise the restored rows and S are a sunflower. The graph joining such pairs has one component of size 64 in each witness, with 408 and 442 edges respectively. Each would force its 64 rows through a single point, contradicting the degree ceiling of 20.

A smaller obstruction is already visible in the first witness. Two added rows have trace {0,1,10} and a third has trace {0,1,11}. The planted row {0,1,7,8} forces both of the first two exterior labels to equal the third. This makes the first two rows identical. [ForcedExterior.v](ForcedExterior.v) proves the local equality and the incompatibility of this duplication from the original sunflower predicate, with positive and negative contact examples. The graph counts and witness verification are separate executable checks. These are counterexamples to sufficiency of pairwise compatibility, with no exclusion of the 11111 type.

The next test should propagate these exterior equalities over connected components of selected width-three traces. Each component consumes a single exterior label. Check distinctness of traces in a component, its point degree, and its pair and triple loads with visible labels. A width-two trace instead has two exterior slots and must cover all the labels forced on it, allowing possible identifications of those labels. This gives a way to test global consistency before enumerating full families.

## Reproduction

From research/mean42/search/disjoint, the following replay uses only the Python standard library.

```sh
python3 joint_counts.py
python3 joint_check.py
python3 lift_check.py
python3 components7.py
python3 count_six.py
```

The [results](../../results/) with prefix disjoint- contain joint7 and narrow7 solver transcripts, cascade7 price sequences, lift13 and lift13-next price tables, the reroot7 diagnostic, rotation7 witnesses and the joint replay log. Solver output includes case sizes, parameters, wall seconds and branch counts. Inputs are covered by [the manifest](../../SHA256SUMS). Replay checks omitted deletions, zero prices, wrong totals, invalid multiplicities and missing rows. The discovery runs used Python 3.12.14, NumPy 2.3.5, SciPy 1.17.0 with HiGHS, and OR-Tools 9.15.6755. The following commands print the discovery results. Times vary.

```sh
export OPENBLAS_NUM_THREADS=1
python3 joint7.py 11222 12122 11113 11122 11212 11112 11111
python3 joint7.py --short
python3 cascade7.py 11222 12122 11113 11122 11212 11112 11111
python3 joint_lift.py
python3 joint_lift.py ../../results/disjoint-lift13.json
python3 reroot7.py
python3 rotation7.py
```
