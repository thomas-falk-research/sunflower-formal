# Exact slack for the first schedule

`Slack.balanceA` decomposes the difference between the right and left
sides of schedule A as the sum of a term for each point and a term for
each row. This is an identity for any regular family of four-sets. Both
kinds of terms are nonnegative in the degree band 13 through 16.

Under regularity, the degree band, 69 rows, 18 support points and
exceptional histogram (0,0,8,2), both sides of A are 14,400. Therefore

* `zero_slack` gives equality for every point and every row.
* `tight15` gives total charge 900 at each degree-15 exception.
* `tight_whole` gives zero charge at each incidence in an all-exceptional row.
* `tight_blocks` gives total payment 600(k−7) on each of the two
  components of a split link, for any choice of incident row to separate them.

These proofs use the inequalities for A directly. No nonexistence argument
or meeting threshold is needed to get the equalities. The proof applies
to all four choices of split histogram. From `research/mean42`, after
building `proof` and `search/nine`, use the following commands in a
temporary build directory to reproduce this stage.

```sh
build=$(mktemp -d)
python3 - "$build" <<'PY'
import sys
sys.path.insert(0,'search/range')
from check import emit, build, Path
d=Path(sys.argv[1])
emit(d)
build(d)
PY
cp search/zero/Slack.v "$build"
coqc -Q proof '' -Q search/nine '' -Q ../../coq Sunflower -Q "$build" '' "$build/Slack.v"
coqchk -bytecode-compiler yes -Q proof '' -Q search/nine '' -Q ../../coq Sunflower -Q "$build" '' Slack
```

## Excluding all twenty profiles

The key extra information is **which of the three neighbours in an
exceptional incidence are split**. At a degree-15 exceptional point,
keep a single binary marking throughout its entire link. Two occurrences
of a neighbour must use the same mark. The incidence fee depends on
these marks, the three singleton intersection counts and the equality
pattern of the replacement labels. At degree 16 only the counts and
replacement pattern are needed. The prices for split points still
distinguish split neighbours, degree-16 exceptions and lower-degree
exceptions. They also use the shared exterior point test.

For a regular family F of four-sets in the degree band 13 through 16,
write n for its support size and eᵢ for the number of exceptional points
of degree i. [ElevenBound.marked_bound](ElevenBound.v) gives

    2400 (4 |F| − 14 n) − 756 n ≤ 3084 e₁₃ + 4284 e₁₄ + 4341 e₁₅ + 4572 e₁₆.

The left side is **43,992** for 69 rows on 18 points. The largest right
side among the [twenty previous cases](../../results/zero-excluded.csv)
is **43,989**. This maximum occurs for exceptional counts (0,2,5,3)
and three different split histograms. For (0,0,8,2) the score is
43,872, short by 120. The earlier equalities can be proved without
the new bound. The new bound works directly on all twenty cases
without branching on any one of those equalities.

### How the inequality is checked

1. [Catalogue16](Catalogue16.v) reuses the five possible exceptional
   roots. Its search retains 51 complete links. The theorem has a
   double negation on coverage. A violation of a decidable fee bound
   contradicts that double negation constructively.
2. [RepCover](RepCover.v) checks the maps for all 562 degree-15 and
   51 degree-16 leaves. There are six and three representatives,
   respectively. Each map applies to every triple in a link. Composing
   it with the original chart gives a left inverse on actual points.
   Inclusion together with distinctness and length gives a permutation.
   This step preserves coinciding neighbours and exact completions.
3. [SlotAudit](SlotAudit.v) and [SlotCost](SlotCost.v) check all binary
   markings of each representative and all orders of the three
   positions. The actual marking is pulled back along the inverse map.
   The fee totals are at most 2,697 at degree 15 and 528 at degree 16.
   At degrees 13 and 14, the fees are 480 and 360 per incidence.
4. [ElevenBook](ElevenBook.v) guarantees at least 2400(k−7)−378 for
   each size-k split component. Summing both components gives at least
   2400(d−14)−756 at a split point. By [ElevenRows](ElevenRows.v), the
   sum of split payments minus exceptional charges on each row is at
   most zero. This includes rows with no split points, by nonnegativity
   of every charge. Replacing the exceptional charges by their upper
   bounds gives the four coefficients above. For example, degree 15
   contributes 2400−756+2697 = 4341.
5. [Eleven](Eleven.v) uses the previous theorem
   [Range.ten_profiles](../range/Range.v) to prove the contradiction
   for ten. No solver claim, numerical enumeration of the actual family,
   or bound on the meeting count enters this step.

### Exact consequences

* For any `Regular 4 F` with 69 rows, all degrees from 13 through 16
  and exactly 18 support points, `at_least_eleven` proves that at least
  eleven links are exceptional.
* With the same regularity, length and degree band and **arbitrary
  support**, `mean_with_ten` proves that at most ten exceptional links
  imply at most 42 |F| ordered meetings including the diagonal.
* `eleven_reduction` states that `mean42_at69` is equivalent to the
  absence of any `eleven_frontier` family. Within the band it adds the
  minimum of eleven and the new score bound to the previous frontier.
  The restrictions outside the band are unchanged. The implication to
  `GAtMost 4 68` also requires `IotaAtMost 4 27`.

### Neighbour counts

[NamedSixteen.spectrum16](NamedSixteen.v) computes the counts of the
other 17 support points by pair codegree at a degree-16 exceptional
point. It requires regularity and support 18. It does not require
69 rows or the degree band. The possibilities are

| q = 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 1 | 0 | 6 | 4 | 0 |
| 5 | 0 | 2 | 0 | 6 | 4 | 0 |
| 7 | 0 | 0 | 0 | 6 | 0 | 4 |

In particular exactly six neighbours have codegree four. The count at
zero uses the full support with just the centre removed. Each row of
the table has weighted sum 48. The earlier
[degree-15 spectra](../nine/NamedDegrees.v) remain in force.

## Replay

Run these commands from `research/mean42`. The full build uses
Coq 8.18.0 and the Python standard library. Run with assertions enabled.

```sh
sha256sum -c --quiet SHA256SUMS
bash check.sh
bash search/zero/replay.sh
```

The short replay checks table generation, literal link costs, the case
ledger and saved labelled results. It uses no solver. For the proof
stage alone after the base and nine-exception builds, run
`python3 search/range/check.py --with-eleven`. The joint checker builds
all generated modules in a temporary directory. It checks the module
inventory in the recursive kernel transcript and runs the paired Coq
controls in [SlotTests](SlotTests.v).

The [independent price replay](review.py) uses literal sets on every
original retained link, including isomorphic copies. It checks 3,475,456
degree-15 markings, 356,352 degree-16 markings, 95,770 marked split
blocks, and 2,348,756 local row tests. Reducing one tight split payment
or increasing a tight exceptional charge by one fails the respective
check. The [replay log](../../results/zero-replay.txt) includes ablations
of the exterior test, the five-pattern restriction, the shared cut and
neighbour marks. These failures describe local tests, not actual families.

The [ledger](coverage.py) regenerates all 4,529 histogram pairs from
the incidence and support totals. It compares these against the prior
ledger, accounts for assignments of degree and split status to named
points, and tabulates the score for each case. Exactly 20 of the 1,453
previously open pairs fail the new test. The 1,433 remaining pairs
include [156 with eleven exceptions](../../results/zero-eleven.csv).
Survival means only that the listed necessary inequalities permit a
profile. The [next four schedules](../eleven/README.md) reduce the count
to 1,411, including 139 at eleven.

The optional commands below use SciPy 1.17.0 with NumPy 2.3.5 for
discovery and OR-Tools 9.15.6755 for the labelled regression tests.

```sh
python3 search/zero/optimize.py --solve
python3 search/zero/probes.py --models
python3 search/zero/probes.py --search
```

The [discovery run](../../results/zero-discovery.txt) checks the
[stored integers](prices.json) in all 56,380 constraints. Feasibility
suffices. Any new vector would need separate certification. The labelled
runs reconstruct each of the 20 previous model hashes before adding
the proved cut to the 3,060-selector model. Each run uses one worker,
a 60-second limit and seed 4400 plus the zero-based profile index. The
[records](../../results/zero-probes.json) contain the two hashes, solver
details, timings and memory. All twenty prior UNKNOWN statuses became
INFEASIBLE on adding the cut. The Coq proof applies independently of
these probes and without the probes' threshold of 2,899 meetings.
