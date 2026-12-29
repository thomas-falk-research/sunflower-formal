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
