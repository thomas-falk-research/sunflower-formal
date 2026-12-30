# Verification of the mean meeting results

From the repository root on `research/mean42-global`, run

```sh
cd research/mean42
sha256sum -c --quiet SHA256SUMS
bash check.sh
```

The replay uses Coq 8.18.0 with OCaml 4.14.1, GNU Make, Bash and Python
3.12.14. Python assertions must be enabled. The formal checks and archived
candidate replays require only the Python standard library. Numerical
rediscovery is optional. See the [root search](search/nine/README.md) and
[profile refinement](search/range/README.md) for the separate commands.

## Marked completion graphs and the twelve-exception bound

The [proof tree](https://github.com/thomas-falk-research/sunflower-formal/commit/b82c83313890bac5f97e1e428e4305cf4c8b46d2)
adds 28 modules. The [independent recursive check](results/graph-independent.log.gz)
of `MoreMarks` and `StampTests` with `coqchk -bytecode-compiler yes`
passed all 28 and their dependencies, 581 libraries in total. The log
uses placeholders for checkout, build and OCaml paths. The
[47 assumption audits](results/graph-assumptions.txt) all closed under
the global context. The driver compared the ten CSV slices to evaluated
Coq lists and rejected a deletion from each slice.

The [clean baseline](results/graph-baseline.txt.gz) at `6b199797`
passed in 268m 35s. The [new clean checkout](results/graph-build.txt.gz)
at `b82c8331` passed the end-to-end replay in 298m 46s. Its
[combined kernel log](results/graph-kernel.log.gz) covers 589 libraries,
including all 45 modules under `search/nine` and all 171 temporary
modules. Both builds used Coq 8.18.0. Checksums passed before and
after the clean replay. All [377 proof objects](results/graph-objects.csv)
matched byte for byte, including the 349 previously archived objects
and 28 new objects compiled independently. The subsequent evidence
and documentation commits leave the formal build inputs unchanged.

The [mathematical argument](search/graph/Proof.md) gives both schedules
and the exact open problem. The [run ledger](results/graph-runs.txt)
compares all 121 labelled runs with and without the new histogram bound.
The [independent degree checks](results/graph-spectra.txt) distinguish
a path from a cycle at equal codegree. The [Coq controls](search/graph/StampTests.v)
include wrong caps at both high degrees, a decreased split payment and
a change in the mark of one shared replacement. All computations use
the same functions as the positive tests.

Additional checks from `research/mean42` use Python's standard library.
The object comparison requires the recorded toolchain and a completed
`bash check.sh` run.

```sh
python3 search/graph/audit_runs.py
python3 search/graph/spectra.py
python3 search/graph/objects.py
```

## Earlier proof and profile replay through the small components

The [end-to-end build](results/eleven-build.txt.gz) completed in 270m 52s
and ended with `PASS clean end-to-end`. Its clean checkout began at
`6b473d42`. Fast-forwards brought it to the [final proof tree](https://github.com/thomas-falk-research/sunflower-formal/commit/091ba11b0636335670012bab65abdbc9c42c7186)
before the affected extension scripts ran. The top-level build, upstream
sources, core proof and earlier stages were unchanged. The manifest
passed before the extension and again at completion. The subsequent
verification records do not change the proof tree.

The build repeated the 401-library core and refinement check, separate
arithmetic checks, and a 306-library cycle check. Its [combined recursive
kernel log](results/eleven-kernel.log.gz) contains **561 distinct
libraries**. The checker found all 45 modules in `search/nine` and all
143 modules compiled in the temporary extension directory. This includes
the independent statements, the ordered completion graph theorem and
all three small-component bounds. The new groups of 31, 42, 6 and 26
named assumption checks all reported closure under the global context.

[Object hashes](results/eleven-objects.csv) matched independent builds
for all 349 objects compared. The first 206 are 34 upstream, 127 core
and 45 nine-exception objects. The other 143 include 35 range, 20 marked
exceptional link, 49 additional price and statement, 4 ordered completion
graph and 35 small-component modules. All 241 entries from the earlier
comparison agree. The 25 older temporary refinement objects and
short-lived test modules are outside this digest comparison. The
recursive kernel checks separately cover the refinement proofs.

With the recorded toolchain, the optional bit-for-bit comparison after
`bash check.sh` is

```sh
python3 search/small/compare_objects.py
```

See [zero slack and ten exceptions](search/zero/README.md),
[the public theorem checks and spectral test](search/eleven/Transfer.md),
[the 25 completion graphs](search/small/Pairs.md) and
[the complete profile counts](search/small/README.md) for the separate
mathematical claims and controls.

## Reproduction of the starting branch

The [clean baseline replay](results/zero-baseline.txt.gz) used
`1eec076db6bfb714795cc1a29d6ea36dbc14af34` without local changes.
The checksum manifest passed and `bash check.sh` completed in 230m 21s
while the new work ran separately. The recursive checks included
401 libraries for the core and refinements, 306 for the cycle result
and 453 for the range argument. The latter covered 45 local modules
and 35 generated modules. The independent degree-15 traversal and
the corruption tests passed. Historical solver timeouts in this replay
remain unknown. The 206 non-temporary object hashes in the previous
comparison matched both this baseline and the later clean checkout.

## Zero slack and the minimum of eleven

The [separate Slack run](results/zero-slack.log.gz) checked 423 libraries.
A [clean rebuild](results/zero-rebuild.txt) at `24fb3ff4` produced 18
byte-identical objects for the new modules. Its [recursive transcript](results/zero-kernel.log.gz)
covers 471 libraries, including all 98 required modules from the
nine-exception, range and marked-link stages. This 93m 20s kernel run
checked `Eleven.at_least_eleven`, `Eleven.mean_with_ten` and the reduction
as well as the zero-slack lemmas. The logs normalize build paths.

## Earlier build record

The work was checked in stages as commits landed. The unmodified baseline
`7746a97d` was built from a clean checkout with its full `bash check.sh`.
The extensions were rebuilt in another clean checkout advanced by fast
forwards. Independent generation of the six degree-15 search batches
started before their commit. Their sources were compared byte for byte
with the committed versions before using the resulting objects. The new
schedules were also regenerated independently in a temporary directory.
The [object comparison](results/range-objects.csv) records identical SHA-256
digests for 34 upstream modules, 127 baseline modules, 45 in `search/nine`
and 35 for the last three schedules and profile enumeration. It excludes
temporary assumption tests and the separately generated baseline refinements.

The integrated command groups these steps and uses a common recursive check
for the new roots. The measured times below are per run, with overlapping
jobs, so they should not be added to estimate single-machine runtime.

| Check | Wall time | Result |
|---|---:|---|
| [Baseline](results/range-baseline.txt) | 119m 28s | [401 libraries](results/range-baseline.log.gz), plus separate diagnostics and 306-library cycle check |
| [Nine and Witnesses](results/nine-kernel.log.gz) | 52m 08s | 389 libraries including the five-pattern theorem and five positive controls |
| [Ten, Witnesses and NamedDegrees](results/ten-kernel.log.gz) | 74m 10s | 418 libraries including all 45 modules in `search/nine` |
| [Range, Witnesses and NamedDegrees](results/range-kernel.log.gz) | 64m 40s | 453 libraries including all 80 new modules |

The final run rechecked the full closure of the three extra price
instances, the membership and mixed-degree theorems, and the reduction.
The [run summary](results/range-kernel.txt) includes the final compiler
and regeneration steps. The 64m 40s figure measures the kernel step.

All recursive checks use `coqchk -bytecode-compiler yes`. The compressed
logs normalize build paths. The [build log](results/range-build.txt)
records separate compilation stages. The arithmetic replay checks the raw
tables, the 562 exceptional links, all six permutations of their triples,
the marked component inequalities and the local row inequalities. See
[the first two prices](results/range-full-replay.txt) and [the three
additional prices](results/range-replay.txt).

## Assumptions and countertests

The [29 first audits](results/ten-assumptions.txt) and [21 further
audits](results/range-assumptions.txt) were repeated in the clean build.
Every statement was closed under the global context. Hypotheses visible
in the statements still apply. In particular, the reductions to
`GAtMost 4 68` retain both the mean obstruction and `IotaAtMost 4 27`.

The compiler accepted each original and rejected each changed claim in
[twelve tests](results/ten-mutations.txt) and [five further tests](results/range-assumptions.txt).
These cover omitted cases, coincident and distinct replacement labels,
the degree cutoff, missing or invalid completions, changed fees,
thresholds, and the exact list of 20 profiles. The named model replays
check row identities directly. No CP-SAT status, LP optimum, archive count
or output of the C++ generator is an assumption of a family theorem.
