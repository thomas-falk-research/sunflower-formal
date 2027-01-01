#!/usr/bin/env bash
# Build the full dependency closure from .v sources only, with repo-relative paths.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
root=$PWD
research=research/mean42
graph=$research/search/disjoint
(cd "$research"; sha256sum -c --quiet SHA256SUMS)
tmp=$(mktemp -d)
echo "Source-only proof directory $tmp"
for d in coq "$research/proof" "$graph"; do
    mkdir -p "$tmp/$d"
    cp "$d"/*.v "$tmp/$d/"
done
cd "$tmp"
args=(-Q coq Sunflower -Q "$research/proof" '' -Q "$graph" '')
coq_makefile "${args[@]}" coq/*.v "$research/proof"/*.v "$graph"/*.v -o Makefile.bound
make -j3 -f Makefile.bound "$graph/Wheel78.vo"
coqchk -bytecode-compiler yes "${args[@]}" Wheel78 > kernel.log 2>&1
grep -Fx 'Checking library: SeventyEight' kernel.log
grep -Fx 'Checking library: NinePath' kernel.log
grep -Fx 'Checking library: SparsePath' kernel.log
grep -Fx 'Modules were successfully checked' kernel.log
grep -Fx 'Checking library: Wheel78' kernel.log
source <(grep -E '^(roots|audit)=' "$root/$graph/check.sh")
{
    echo 'Require Import Wheel78.'
    for q in "${audit[@]:532:145}"; do echo "Check $q. Print Assumptions $q."; done
} > SourceReview.v
coqc "${args[@]}" SourceReview.v > assumptions.log
test "$(grep -c '^Closed under the global context' assumptions.log)" = 145
sed 's/[[:blank:]]*$//' assumptions.log | cmp - <(cat "$root/$research/results/disjoint-"{g79,ninepath,sparse,wheel}"-review.txt")
for test in eleven g79 ninepath sparse coupled wagner mixed; do python3 "$root/$graph/$test.py"; done
for test in eleven_controls g79_controls nine_controls sparse_controls wheel_controls; do python3 "$root/$graph/$test.py" "${args[@]}"; done
echo "Passed the theorem, assumption and test replays. Optional pinned-toolchain hash check"
echo "python3 $root/$graph/review_wheel.py --rebuilt $tmp"
