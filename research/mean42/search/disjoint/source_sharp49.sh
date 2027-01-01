#!/usr/bin/env bash
# The equality example and the two-copy obstruction have a small dependency set.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
root=$PWD
research=research/mean42
graph=$research/search/disjoint
(cd "$research"; sha256sum -c --quiet SHA256SUMS)
tmp=$(mktemp -d)
echo "Source-only proof directory $tmp"
mkdir -p "$tmp/coq" "$tmp/$graph"
cp coq/*.v "$tmp/coq/"
cp "$graph"/{Sharp49,Twin49,Lock49,PrintSharp49}.v "$tmp/$graph/"
cd "$tmp"
args=(-Q coq Sunflower -Q "$graph" '')
coq_makefile "${args[@]}" coq/*.v "$graph"/*.v -o Makefile.bound
make -j3 -f Makefile.bound "$graph/Lock49.vo"
coqchk -bytecode-compiler yes "${args[@]}" Lock49 > kernel.log 2>&1
grep -Fx 'Modules were successfully checked' kernel.log
source <(grep -E '^(roots|audit)=' "$root/$graph/check.sh")
{
    echo 'Require Import Lock49.'
    for q in "${audit[@]:903:14}"; do echo "Check $q. Print Assumptions $q."; done
} > SourceReview.v
coqc "${args[@]}" SourceReview.v > sharp49.log
test "$(grep -c '^Closed under the global context' sharp49.log)" = 14
sed 's/[[:blank:]]*$//' sharp49.log | cmp - "$root/$research/results/disjoint-sharp49-review.txt"
coqc "${args[@]}" "$graph/PrintSharp49.v" > witness.log
python3 "$root/$graph/sharp49.py" --coq witness.log
python3 "$root/$graph/sharp49_controls.py" "${args[@]}"
echo "Passed the witness checks. Optional pinned-toolchain hash check"
echo "python3 $root/$graph/review_sharp49.py --rebuilt $tmp"
