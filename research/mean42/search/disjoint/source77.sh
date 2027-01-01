#!/usr/bin/env bash
# Replay the order-77 extensions including the entire bound at 78.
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
make -j3 -f Makefile.bound "$graph/Count77.vo"
coqchk -bytecode-compiler yes "${args[@]}" Count77 > kernel.log 2>&1
grep -Fx 'Modules were successfully checked' kernel.log
source <(grep -E '^(roots|audit)=' "$root/$graph/check.sh")
for module in "${roots[@]:185:43}"; do
    grep -Fx "Checking library: $module" kernel.log
done
for stage in w77 five77; do
    if [[ $stage == w77 ]]; then
        queries=("${audit[@]:715:33}")
        module=WBound
    else
        queries=("${audit[@]:748:24}")
        module=Count77
    fi
    {
        echo "Require Import $module."
        for q in "${queries[@]}"; do echo "Check $q. Print Assumptions $q."; done
    } > SourceReview.v
    coqc "${args[@]}" SourceReview.v > "$stage.log"
    test "$(grep -c '^Closed under the global context' "$stage.log")" = "${#queries[@]}"
    sed 's/[[:blank:]]*$//' "$stage.log" | cmp - "$root/$research/results/disjoint-$stage-review.txt"
    python3 "$root/$graph/${stage}_controls.py" "${args[@]}"
done
coqc "${args[@]}" "$graph/PrintProfiles77.v" > profiles.log
python3 "$root/$graph/w77.py"
python3 "$root/$graph/five77.py" --coq profiles.log
python3 "$root/$graph/frame77.py"
echo "Passed the order-77 checks. Optional pinned-toolchain hash check"
echo "python3 $root/$graph/review_five77.py --rebuilt $tmp"
