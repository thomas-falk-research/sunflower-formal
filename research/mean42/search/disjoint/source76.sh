#!/usr/bin/env bash
# Rebuild the full proof of the bound 76 from source.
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
make -j3 -f Makefile.bound "$graph/SeventySix.vo"
coqchk -bytecode-compiler yes "${args[@]}" SeventySix > kernel.log 2>&1
grep -Fx 'Modules were successfully checked' kernel.log
source <(grep -E '^(roots|audit)=' "$root/$graph/check.sh")
for module in "${roots[@]:228:20}"; do
    grep -Fx "Checking library: $module" kernel.log
done
for stage in root49 meeting49 average47 g76; do
    if [[ $stage == root49 ]]; then
        queries=("${audit[@]:772:26}")
        module=RootSound49
    elif [[ $stage == meeting49 ]]; then
        queries=("${audit[@]:798:50}")
        module=Meeting49
    elif [[ $stage == average47 ]]; then
        queries=("${audit[@]:848:16}")
        module=Average47
    else
        queries=("${audit[@]:864:39}")
        module=SeventySix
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
python3 "$root/$graph/root49.py"
python3 "$root/$graph/check_root49.py"
coqc "${args[@]}" "$graph/PrintAverage47.v" > exact.log
python3 "$root/$graph/average47.py" --coq exact.log
python3 "$root/$graph/g76.py"
echo "Passed the 76-bound checks. Optional pinned-toolchain hash check"
echo "python3 $root/$graph/review_g76.py --rebuilt $tmp"
