#!/usr/bin/env bash
# Standalone replay of the degree, meeting and joint reductions.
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
make -j3 -f Makefile.bound "$graph/Window69.vo" "$graph/SeventyFour.vo"
source <(grep -E '^(roots|audit)=' "$root/$graph/check.sh")
coqchk -bytecode-compiler yes "${args[@]}" Window69 > Window69.kernel 2>&1
grep -Fx 'Modules were successfully checked' Window69.kernel
for mod in "${roots[@]:287:12}"; do
    grep -Fx "Checking library: $mod" Window69.kernel
done
for key in ring9 threshold9 window69; do
    case $key in
        ring9) mod=RingNine; queries=("${audit[@]:1153:9}");;
        threshold9) mod=ThresholdNine; queries=("${audit[@]:1162:41}");;
        window69) mod=Window69; queries=("${audit[@]:1203:14}");;
    esac
    {
        echo "Require Import $mod."
        for q in "${queries[@]}"; do echo "Check $q. Print Assumptions $q."; done
    } > AuditOne.v
    coqc "${args[@]}" AuditOne.v > "$mod.log"
    test "$(grep -c '^Closed under the global context' "$mod.log")" = "${#queries[@]}"
    sed 's/[[:blank:]]*$//' "$mod.log" | cmp - "$root/$research/results/disjoint-$key-review.txt"
    python3 "$root/$graph/${key}_controls.py" "${args[@]}"
done
for key in threshold9 window69; do
    python3 "$root/$graph/check_$key.py" | cmp - "$root/$research/results/disjoint-$key-counts.txt"
    python3 "$root/$graph/review_$key.py" --rebuilt "$tmp"
done
