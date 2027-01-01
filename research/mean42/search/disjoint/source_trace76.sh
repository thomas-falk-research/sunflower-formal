#!/usr/bin/env bash
# The order-76 obstruction and the separate finite placement calculation.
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
coq_makefile "${args[@]}" coq/*.v "$research/proof"/*.v "$graph"/*.v -o Makefile.trace
make -j3 -f Makefile.trace "$graph/Trace76.vo" "$graph/OrbitSound49.vo"
source <(grep -E '^(roots|audit)=' "$root/$graph/check.sh")
for module in Trace76 OrbitSound49; do
    coqchk -bytecode-compiler yes "${args[@]}" "$module" > "$module.kernel" 2>&1
    grep -Fx 'Modules were successfully checked' "$module.kernel"
done
for mod in "${roots[@]:251:11}"; do grep -Fx "Checking library: $mod" Trace76.kernel; done
for mod in "${roots[@]:262:3}"; do grep -Fx "Checking library: $mod" OrbitSound49.kernel; done
for module in Order76 Trace76 OrbitSound49; do
    case $module in
        Order76) queries=("${audit[@]:917:49}");;
        Trace76) queries=("${audit[@]:966:15}");;
        OrbitSound49) queries=("${audit[@]:981:12}");;
    esac
    {
        echo "Require Import $module."
        for q in "${queries[@]}"; do echo "Check $q. Print Assumptions $q."; done
    } > AuditOne.v
    coqc "${args[@]}" AuditOne.v > "$module.log"
    test "$(grep -c '^Closed under the global context' "$module.log")" = "${#queries[@]}"
done
sed 's/[[:blank:]]*$//' Order76.log Trace76.log | cmp - "$root/$research/results/disjoint-trace76-review.txt"
sed 's/[[:blank:]]*$//' OrbitSound49.log | cmp - "$root/$research/results/disjoint-orbit49-review.txt"
coqc "${args[@]}" "$graph/PrintPair49.v" > exact.log
python3 "$root/$graph/pair49.py" --coq exact.log
python3 "$root/$graph/check_pair49.py"
python3 "$root/$graph/orbit49.py"
python3 "$root/$graph/order76_controls.py" "${args[@]}"
python3 "$root/$graph/orbit49_controls.py" "${args[@]}"
echo "Optional pinned-toolchain comparison"
echo "python3 $root/$graph/review_trace76.py --rebuilt $tmp"
