#!/usr/bin/env bash
# Conditional reduction and external experiment at order 74.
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
make -j3 -f Makefile.bound "$graph/Capacity74.vo" "$graph/MissTickets.vo" "$graph/TopPair49.vo"
source <(grep -E '^(roots|audit)=' "$root/$graph/check.sh")
for mod in Capacity74 MissTickets; do
    case $mod in
        Capacity74) queries=("${audit[@]:1123:26}"); key=band74;;
        MissTickets) queries=("${audit[@]:1149:4}"); key=miss34;;
    esac
    coqchk -bytecode-compiler yes "${args[@]}" "$mod" > "$mod.kernel" 2>&1
    grep -Fx 'Modules were successfully checked' "$mod.kernel"
    grep -Fx "Checking library: $mod" "$mod.kernel"
    {
        echo "Require Import $mod."
        for q in "${queries[@]}"; do echo "Check $q. Print Assumptions $q."; done
    } > AuditOne.v
    coqc "${args[@]}" AuditOne.v > "$mod.log"
    test "$(grep -c '^Closed under the global context' "$mod.log")" = "${#queries[@]}"
    sed 's/[[:blank:]]*$//' "$mod.log" | cmp - "$root/$research/results/disjoint-$key-review.txt"
    python3 "$root/$graph/${key}_controls.py" "${args[@]}"
done
coqc "${args[@]}" "$graph/PrintPair47.v" > exact47.log
python3 "$root/$graph/check_pair49.py"
python3 "$root/$graph/frontier74.py"
python3 "$root/$graph/check_frontier74.py" --coq exact47.log
python3 "$root/$graph/review_frontier74.py" --rebuilt "$tmp"
