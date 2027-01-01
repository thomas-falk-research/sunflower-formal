#!/usr/bin/env bash
# After building through Coverage13, replay the unconditional bound alone.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
source <(grep -E '^(roots|audit)=' check.sh)
args=(-Q "$here/../../proof" '' -Q "$here/../../../../coq" Sunflower)
tmp=$(mktemp -d)
echo "Review directory $tmp"
python3 eighty_check.py
python3 path79.py
# The first 185 modules and 437 reports are the previous triangle inventory.
modules=("${roots[@]:185:10}")
queries=("${audit[@]:437:95}")
test "${modules[0]}" = Eighty
test "${modules[9]}" = PathCut
test "${queries[94]}" = PathCut.circuit_cut
for f in "${modules[@]}"; do coqc "${args[@]}" "$f.v"; done
(cd "$tmp"; python3 "$here/path_controls.py" "${args[@]}" -Q "$here" '')
{
    echo 'Require Import PathCut.'
    for q in "${queries[@]}"; do echo "Check $q. Print Assumptions $q."; done
} > "$tmp/BoundReview.v"
coqc "${args[@]}" "$tmp/BoundReview.v" | tee "$tmp/assumptions.log"
test "$(grep -c '^Closed under the global context' "$tmp/assumptions.log")" = "${#queries[@]}"
coqchk -bytecode-compiler yes "${args[@]}" PathCut >"$tmp/kernel.log" 2>&1
for f in "${modules[@]}"; do grep -Fx "Checking library: $f" "$tmp/kernel.log"; done
grep -Fx 'Modules were successfully checked' "$tmp/kernel.log"
