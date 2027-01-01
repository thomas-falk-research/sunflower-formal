#!/usr/bin/env bash
# After building the dependencies through Coverage13, recheck the bound.
set -euo pipefail
cd "$(dirname "$0")"
source <(grep -E '^(roots|audit)=' check.sh)
args=(-Q ../../proof '' -Q ../../../../coq Sunflower)
tmp=$(mktemp -d)
echo "Review directory $tmp"
python3 eighty_check.py
coqc "${args[@]}" Eighty.v
{
    echo 'Require Import Eighty.'
    for q in "${audit[@]:437}"; do echo "Check $q. Print Assumptions $q."; done
} > "$tmp/BoundReview.v"
coqc "${args[@]}" "$tmp/BoundReview.v" | tee "$tmp/assumptions.log"
test "$(grep -c '^Closed under the global context' "$tmp/assumptions.log")" = "$((${#audit[@]}-437))"
coqchk -bytecode-compiler yes "${args[@]}" Eighty >"$tmp/kernel.log" 2>&1
grep -Fx 'Checking library: Eighty' "$tmp/kernel.log"
grep -Fx 'Modules were successfully checked' "$tmp/kernel.log"
