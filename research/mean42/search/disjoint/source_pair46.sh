#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/source_score72.sh"
make -j3 -f Makefile.bound "$graph/StrongPair46.vo" "$graph/SevenNine.vo"
extra=()
for name in "${roots[@]:331:8}"; do extra+=(-norec "$name"); done
coqchk -bytecode-compiler yes "${args[@]}" "${extra[@]}" > Pair46.kernel 2>&1
grep -Fx 'Modules were successfully checked' Pair46.kernel
for name in "${roots[@]:331:8}"; do grep -Fx "Checking library: $name" Pair46.kernel; done
grep '^\[intern ' Score72.kernel | LC_ALL=C sort > before
grep '^\[intern ' Pair46.kernel | LC_ALL=C sort > after
test "$(LC_ALL=C comm -13 before after | wc -l)" = 8
test "$(LC_ALL=C comm -23 before after | wc -l)" = 0
{
    echo 'Require Import StrongPair46 SevenNine.'
    for q in "${audit[@]:1411:37}"; do echo "Check $q. Print Assumptions $q."; done
} > AuditPair46.v
coqc "${args[@]}" AuditPair46.v | sed 's/[[:blank:]]*$//' | cmp - "$results/disjoint-pair46-review.txt"
python3 "$root/$graph/pair46_controls.py" "${args[@]}" | cmp - "$results/disjoint-pair46-tests.txt"
python3 "$root/$graph/check_pair46.py" | cmp - "$results/disjoint-pair46-counts.txt"
python3 "$root/$graph/clash_data46.py"
python3 "$root/$graph/review_pair46.py" --rebuilt "$tmp"
