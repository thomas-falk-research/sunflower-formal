#!/usr/bin/env bash
# Check the score reduction using the same compiled objects as the size bound.
set -euo pipefail
source "$(dirname "$0")/source_g71.sh"
make -j3 -f Makefile.bound "$graph/Cap46.vo"
extra=()
for name in "${roots[@]:350:5}"; do extra+=(-norec "$name"); done
coqchk -bytecode-compiler yes "${args[@]}" "${extra[@]}" > Cap46.kernel 2>&1
grep -Fx 'Modules were successfully checked' Cap46.kernel
for name in "${roots[@]:350:5}"; do grep -Fx "Checking library: $name" Cap46.kernel; done
grep '^\[intern ' SeventyOne.kernel | LC_ALL=C sort > before
grep '^\[intern ' Cap46.kernel | LC_ALL=C sort > after
test "$(LC_ALL=C comm -13 before after | wc -l)" = 5
test "$(LC_ALL=C comm -12 before after | wc -l)" = 502
{
    echo 'Require Import Cap46.'
    for q in "${audit[@]:1497:23}"; do echo "Check $q. Print Assumptions $q."; done
} > AuditCap46.v
coqc "${args[@]}" AuditCap46.v | sed 's/[[:blank:]]*$//' | cmp - "$results/disjoint-cap46-review.txt"
python3 "$root/$graph/cap46_controls.py" "${args[@]}" | cmp - "$results/disjoint-cap46-tests.txt"
python3 "$root/$graph/check_cap46.py" | cmp - "$results/disjoint-cap46-counts.txt"
python3 "$root/$graph/review_cap46.py" --rebuilt "$tmp"
