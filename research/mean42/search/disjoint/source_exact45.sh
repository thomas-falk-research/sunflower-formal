#!/usr/bin/env bash
# Use one source-only build tree for the bound, the cap and this extension.
set -euo pipefail
source "$(dirname "$0")/source_cap46.sh"
make -j3 -f Makefile.bound "$graph/Exact45.vo"
extra=()
for name in "${roots[@]:355:4}"; do extra+=(-norec "$name"); done
coqchk -bytecode-compiler yes "${args[@]}" "${extra[@]}" > Exact45.kernel 2>&1
grep -Fx 'Modules were successfully checked' Exact45.kernel
for name in "${roots[@]:355:4}"; do grep -Fx "Checking library: $name" Exact45.kernel; done
grep -h '^\[intern ' SeventyOne.kernel Cap46.kernel | LC_ALL=C sort -u > before
grep '^\[intern ' Exact45.kernel | LC_ALL=C sort > after
test "$(LC_ALL=C comm -13 before after | wc -l)" = 4
test "$(LC_ALL=C comm -23 before after | wc -l)" = 0
{
    echo 'Require Import Exact45.'
    for q in "${audit[@]:1520:21}"; do echo "Check $q. Print Assumptions $q."; done
} > AuditExact45.v
coqc "${args[@]}" AuditExact45.v | sed 's/[[:blank:]]*$//' | cmp - "$results/disjoint-exact45-review.txt"
python3 "$root/$graph/exact45_controls.py" "${args[@]}" | cmp - "$results/disjoint-exact45-tests.txt"
python3 "$root/$graph/check_exact45.py" | cmp - "$results/disjoint-exact45-counts.txt"
python3 "$root/$graph/review_exact45.py" --rebuilt "$tmp"
