#!/usr/bin/env bash
# Rebuild, run a recursive check through SeventyThree, then check the extension.
set -euo pipefail
source "$(dirname "$0")/source_g73.sh"
make -j3 -f Makefile.bound "$graph/Exact46.vo"
coqchk -bytecode-compiler yes "${args[@]}" -norec LastTwo47 -norec Reprice73 -norec Tight73 -norec Exact46 > Exact46.kernel 2>&1
grep -Fx 'Modules were successfully checked' Exact46.kernel
for mod in "${roots[@]:315:4}"; do
    grep -Fx "Checking library: $mod" Exact46.kernel
done
grep '^\[intern ' SeventyThree.kernel | LC_ALL=C sort > before
grep '^\[intern ' Exact46.kernel | LC_ALL=C sort > after
test "$(LC_ALL=C comm -23 before after | wc -l)" = 0
test "$(LC_ALL=C comm -13 before after | wc -l)" = 4
{
    echo "Require Import Exact46."
    for q in "${audit[@]:1328:13}"; do echo "Check $q. Print Assumptions $q."; done
} > AuditExtra.v
coqc "${args[@]}" AuditExtra.v | sed 's/[[:blank:]]*$//' | cmp - "$results/disjoint-exact46-review.txt"
python3 "$root/$graph/exact46_controls.py" "${args[@]}" | cmp - "$results/disjoint-exact46-tests.txt"
python3 "$root/$graph/check_exact46.py" | cmp - "$results/disjoint-exact46-counts.txt"
python3 "$root/$graph/review_exact46.py" --rebuilt "$tmp"
