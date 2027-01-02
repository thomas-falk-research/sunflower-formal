#!/usr/bin/env bash
# Check the added ticket argument on the same build as the full 72 proof.
set -euo pipefail
source "$(dirname "$0")/source_g72.sh"
make -j3 -f Makefile.bound "$graph/Score72.vo"
coqchk -bytecode-compiler yes "${args[@]}" -norec IntersectTickets -norec Reprice72 -norec Score72 > Score72.kernel 2>&1
grep -Fx 'Modules were successfully checked' Score72.kernel
for name in "${roots[@]:328:3}"; do grep -Fx "Checking library: $name" Score72.kernel; done
grep '^\[intern ' SeventyTwo.kernel | LC_ALL=C sort > before
grep '^\[intern ' Score72.kernel | LC_ALL=C sort > after
test "$(LC_ALL=C comm -13 before after | wc -l)" = 3
test "$(LC_ALL=C comm -12 before after | wc -l)" = 494
{
    echo 'Require Import Score72.'
    for q in "${audit[@]:1400:11}"; do echo "Check $q. Print Assumptions $q."; done
} > AuditScore72.v
coqc "${args[@]}" AuditScore72.v | sed 's/[[:blank:]]*$//' | cmp - "$results/disjoint-score72-review.txt"
python3 "$root/$graph/score72_controls.py" "${args[@]}" | cmp - "$results/disjoint-score72-tests.txt"
python3 "$root/$graph/check_score72.py" | cmp - "$results/disjoint-score72-counts.txt"
python3 "$root/$graph/review_score72.py" --rebuilt "$tmp"
