#!/usr/bin/env bash
# Rebuild the dependency chain once, beginning with the recursive SeventyTwo check.
set -euo pipefail
source "$(dirname "$0")/source_pair46.sh"
make -j3 -f Makefile.bound "$graph/SeventyOne.vo"
coqchk -bytecode-compiler yes "${args[@]}" -norec TopPair46 -norec Shapes46 > Table46.kernel 2>&1
extra=()
for name in "${roots[@]:341:9}"; do extra+=(-norec "$name"); done
coqchk -bytecode-compiler yes "${args[@]}" "${extra[@]}" > SeventyOne.kernel 2>&1
for log in Table46.kernel SeventyOne.kernel; do
    grep -Fx 'Modules were successfully checked' "$log"
done
for name in "${roots[@]:339:2}"; do grep -Fx "Checking library: $name" Table46.kernel; done
for name in "${roots[@]:341:9}"; do grep -Fx "Checking library: $name" SeventyOne.kernel; done
grep '^\[intern ' Pair46.kernel | LC_ALL=C sort > before
grep '^\[intern ' Table46.kernel | LC_ALL=C sort > table
grep '^\[intern ' SeventyOne.kernel | LC_ALL=C sort > after
test "$(LC_ALL=C comm -13 before table | wc -l)" = 2
test "$(LC_ALL=C comm -23 table after | wc -l)" = 0
test "$(LC_ALL=C comm -23 before after | wc -l)" = 0
test "$(LC_ALL=C comm -13 before after | wc -l)" = 11
{
    echo 'Require Import SeventyOne.'
    for q in "${audit[@]:1448:49}"; do echo "Check $q. Print Assumptions $q."; done
} > AuditG71.v
coqc "${args[@]}" AuditG71.v | sed 's/[[:blank:]]*$//' | cmp - "$results/disjoint-g71-review.txt"
coqc "${args[@]}" "$graph/AuditBound71.v" | sed 's/[[:blank:]]*$//' | cmp - <(gzip -dc "$results/disjoint-g71-joined.txt.gz")
python3 "$root/$graph/shapes46_controls.py" "${args[@]}" | cmp - "$results/disjoint-g71-tests.txt"
python3 "$root/$graph/check_shapes46.py" | cmp - "$results/disjoint-shapes46-counts.txt"
python3 "$root/$graph/check_last16.py" | cmp - "$results/disjoint-shapes46-remaining.txt"
python3 "$root/$graph/check_g71.py" | cmp - "$results/disjoint-g71-counts.txt"
python3 "$root/$graph/review_g71.py" --rebuilt "$tmp"
