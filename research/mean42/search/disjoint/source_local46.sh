#!/usr/bin/env bash
# Verify the shared dependency closure first, then the two local-cover modules.
set -euo pipefail
source "$(dirname "$0")/source_exact46.sh"
make -j3 -f Makefile.bound "$graph/LocalBases46.vo"
coqchk -bytecode-compiler yes "${args[@]}" -norec MixedCover46 -norec LocalBases46 > Local46.kernel 2>&1
grep -Fx 'Modules were successfully checked' Local46.kernel
for mod in MixedCover46 LocalBases46; do grep -Fx "Checking library: $mod" Local46.kernel; done
grep '^\[intern ' SeventyThree.kernel | LC_ALL=C sort > before
grep '^\[intern ' Local46.kernel | LC_ALL=C sort > after
test "$(LC_ALL=C comm -13 before after | wc -l)" = 2
{
    echo "Require Import LocalBases46."
    for q in "${audit[@]:1341:7}"; do echo "Check $q. Print Assumptions $q."; done
} > LocalAudit.v
coqc "${args[@]}" LocalAudit.v | sed 's/[[:blank:]]*$//' | cmp - "$results/disjoint-local46-review.txt"
python3 "$root/$graph/local46_controls.py" "${args[@]}" | cmp - "$results/disjoint-local46-tests.txt"
coqc "${args[@]}" "$graph/PrintPair46.v" > pair46.log
python3 "$root/$graph/check_local46.py" --coq pair46.log | cmp - "$results/disjoint-local46-counts.txt"
{
    echo "Require Import SeventyFour ${roots[*]:287:34}."
    for q in "${audit[@]:1153:195}"; do echo "Check $q. Print Assumptions $q."; done
} > Joint195.v
coqc "${args[@]}" Joint195.v | sed 's/[[:blank:]]*$//' | cmp - <(gzip -dc "$results/disjoint-local46-joined.txt.gz")
python3 "$root/$graph/review_local46.py" --rebuilt "$tmp"
