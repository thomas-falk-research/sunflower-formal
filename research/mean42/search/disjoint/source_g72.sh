#!/usr/bin/env bash
# Fresh build of the unconditional bound. No compiled project files are copied.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
root=$PWD
research=research/mean42
graph=$research/search/disjoint
results=$root/$research/results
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
make -j3 -f Makefile.bound "$graph/SeventyTwo.vo"
source <(grep -E '^(roots|audit)=' "$root/$graph/check.sh")
coqchk -bytecode-compiler yes "${args[@]}" SeventyTwo > SeventyTwo.kernel 2>&1
grep -Fx 'Modules were successfully checked' SeventyTwo.kernel
grep '^Checking library:' SeventyTwo.kernel | LC_ALL=C sort > libraries
gzip -dc "$results/disjoint-g72-kernel.log.gz" | grep '^Checking library:' | LC_ALL=C sort | cmp - libraries

{
    echo 'Require Import SeventyTwo.'
    for q in "${audit[@]:1348:52}"; do echo "Check $q. Print Assumptions $q."; done
} > Audit72.v
coqc "${args[@]}" Audit72.v | sed 's/[[:blank:]]*$//' | cmp - "$results/disjoint-g72-review.txt"
coqc "${args[@]}" "$graph/AuditBound72.v" | sed 's/[[:blank:]]*$//' | cmp - <(gzip -dc "$results/disjoint-g72-joined.txt.gz")
python3 "$root/$graph/g72_controls.py" "${args[@]}" | cmp - "$results/disjoint-g72-tests.txt"
python3 "$root/$graph/check_g72.py" | cmp - "$results/disjoint-g72-counts.txt"
python3 "$root/$graph/review_g72.py" --rebuilt "$tmp"
