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
make -j3 -f Makefile.bound "$graph/SeventyThree.vo" "$graph/SeventyFour.vo"
source <(grep -E '^(roots|audit)=' "$root/$graph/check.sh")
coqchk -bytecode-compiler yes "${args[@]}" SeventyThree > SeventyThree.kernel 2>&1
grep -Fx 'Modules were successfully checked' SeventyThree.kernel
grep '^Checking library:' SeventyThree.kernel | LC_ALL=C sort > libraries
gzip -dc "$results/disjoint-g73-kernel.log.gz" | grep '^Checking library:' | LC_ALL=C sort | cmp - libraries
for key in shapes47 g73; do
    case $key in
        shapes47) mod=Shapes47; queries=("${audit[@]:1217:14}");;
        g73) mod=SeventyThree; queries=("${audit[@]:1231:97}");;
    esac
    {
        echo "Require Import $mod."
        for q in "${queries[@]}"; do echo "Check $q. Print Assumptions $q."; done
    } > AuditOne.v
    coqc "${args[@]}" AuditOne.v > "$mod.log"
    test "$(grep -c '^Closed under the global context' "$mod.log")" = "${#queries[@]}"
    sed 's/[[:blank:]]*$//' "$mod.log" | cmp - "$results/disjoint-$key-review.txt"
    python3 "$root/$graph/${key}_controls.py" "${args[@]}" | tee "$key.tests"
    cmp "$key.tests" "$results/disjoint-$key-tests.txt"
done
coqc "${args[@]}" "$graph/AuditBound73.v" | sed 's/[[:blank:]]*$//' | cmp - <(gzip -dc "$results/disjoint-g73-joined.txt.gz")
for key in threshold9 window69 shapes47 g73; do
    python3 "$root/$graph/review_$key.py" --rebuilt "$tmp"
done
python3 "$root/$graph/check_shapes47.py" | cmp - "$results/disjoint-shapes47-counts.txt"
python3 "$root/$graph/exterior47.py" | cmp - "$results/disjoint-shapes47-exterior.txt"
python3 "$root/$graph/orbit73.py"
python3 "$root/$graph/demands47.py" | cmp - "$results/disjoint-g73-counts.txt"
python3 "$root/$graph/check_g73.py" | cmp - "$results/disjoint-g73-replay.txt"
