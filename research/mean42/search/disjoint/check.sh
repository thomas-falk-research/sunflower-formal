#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
roots=(Neighbourhoods Pentagon Seventh Transversals)
audit=(edges69 graph69 induced table_checked classify point_count support_size trace seeds twelve_or_thirty via_pentagons fourth_layer max12 charge_sum dense_graph floor18 capped_pentagon catalogue_covers transversal_min separated_min star_dichotomy intersecting30)
python3 finite.py
tmp=$(mktemp -d)
for f in "${roots[@]}"; do
    cp "$f.v" "$tmp/"
done
here=$PWD
args=(-Q "$here/../../proof" '' -Q "$here/../../../../coq" Sunflower)
cd "$tmp"
for f in "${roots[@]}"; do coqc "${args[@]}" "$f.v"; done
{
    echo "Require Import ${roots[*]}."
    for f in "${audit[@]}"; do
        echo "Check $f. Print Assumptions $f."
    done
} > Review.v
coqc "${args[@]}" Review.v | tee review.log
test "$(grep -c '^Closed under the global context' review.log)" = "${#audit[@]}"
coqchk -bytecode-compiler yes "${args[@]}" "${roots[@]}" > kernel.log 2>&1
for f in "${roots[@]}"; do grep -Fx "Checking library: $f" kernel.log; done
grep -Fx 'Modules were successfully checked' kernel.log
echo "Full review and kernel logs in $tmp"
