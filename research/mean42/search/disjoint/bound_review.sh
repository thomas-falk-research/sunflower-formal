#!/usr/bin/env bash
# After building through Coverage13, replay the unconditional bound alone.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
source <(grep -E '^(roots|audit)=' check.sh)
args=(-Q "$here/../../proof" '' -Q "$here/../../../../coq" Sunflower)
tmp=$(mktemp -d)
echo "Review directory $tmp"
python3 eighty_check.py
python3 path79.py
python3 eleven.py
python3 g79.py
python3 ninepath.py
python3 sparse.py
python3 coupled.py
python3 wagner.py
python3 mixed.py
python3 g78.py
# The first 185 modules and 437 reports are the previous triangle inventory.
modules=("${roots[@]:185:35}")
queries=("${audit[@]:437:278}")
test "${modules[0]}" = Eighty
test "${modules[34]}" = SeventySeven
test "${queries[277]}" = SeventySeven.upper_bound_4_3_78
for f in "${modules[@]}"; do coqc "${args[@]}" "$f.v"; done
(cd "$tmp"; python3 "$here/path_controls.py" "${args[@]}" -Q "$here" '')
(cd "$tmp"; python3 "$here/eleven_controls.py" "${args[@]}" -Q "$here" '')
(cd "$tmp"; python3 "$here/g79_controls.py" "${args[@]}" -Q "$here" '')
(cd "$tmp"; python3 "$here/nine_controls.py" "${args[@]}" -Q "$here" '')
(cd "$tmp"; python3 "$here/sparse_controls.py" "${args[@]}" -Q "$here" '')
(cd "$tmp"; python3 "$here/wheel_controls.py" "${args[@]}" -Q "$here" '')
(cd "$tmp"; python3 "$here/g78_controls.py" "${args[@]}" -Q "$here" '')
{
    echo 'Require Import SeventySeven.'
    for q in "${queries[@]}"; do echo "Check $q. Print Assumptions $q."; done
} > "$tmp/BoundReview.v"
coqc "${args[@]}" "$tmp/BoundReview.v" | tee "$tmp/assumptions.log"
test "$(grep -c '^Closed under the global context' "$tmp/assumptions.log")" = "${#queries[@]}"
coqchk -bytecode-compiler yes "${args[@]}" SeventySeven >"$tmp/kernel.log" 2>&1
for f in "${modules[@]}"; do grep -Fx "Checking library: $f" "$tmp/kernel.log"; done
grep -Fx 'Modules were successfully checked' "$tmp/kernel.log"
