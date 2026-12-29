#!/usr/bin/env bash
# Run from research/mean42 after fees.sh.
set -euo pipefail
python3 search/nine/retain.py
cd search/nine
compile_star() {
    echo "Compiling $1"
    coqc -Q ../../proof '' -Q ../../../../coq Sunflower "$1.v"
}
pids=()
for i in 0 1 2; do
    (compile_star "Keep$i" && compile_star "Keep$((i+3))") &
    pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
test "$failed" = 0
for name in Catalogue15 Ten Neighbours16 Hist15 NamedDegrees; do compile_star "$name"; done
