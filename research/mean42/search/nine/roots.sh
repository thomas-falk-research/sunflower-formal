#!/usr/bin/env bash
# Run from research/mean42 after compiling proof/ and its dependencies.
set -euo pipefail
python3 search/nine/generate.py
cd search/nine
compile_root() {
    echo "Compiling $1"
    coqc -Q ../../proof '' -Q ../../../../coq Sunflower "$1.v"
}
for module in Quick Term Tasks Names3 Project3 Shape; do compile_root "$module"; done
pids=()
for i in 0 1 2 3; do compile_root "Batch$i" & pids+=("$!"); done
fail=0
for pid in "${pids[@]}"; do wait "$pid" || fail=1; done
test "$fail" = 0
compile_root FivePatterns
