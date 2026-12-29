#!/usr/bin/env bash
# Run from research/mean42 after search/nine/roots.sh
set -euo pipefail
python3 search/nine/render.py
cd search/nine
compile_price() {
    echo "Compiling $1"
    coqc -Q ../../proof '' -Q ../../../../coq Sunflower "$1.v"
}
compile_price Witnesses &
positive=$!
for m in TriRates TriDefs TriOrder; do compile_price "$m"; done
compile_price TriCheck &
rows=$!
compile_price TriBlocks
compile_price TriBook
wait "$rows"
compile_price TriRows
compile_price Nine
wait "$positive"
