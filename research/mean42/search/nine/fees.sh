#!/usr/bin/env bash
# Run from research/mean42 after prices.sh.
set -euo pipefail
python3 search/nine/retain.py --leaves-only
python3 search/nine/render15.py
cd search/nine
compile_fee() {
    echo "Compiling $1"
    coqc -Q ../../proof '' -Q ../../../../coq Sunflower "$1.v"
}
for m in Census15 Leaves15 Domain15 FullChart Fees15; do compile_fee "$m"; done
compile_fee Audit15 &
audit=$!
for m in StarRates StarDefs StarOrder; do compile_fee "$m"; done
compile_fee StarCheck &
table=$!
compile_fee StarBlocks
compile_fee StarBook
wait "$audit"
compile_fee StarCost
wait "$table"
compile_fee StarRows
