#!/usr/bin/env bash
# Standalone clean build for the disjointness dependency closure.
set -euo pipefail
cd "$(dirname "$0")/../.."
sha256sum -c --quiet SHA256SUMS
bash build-base.sh
cd proof
for mod in Parity Pressure Energy Lift Dual Blocks SplitCost Rebate Mean15 Spectrum Tables Integer Bounds Tests Matching Gluing Band Dense Rates Ledger SplitLinks SixEdges; do
    echo "Compiling $mod"
    coqc -Q ../../../coq Sunflower "$mod.v"
done
cd ..
if [[ ${1:-} == --bound ]]; then
    cd search/disjoint
    source <(grep "^roots=" check.sh)
    for f in "${roots[@]}"; do
        coqc -Q ../../proof "" -Q ../../../../coq Sunflower "$f.v"
        if [[ $f == Coverage13 ]]; then break; fi
    done
    bash bound_review.sh
    cd ../..
else
    bash search/disjoint/check.sh
fi
sha256sum -c --quiet SHA256SUMS
