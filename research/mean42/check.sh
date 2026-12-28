#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results
coqc --version
python3 --version
bash build-base.sh
cd proof
for name in Parity Pressure Energy Lift Dual Blocks SplitCost Rebate Mean15 Spectrum Tables Integer Bounds Tests Matching Gluing Band HeavyTable Dense Heavy Final; do
  echo "Compiling $name"
  coqc -Q ../../../coq Sunflower "$name.v"
done
echo "Recursive check including the upstream and the standard library"
coqchk -bytecode-compiler yes -Q ../../../coq Sunflower Final >../results/recursive.log 2>&1
tail -n 1 ../results/recursive.log
grep -q 'Modules were successfully checked' ../results/recursive.log
cd ..
python3 search/test.py
python3 search/mutations.py
(cd proof; python3 ../search/witness.py)
