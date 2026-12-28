#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
up=$(cd ../.. && pwd)
(cd "$up";coq_makefile -f _CoqProject -o Makefile.coq;make -f Makefile.coq -j3 coq/CensusSearch.vo coq/LinkCombine.vo coq/CensusDemo.vo coq/LinkCeiling.vo)
cd proof
for name in Cut WeightedRoot TripleCensus Views Profiles Bridge Core Trace Plans Selected Links Weights Frame Book Cells Transport Templates Atlas Force Caps Colors Tips Block Three Special Accept Order Encoding Transfer48 Concrete Controls Sharp;do
  echo "Compiling $name"
  coqc -Q "$up/coq" Sunflower "$name.v"
done
