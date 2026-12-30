#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results
coqc --version
python3 --version
bash build-base.sh
cd proof
modules=(
  Parity Pressure Energy Lift Dual Blocks SplitCost Rebate Mean15 Spectrum
  Tables Integer Bounds Tests Matching Gluing Band HeavyTable Dense Heavy Final
  Rates JointTable Ledger PairRows SplitLinks Across Increments MarkedTable
  Correction Balance MarkedRows OverlapBound OverlapTests
  ColourRates ColourBook ColourTable ColourPay ColourRows ColourBound
  PairMultiplicity NeighbourControl ExteriorRates ExteriorBook ExteriorTable ExteriorPay
  Tetra TightRows ExteriorRows ShadowCap TetraCap Six Five Identities Records SixEdges
  FacePacking FacePeak FaceDebit CrossBudget SharedCut FaceRates FacePrice FaceRows FaceBound
  PeakRates PeakDefs PeakCheck PeakPrice PeakRows PeakBound
  SignalRates SignalDefs SignalCheck SignalBook SignalRows Seven
  Extend Packing SearchSound ExtCert TwinCert Projection Obstruction SecondCert Second Rooted
  MixRates MixDefs MixBlocks MixCheck MixOrder MixBook MixRows Eight
)
for name in "${modules[@]}"; do
  echo "Compiling $name"
  coqc -Q ../../../coq Sunflower "$name.v"
done
echo "Compiling three additional books and checking the complete dependency closure"
cd ..
python3 search/eight/check_refined.py
python3 search/test.py
python3 search/overlap/verify.py
python3 search/overlap/check_colours.py
python3 search/named/certificate.py
python3 search/named/controls.py
python3 search/faces/replay.py
python3 search/faces/replay_peak.py
python3 search/seven/replay.py
python3 search/faces/check_cuts.py
python3 search/seven/census.py
python3 search/seven/examine.py
python3 search/seven/limit.py
python3 search/seven/stars.py
python3 search/eight/roots.py
python3 search/eight/replay.py
python3 search/eight/refined_coverage.py --rates
python3 search/eight/refined_coverage.py
python3 search/eight/coverage.py
python3 search/eight/review.py
python3 search/eight/cycles.py
python3 search/eight/frontier.py
python3 search/eight/shapes16.py
python3 search/eight/prospects.py
python3 search/mutations.py
(cd proof; python3 ../search/witness.py)
python3 search/named/assumptions.py

# Additional five-cycle theorem, separate from the main roots.
python3 search/eight/check_cycle.py

# Include both exceptional catalogues, zero slack and the marked completion graphs.
bash search/nine/check.sh --with-range

# Disjointness graph on unrestricted support.
bash search/disjoint/check.sh
