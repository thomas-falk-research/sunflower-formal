#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
python3 search/zero/retain16.py
python3 search/zero/represent.py
python3 search/zero/price.py
python3 search/zero/coverage.py | cmp - results/zero-counts.txt
python3 search/zero/review.py | cmp - results/zero-replay.txt
python3 search/zero/probes.py | cmp - results/zero-labelled.txt
echo 'PASS exact costs, histogram ledger and labelled records through ten exceptions'
