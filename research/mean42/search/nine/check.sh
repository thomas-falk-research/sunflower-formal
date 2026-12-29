#!/usr/bin/env bash
# Standalone extension to the main build. Run after the baseline proof modules.
set -euo pipefail
cd "$(dirname "$0")/../.."
if ! python3 -c 'raise SystemExit(not __debug__)'; then
    echo 'Enable Python assertions' >&2
    exit 1
fi
bash search/nine/roots.sh
bash search/nine/prices.sh
bash search/nine/fees.sh
bash search/nine/finish.sh
python3 search/nine/audit.py
bash search/nine/replay.sh
