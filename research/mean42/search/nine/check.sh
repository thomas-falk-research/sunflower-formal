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
if [[ ${1:-} == --with-range ]]; then
    # The combined recursive invocation covers all three earlier roots as
    # well as the three new schedules. Both module inventories are checked.
    python3 search/nine/audit.py --assumptions-only
    python3 search/range/check.py --with-eleven
    bash search/zero/replay.sh
    python3 search/eleven/cases.py | cmp - results/eleven-counts.txt
    python3 search/eleven/recheck.py | cmp - results/eleven-replay.txt
    python3 search/eleven/intersection.py | cmp - results/eleven-spectrum.txt
    python3 search/small/pair_roles.py | cmp - results/short-pairs.txt
    python3 search/small/coverage_short.py | cmp - results/short-counts.txt
    python3 search/small/review_short.py | cmp - results/short-replay.txt
    python3 search/range/ledger.py | cmp - results/range-counts.txt
    python3 search/range/review.py | cmp - results/range-replay.txt
    python3 search/range/pinned.py | cmp - results/range-pinned.txt
else
    python3 search/nine/audit.py
fi
bash search/nine/replay.sh
