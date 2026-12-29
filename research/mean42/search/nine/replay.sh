#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
python3 -c 'raise SystemExit(not __debug__)'
for s in replay coverage verify_runs check15 coverage10 check_named10 corrupt; do
    echo "Replaying $s"
    python3 "search/nine/$s.py"
done
python3 search/nine/lex15.py | cmp - results/ten-lex15.txt
echo "PASS independent degree-15 traversal"
