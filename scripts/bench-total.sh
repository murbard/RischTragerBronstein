#!/usr/bin/env bash
# Strict mode: how much of a test file is answered by `rtb --total`, i.e. only by the total
# integrators with a theorem (no substitution, no search bound, no unverified rewriting).
# usage: scripts/bench-total.sh [timeout-seconds] [file]
# The work is done by scripts/bench.py --total (one rule for reading the answer, a203).
exec python3 "$(dirname "$0")/bench.py" "${1:-20}" "${2:-tests/integrals.txt}" --total
