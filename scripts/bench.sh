#!/bin/bash
# Run the standard integrals of tests/integrals.txt through the `rtb` executable, one process per
# formula, and report the answer, whether it is the expected one, and the wall time.
#   usage: scripts/bench.sh [time limit per formula in seconds, default 20] [test file]
# The work is done by scripts/bench.py, so that there is one rule for reading the answer (the
# answer line alone, a203); this script only keeps the old name.
exec python3 "$(dirname "$0")/bench.py" "${1:-20}" "${2:-tests/integrals.txt}"
