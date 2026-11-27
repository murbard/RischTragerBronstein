#!/usr/bin/env bash
# Strict mode: how much of a test file is answered by `rtb --total`, i.e. only by the total
# integrators with a theorem (no substitution, no search bound, no unverified rewriting).
# usage: scripts/bench-total.sh [timeout-seconds] [file]
cd "$(dirname "$0")/.."
limit=${1:-20}; file=${2:-tests/integrals.txt}
ok=0; bad=0; out=0; slow=0; n=0
while IFS='|' read -r want f; do
  want=$(echo "$want" | tr -d ' '); f=$(echo "$f" | sed 's/^ *//')
  case "$want" in E|N) ;; *) continue;; esac
  n=$((n+1))
  res=$(timeout "$limit" ./.lake/build/bin/rtb --total "$f" 2>/dev/null); rc=$?
  if [ $rc -eq 124 ]; then slow=$((slow+1)); echo "timeout  $want  $f"; continue; fi
  if echo "$res" | grep -q "outside the class"; then out=$((out+1)); echo "outside  $want  $f"; continue; fi
  if echo "$res" | grep -q "not elementary"; then got=N; else got=E; fi
  if [ "$got" = "$want" ]; then ok=$((ok+1)); echo "ok       $want  $f"; else bad=$((bad+1)); echo "WRONG    $want  $f"; fi
done < "$file"
echo "strict mode: answered correctly $ok of $n, wrong $bad, outside the class $out, timeout(${limit}s) $slow"
