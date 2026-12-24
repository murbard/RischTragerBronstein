#!/usr/bin/env python3
"""usage: census_run.py BIN tests/integrals.txt out.jsonl [nproc] [limit s]
Runs clseval on every vector; one JSON line [expected, formula, flags dict, seconds, timed_out].
CLSEVAL_ARGS=--run in the environment: the value of the total decision instead of the classes."""
import subprocess, sys, json, time, os
from concurrent.futures import ThreadPoolExecutor
B, path, out = sys.argv[1:4]
nproc = int(sys.argv[4]) if len(sys.argv) > 4 else 6
lim = float(sys.argv[5]) if len(sys.argv) > 5 else 60.0
EXTRA = os.environ.get("CLSEVAL_ARGS", "").split()
vec = []
for l in open(path):
    l = l.rstrip("\n")
    if len(l) > 3 and l[0] in "EN" and l[1:4] == " | ":
        vec.append((l[0], l[4:].strip()))
def run(v):
    t = time.time(); to = False
    try:
        p = subprocess.run([B] + EXTRA + [v[1]], capture_output=True, text=True, timeout=lim)
        o = p.stdout
    except subprocess.TimeoutExpired as e:
        o = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or ""); to = True
    d = {}
    for tok in o.split():
        if "=" in tok:
            k, x = tok.split("=", 1); d[k] = x
    return [v[0], v[1], d, round(time.time() - t, 2), to]
with ThreadPoolExecutor(nproc) as ex, open(out, "w") as f:
    for r in ex.map(run, vec):
        f.write(json.dumps(r) + "\n")
