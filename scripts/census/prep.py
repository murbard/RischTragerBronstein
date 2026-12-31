#!/usr/bin/env python3
"""usage: prep.py tests/integrals.txt census-final.jsonl(a235) outdir
Writes outdir/new.txt (vectors of the test file that the a235 census does not have) and
outdir/outside.txt (vectors outside ProblemW.cls or unknown in that census), as 'E | f' lines."""
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from clw import cl
tests, cen, out = sys.argv[1:4]
old = {}
for l in open(cen):
    r = json.loads(l); old[r[1]] = r
vec = []; seen = set()
for l in open(tests):
    l = l.rstrip("\n")
    if len(l) > 3 and l[0] in "EN" and l[1:4] == " | ":
        f = l[4:].strip()
        if f in seen: continue
        seen.add(f); vec.append((l[0], f))
with open(out + "/new.txt", "w") as fn, open(out + "/outside.txt", "w") as fo:
    for w, f in vec:
        if f not in old: fn.write(f"{w} | {f}\n")
        else:
            k = cl(old[f])
            if k is None or k[0] == 'unknown': fo.write(f"{w} | {f}\n")
print(len(vec), "distinct formulas")
