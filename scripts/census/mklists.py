#!/usr/bin/env python3
"""usage: mklists.py old-census.jsonl [new-full.jsonl] tests/integrals.txt outdir
(a249) missing.txt: vectors without a census line; outside.txt: vectors not in ProblemW.cls."""
import json, sys, os
_d = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _d); sys.path.insert(0, os.path.join(_d, 'census'))
from census_tab_cl import cl
old = {}
for fn in sys.argv[1:-2]:
    for l in open(fn):
        r = json.loads(l); old[r[1]] = r
seen = set(); miss = []; out = []
for l in open(sys.argv[-2]):
    l = l.rstrip("\n")
    if len(l) > 3 and l[0] in "EN" and l[1:4] == " | ":
        f = l[4:].strip()
        if f in seen: continue
        seen.add(f)
        r = old.get(f)
        if r is None: miss.append(l)
        else:
            k = cl(r)
            if k is None or k[0] == 'unknown': out.append(l)
d = sys.argv[-1]
open(d + '/missing.txt', 'w').write(''.join(x + '\n' for x in miss))
open(d + '/outside.txt', 'w').write(''.join(x + '\n' for x in out))
print(len(seen), 'distinct;', len(miss), 'missing;', len(out), 'outside ProblemW.cls')
