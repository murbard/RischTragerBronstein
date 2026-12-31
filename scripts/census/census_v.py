#!/usr/bin/env python3
"""usage: census_v.py old-census.jsonl new-full.jsonl v.jsonl tests/integrals.txt nocert-routes.jsonl [runv.jsonl]
(a249) The census with ProblemV: the class of each vector by the flags of a235's census
(old-census, and new-full for the vectors added since), then the flags of `clseval --v` (v.jsonl)
for the vectors outside ProblemW.cls. Prints the tables (markdown) and writes numbers.json,
census-v-rows.tsv."""
import json, sys, collections, os
_d = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _d); sys.path.insert(0, os.path.join(_d, 'census'))
from census_tab_cl import cl
from routekey import route
old = {}
for fn in sys.argv[1:3]:
    for l in open(fn):
        r = json.loads(l); old[r[1]] = r
V = {}
for l in open(sys.argv[3]):
    r = json.loads(l); V[r[1]] = r
vec = []
seen = set()
nlines = 0
for l in open(sys.argv[4]):
    l = l.rstrip("\n")
    if len(l) > 3 and l[0] in "EN" and l[1:4] == " | ":
        nlines += 1
        f = l[4:].strip()
        if f not in seen:
            seen.add(f); vec.append((l[0], f))
rn = {}
for l in open(sys.argv[5]):
    r = json.loads(l); rn[r[1]] = r
RV = {}
if len(sys.argv) > 6:
    for l in open(sys.argv[6]):
        r = json.loads(l); RV[r[1]] = r
def clv(r):
    d = r[2]
    f = lambda k: d.get(k) == '1'
    if f('V_xr'): return 'clsXr: a curve N(y) = x M(y), integrand with exp/log nodes, read in y'
    if f('V_expN'): return 'clsExpN: a curve N(y) = exp(x) M(y), integrand with further nodes, read in y'
    if f('V_sqh'): return 'sqRdH: square root of a square, homogeneous integrand, one branch'
    if f('V_rth'): return 'rtRdH: n-th root of an n-th power, homogeneous integrand, one branch'
    if f('V_sum'): return 'clsS: a sum part by part (at most one part decided not elementary)'
    if f('V_trigB'): return 'trigB over clsS'
    if f('V_trigN'): return 'trigN over clsS'
    return None
c = collections.Counter(); rows = []
for e, f in vec:
    r = old.get(f)
    k = cl(r) if r else ('missing', 'no census line')
    if k is not None and k[0] not in ('unknown', 'missing'):
        c[('before', k[0])] += 1; cls = '/'.join(k)
    else:
        v = V.get(f)
        kv = clv(v) if v else None
        if kv:
            c[('V', kv)] += 1; cls = 'ProblemV.cls/' + kv
        elif k is not None:
            c[('unk', k[0])] += 1; cls = k[0]
        elif v is not None and (v[4] or 'done' not in v[2]):
            c[('unk', 'V check over the time limit')] += 1; cls = 'unknown-V'
        else:
            c[('out', '')] += 1; cls = '-'
    b = rn.get(f)
    rows.append((e, f, cls, route(b[4]).replace(' on', '') if b else ''))
inW = sum(v for k, v in c.items() if k[0] == 'before')
inV = sum(v for k, v in c.items() if k[0] == 'V')
unk = sum(v for k, v in c.items() if k[0] == 'unk')
out = c[('out', '')]
print(f'lines {nlines}, distinct {len(vec)}; in ProblemW.cls {inW}; added by ProblemV.cls {inV}; '
      f'in ProblemV.cls {inW + inV}; unknown {unk}; outside {out}')
print('\n| sub-class of `ProblemV.cls` (new) | vectors |\n|---|---|')
for k, v in sorted(c.items(), key=lambda t: -t[1]):
    if k[0] == 'V': print(f'| {k[1]} | {v} |')
for k, v in c.items():
    if k[0] == 'unk': print('unknown:', k[1], v)
per = collections.defaultdict(lambda: [0, 0, 0, 0])
for e, f, cls, rt in rows:
    if not rt: continue
    p = per[rt]; p[0] += 1
    if cls.startswith('ProblemV'): p[2] += 1
    elif cls in ('-', 'unknown', 'unknown-V', 'missing'): p[3] += 1
    else: p[1] += 1
print('\n| route (`--nocert`, dumps of a227/a235) | vectors | in `ProblemW.cls` | added by `ProblemV.cls` | outside |\n|---|---|---|---|---|')
for k, p in sorted(per.items(), key=lambda t: -t[1][2])[:25]:
    if p[2]: print(f'| `{k[:60]}` | {p[0]} | {p[1]} | {p[2]} | {p[3]} |')
with open('census-v-rows.tsv', 'w') as fo:
    fo.write('expected\tformula\tclass\troute (--nocert)\n')
    for row in rows: fo.write('\t'.join(row) + '\n')
nb = collections.Counter()
for e, f, cls, rt in rows:
    if cls.startswith('ProblemV') and f in RV:
        d = RV[f][2]
        g = d.get('run')
        nb['ok' if g == e else ('over' if (RV[f][4] or 'done' not in d) else 'bad:' + str(g))] += 1
print('\nrun check:', dict(nb))
json.dump({'LINES': nlines, 'DISTINCT': len(vec), 'INW': inW, 'V': inV, 'INV': inW + inV, 'UNK': unk,
           'OUT': out, 'SUB': {k[1]: v for k, v in c.items() if k[0] == 'V'},
           'S': per.get('uDecideS'), 'RUN': dict(nb)}, open('numbers.json', 'w'), indent=1)
