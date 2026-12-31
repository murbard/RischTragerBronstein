#!/usr/bin/env python3
"""(a280) The census of the union class ProblemU.cls = ProblemV.cls (a249) or ProblemZ.cls (a250),
both over ProblemW.cls (a235, with clsSQ3 of a248).

usage: census_union.py prep  tests/integrals.txt base.jsonl outside.txt
       census_union.py added tests/integrals.txt base.jsonl v.jsonl z.jsonl addedV.txt addedZ.txt
       census_union.py table tests/integrals.txt base.jsonl v.jsonl z.jsonl [runv.jsonl runz.jsonl]

base.jsonl: census_run.py with no CLSEVAL_ARGS on the test file; v.jsonl, z.jsonl: CLSEVAL_ARGS=--v,
--z on outside.txt; runv.jsonl, runz.jsonl: CLSEVAL_ARGS=--runv, --runz on addedV.txt, addedZ.txt.
`table` prints markdown and writes union-rows.tsv, union-numbers.json in the current directory."""
import sys, json, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from clw import cl

def clb(r):
    """cl of clw.py, with the sub-class clsSQ3 (a248) of ProblemW.cls."""
    k = cl(r)
    if (k is None or k[0] == 'unknown') and r[2].get('W_sq3') == '1':
        return ('ProblemW.cls', 'clsSQ3: a square root of a cubic in one exponential, with poles')
    return k

VF = [('V_xr', 'clsXr: a curve N(y) = x M(y), integrand with exp/log nodes'),
      ('V_expN', 'clsExpN: a curve N(y) = exp(x) M(y), integrand with further nodes'),
      ('V_sqh', 'sqRdH: square root of a square, homogeneous integrand, one branch'),
      ('V_rth', 'rtRdH: n-th root of an n-th power, homogeneous integrand, one branch'),
      ('V_sum', 'clsS: a sum part by part (class runs the decider on the parts)'),
      ('V_trigB', 'trigB over clsS (class = the reading answers)'),
      ('V_trigN', 'trigN over clsS (class = the reading answers)')]
ZF = [('Z_nq', 'clsNQ: reading of nqDecide, then decW (not the tool\'s inner decider)'),
      ('Z_lam', 'clsLam: lamDecide'),
      ('Z_akz', 'clsAKZ: reading of akzDecide, then decW (not the tool\'s inner decider)'),
      ('Z_akc', 'clsAKC: the class IS "akcDecideA answers"'),
      ('Z_mob', 'clsMob: reading of uDecideMob, then decW (not the tool\'s inner decider)'),
      ('Z_eig', 'clsEigSum: uDecideEigSum'), ('Z_hexp', 'clsHexp: hexpDecide'),
      ('Z_tq', 'clsTQR: tqChain'), ('Z_astq', 'clsAsTq: asTqS'), ('Z_asmore', 'clsAsMore: asMore'),
      ('Z_tl', 'clsTLR: tlChain, on a smaller class than the route'),
      ('Z_np', 'clsNPR: npChain'),
      ('Z_trigN', 'trigA over clsZ, arguments as parsed (class = the reading answers)'),
      ('Z_sf', 'trigA over clsZ, arguments up to constants, sfRead (class = the reading answers)'),
      ('Z_trigD', 'trigD over clsZ, dependent nodes normalized (function semantics)'),
      ('Z_frac', 'frac over clsZ (fracRead; class = the reading answers)'),
      ('Z_fracG', 'fracG over clsZ (fracReadG; class = the reading answers)')]

def vectors(path):
    vec = []; seen = set(); n = 0
    for l in open(path):
        l = l.rstrip("\n")
        if len(l) > 3 and l[0] in "EN" and l[1:4] == " | ":
            n += 1
            f = l[4:].strip()
            if f not in seen: seen.add(f); vec.append((l[0], f))
    return n, vec

def load(p):
    d = {}
    if p and os.path.exists(p):
        for l in open(p):
            r = json.loads(l); d[r[1]] = r
    return d

def over(r):
    return bool(r is not None and (r[4] or 'done' not in r[2]))

def first(r, flags):
    if r is None: return None
    for n, d in flags:
        if r[2].get(n) == '1': return d
    return None

def holds(r, flags):
    return [d for n, d in flags if r is not None and r[2].get(n) == '1']

mode = sys.argv[1]
nlines, vec = vectors(sys.argv[2]); base = load(sys.argv[3])
if mode == 'prep':
    with open(sys.argv[4], 'w') as fo:
        for w, f in vec:
            r = base.get(f); k = clb(r) if r else ('unknown', 'no census row')
            if k is None or k[0] == 'unknown': fo.write(f"{w} | {f}\n")
    sys.exit(0)
V = load(sys.argv[4]); Z = load(sys.argv[5])
if mode == 'added':
    with open(sys.argv[6], 'w') as fv, open(sys.argv[7], 'w') as fz:
        for w, f in vec:
            r = base.get(f); k = clb(r) if r else ('unknown', '')
            if k is None or k[0] == 'unknown':
                if first(V.get(f), VF): fv.write(f"{w} | {f}\n")
                if first(Z.get(f), ZF): fz.write(f"{w} | {f}\n")
    sys.exit(0)
RV = load(sys.argv[6]) if len(sys.argv) > 6 else {}
RZ = load(sys.argv[7]) if len(sys.argv) > 7 else {}
tot = collections.Counter(); thm = collections.Counter(); subW = collections.Counter()
fv = collections.Counter(); hv = collections.Counter(); fz = collections.Counter(); hz = collections.Counter()
exp = collections.Counter(); rows = []
def runres(R, w, f):
    r = R.get(f)
    if r is None: return 'not run'
    g = r[2].get('run')
    if g == w: return 'ok'
    if r[4]: return 'over the limit'
    if g is None: return 'no answer (the process ended without one)'
    return 'WRONG:' + str(g)
rv = collections.Counter(); rz = collections.Counter()
for w, f in vec:
    r = base.get(f); k = clb(r) if r else ('unknown', 'no census row')
    if k is not None and k[0] != 'unknown':
        tot['W'] += 1; thm[k[0]] += 1
        if k[0] == 'ProblemW.cls': subW[k[1]] += 1
        rows.append((w, f, 'before', '/'.join(k), '', '')); continue
    a = first(V.get(f), VF); b = first(Z.get(f), ZF)
    for d in holds(V.get(f), VF): hv[d] += 1
    for d in holds(Z.get(f), ZF): hz[d] += 1
    if a: fv[a] += 1
    if b: fz[b] += 1
    if a and b: st = 'V and Z'
    elif a: st = 'V only'
    elif b: st = 'Z only'
    elif k is not None or over(V.get(f)) or over(Z.get(f)) or f not in V or f not in Z: st = 'unknown'
    else: st = 'outside'
    tot[st] += 1
    if a or b: exp[w] += 1
    x = runres(RV, w, f) if a else ''; y = runres(RZ, w, f) if b else ''
    if a: rv[x] += 1
    if b: rz[y] += 1
    rows.append((w, f, st, (a or '') + (' || ' if a and b else '') + (b or ''), x, y))
inW = tot['W']; nV = tot['V only'] + tot['V and Z']; nZ = tot['Z only'] + tot['V and Z']
nU = tot['V only'] + tot['Z only'] + tot['V and Z']
print(f"lines {nlines}, distinct formulas {len(vec)}\n")
print("| | formulas |\n|---|---|")
print(f"| in `ProblemW.cls` (classes through a235, with `clsSQ3` of a248) | {inW} |")
print(f"| added by `ProblemV.cls` (a249) | {nV} |")
print(f"| added by `ProblemZ.cls` (a250) | {nZ} |")
print(f"| … of these in both | {tot['V and Z']} |")
print(f"| **in the union `ProblemU.cls`** | **{inW + nU}** |")
print(f"| in `ProblemV.cls` | {inW + nV} |")
print(f"| in `ProblemZ.cls` | {inW + nZ} |")
print(f"| unknown (a class check over the time limit) | {tot['unknown']} |")
print(f"| outside | {tot['outside']} |")
print("\n| theorem of the first class that holds (older classes) | formulas |\n|---|---|")
for k, v in thm.most_common(): print(f"| `{k}` | {v} |")
for k, v in subW.most_common(): print(f"|   … `ProblemW.cls`: {k} | {v} |")
print("\n| sub-class of `ProblemV.cls` (outside `ProblemW.cls`) | first | holds |\n|---|---|---|")
for n, d in VF: print(f"| {d} | {fv[d]} | {hv[d]} |")
print("\n| sub-class of `ProblemZ.cls` (outside `ProblemW.cls`) | first | holds |\n|---|---|---|")
for n, d in ZF: print(f"| {d} | {fz[d]} | {hz[d]} |")
print(f"\nexpected verdicts of the added formulas: {dict(exp)}")
print(f"run check --runv on the formulas added by V: {dict(rv)}")
print(f"run check --runz on the formulas added by Z: {dict(rz)}")
with open('union-rows.tsv', 'w') as fo:
    fo.write('expected\tformula\tstatus\tclass\trunv\trunz\n')
    for row in rows: fo.write('\t'.join(row) + '\n')
json.dump({'LINES': nlines, 'DISTINCT': len(vec), 'INW': inW, 'V': nV, 'Z': nZ, 'BOTH': tot['V and Z'],
           'UNION': inW + nU, 'UNKNOWN': tot['unknown'], 'OUTSIDE': tot['outside'],
           'RUNV': dict(rv), 'RUNZ': dict(rz)}, open('union-numbers.json', 'w'), indent=1)
