#!/usr/bin/env python3
"""usage: census_z.py tests/integrals.txt old-census.jsonl new-base.jsonl z.jsonl routes-nocert.jsonl[,more] routes-default.jsonl[,more]
The census at e70de53 with the classes of ProblemZ (a250): totals before/after and the vectors
outside by the route that answers them in --nocert."""
import sys, json, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from clw import cl
from routekey import route
tests, oldc, newc, zc, rn, rd = sys.argv[1:7]
def load(ps, key=1):
    d = {}
    for p in ps.split(","):
        if not os.path.exists(p): continue
        for l in open(p):
            r = json.loads(l); d[r[key]] = r
    return d
base = load(oldc); base.update(load(newc)); z = load(zc); RN = load(rn); RD = load(rd)
ZF = [("Z_nq", "clsNQ: nqDecide over clsW"), ("Z_lam", "clsLam: lamDecide"),
      ("Z_akz", "clsAKZ: akzDecide over clsW"), ("Z_akc", "clsAKC: akcDecideA (a check)"),
      ("Z_mob", "clsMob: uDecideMobG over clsW"), ("Z_eig", "clsEigSum: uDecideEigSum"),
      ("Z_hexp", "clsHexp: hexpDecide"),
      ("Z_tq", "clsTQR: tqChain"), ("Z_astq", "clsAsTq: asTqS"), ("Z_asmore", "clsAsMore: asMore"),
      ("Z_tl", "clsTLR: tlChain"), ("Z_np", "clsNPR: npChain"),
      ("Z_trigN", "trigA over clsZ, arguments as parsed"),
      ("Z_sf", "trigA over clsZ, arguments up to constants (sfRead)"),
      ("Z_trigD", "trigD over clsZ (dependent nodes normalized)"),
      ("Z_frac", "frac over clsZ (fracRead)"), ("Z_fracG", "fracG over clsZ (fracReadG)")]
vec = []; seen = set()
for l in open(tests):
    l = l.rstrip("\n")
    if len(l) > 3 and l[0] in "EN" and l[1:4] == " | ":
        f = l[4:].strip()
        if f not in seen: seen.add(f); vec.append((l[0], f))
def rt(b):
    return route(b[4]).replace(' on', '') if b else '(not in the dump)'
tot = collections.Counter(); sub = collections.Counter()
per = collections.defaultdict(lambda: [0, 0, 0, 0, ''])   # all, in before, added, outside, example
rows = []
for w, f in vec:
    r = base.get(f)
    k = cl(r) if r else ('unknown', 'no census row')
    zz = z.get(f)
    zk = None
    if (k is None or k[0] == 'unknown') and zz:
        for n, d in ZF:
            if zz[2].get(n) == '1': zk = d; break
    zto = bool(zz and (zz[4] or 'done' not in zz[2]))
    if k is not None and k[0] != 'unknown': st = 'before'
    elif zk: st = 'added'
    elif k is not None or zto: st = 'unknown'
    else: st = 'outside'
    tot[st] += 1
    if zk: sub[zk] += 1
    r1 = rt(RN.get(f)); p = per[r1]; p[0] += 1
    if st == 'before': p[1] += 1
    elif st == 'added': p[2] += 1
    else:
        p[3] += 1; p[4] = p[4] or f
    rows.append((w, f, st, zk or ('/'.join(k) if k else '-'), r1, rt(RD.get(f))))
print("distinct formulas", len(vec)); print(dict(tot))
for k, v in sub.most_common(): print(v, '\t', k)
with open("z-rows.tsv", "w") as fo:
    fo.write("expected\tformula\tstatus\tclass\troute (--nocert)\troute (default)\n")
    for r in rows: fo.write('\t'.join(r) + '\n')
with open("z-by-route-nocert.tsv", "w") as fo:
    fo.write("route (--nocert)\tformulas\tin ProblemW.cls\tadded by ProblemZ.cls\toutside or unknown\texample outside\n")
    for k, p in sorted(per.items(), key=lambda t: -(t[1][2] + t[1][3])):
        fo.write(f"{k}\t{p[0]}\t{p[1]}\t{p[2]}\t{p[3]}\t{p[4]}\n")
