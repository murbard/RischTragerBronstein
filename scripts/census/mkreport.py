#!/usr/bin/env python3
"""usage: mkreport.py census.jsonl routes-default.jsonl routes-nocert.jsonl runcheck.jsonl
Markdown tables of the census (stdout)."""
import json, collections, sys, os
sys.argv_keep = sys.argv[:]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
argv = sys.argv; sys.argv = [argv[0], argv[1], argv[2]]
import census_tab as ct
rs = ct.rs
rb = ct.rb
rn = {json.loads(l)[1]: json.loads(l) for l in open(argv[3])}
rc = {}
if len(argv) > 4 and os.path.exists(argv[4]):
    rc = {json.loads(l)[1]: json.loads(l) for l in open(argv[4])}
N = len(rs)
cls = {r[1]: ct.cl(r) for r in rs}
order = ['Problem.cls', 'Problem.clsR', 'Problem.clsRP', 'Problem.clsRG', 'Problem.clsD', 'Problem0.cls',
         'Problem0.clsK', 'ProblemX.cls', 'ProblemW.cls', 'unknown']
c = collections.Counter(cls.values())
print(f"vectors: {N} lines, {len(cls)} distinct formulas; the first table and the totals count distinct "
      f"formulas, the tables by kind and by route count lines\n")
print("| theorem (first that applies) | sub-class | vectors |\n|---|---|---|")
tot = collections.Counter()
for th in order:
    for k, v in sorted(c.items(), key=lambda t: -t[1]):
        if k and k[0] == th:
            print(f"| `{th}` | {k[1]} | {v} |"); tot[th] += v
print(f"| — | outside every class | {c[None]} |")
print()
old = sum(tot[t] for t in order[:7]); new = tot['ProblemX.cls']; neww = tot['ProblemW.cls']
print(f"in a class of faf1f18: {old}; added by ProblemX.cls: {new}; in ProblemX.cls: {old + new}; "
      f"added by ProblemW.cls (a235): {neww}; in ProblemW.cls: {old + new + neww}; "
      f"unknown: {tot['unknown']}; outside: {c[None]}\n")
# kinds
kinds = collections.Counter((r[2].get('kind') or 'unknown', 'in' if cls[r[1]] and cls[r[1]][0] != 'unknown' else 'out') for r in rs)
print("| input kind | vectors | in `ProblemW.cls` | outside |\n|---|---|---|---|")
for k in ['uni', 'trig', 'where', 'unknown']:
    print(f"| {k} | {kinds[(k,'in')] + kinds[(k,'out')]} | {kinds[(k,'in')]} | {kinds[(k,'out')]} |")
print()
def table(routes, title, tag, top=40):
    per = collections.defaultdict(lambda: [0, 0, 0, 0, ''])
    for r in rs:
        b = routes.get(r[1]); k = cls[r[1]]
        rt = ct.rt(b) if b else '(not in the dump)'
        if b and not b[4]: rt = '(no certificate tag: no answer, or an answer without tag)'
        p = per[rt]; p[0] += 1
        if k is None or k[0] == 'unknown': p[3] += 1; p[4] = p[4] or r[1]
        elif k[0] in ('ProblemX.cls', 'ProblemW.cls'): p[2] += 1
        else: p[1] += 1
    full = sum(1 for p in per.values() if p[3] == 0); none = sum(1 for p in per.values() if p[1] + p[2] == 0)
    with open(f'census-by-route-{tag}.tsv', 'w') as f:
        f.write('route\tvectors\tin a class of faf1f18\tadded by ProblemX.cls or ProblemW.cls\toutside\texample outside\n')
        for k, p in sorted(per.items(), key=lambda t: -t[1][0]):
            f.write(f'{k}\t{p[0]}\t{p[1]}\t{p[2]}\t{p[3]}\t{p[4]}\n')
    print(f"**{title}** ({len(per)} routes: {full} with every vector in the class, {none} with none; "
          f"the {top} with most vectors outside; all in `census-by-route-{tag}.tsv`)\n")
    print("| route (first certificate tag) | vectors | in a class of faf1f18 | added by `ProblemX.cls` or `ProblemW.cls` | outside | example outside |\n|---|---|---|---|---|---|")
    for k, p in sorted(per.items(), key=lambda t: -t[1][3])[:top]:
        kk = k.replace('|', '\\|')[:60]
        print(f"| `{kk}` | {p[0]} | {p[1]} | {p[2]} | {p[3]} | `{p[4][:70]}` |")
    print()
    return per
table(rb, "By route of the default mode (a221's dump of faf1f18)", 'default')
table(rn, "By route of `--nocert` (a227's dump of faf1f18)", 'nocert')
# answers of the outside vectors
ans = collections.Counter()
for r in rs:
    if cls[r[1]] is None:
        b = rb.get(r[1]); ans[b[2] if b else '?'] += 1
print("outside, by kind of default answer:", dict(ans), "\n")
if rc:
    ok = bad = none = to = n = 0; badl = []; tl = []; ts = []
    for r in rs:
        q = rc.get(r[1])
        if not q or q[2].get('cls') != '1': continue
        n += 1
        if q[4] or 'run' not in q[2]: to += 1; tl.append(r[1]); continue
        ts.append(q[3])
        if q[2]['run'] == r[0]: ok += 1
        elif q[2]['run'] == 'none': none += 1; badl.append(('none', r[1]))
        else: bad += 1; badl.append((q[2]['run'], r[0], r[1]))
    print(f"total decision run on the class: {n} vectors; expected answer {ok}; other answer {bad}; none {none}; over the limit {to}")
    if ts: print(f"times of the answers: total {sum(ts):.0f} s, max {max(ts):.1f} s, over 5 s: {sum(1 for t in ts if t > 5)}")
    for b in badl[:20]: print("  ", b)
    print("over the limit:", tl[:40])
