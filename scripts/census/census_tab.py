#!/usr/bin/env python3
"""usage: census_tab.py census.jsonl routes-base.jsonl [slow.jsonl]
The census table: vectors per sub-class of the total decision, and the vectors outside every
class by the route that answers them in the default mode (the first certificate tag)."""
import json, collections, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from routekey import route
rs = [json.loads(l) for l in open(sys.argv[1])]
if len(sys.argv) > 3:
    sl = {json.loads(l)[1]: json.loads(l) for l in open(sys.argv[3])}
    rs = [sl.get(r[1], r) if r[4] else r for r in rs]
rb = {}
for l in open(sys.argv[2]):
    r = json.loads(l); rb[r[1]] = r
U = ['uClass', 'clsE0', 'clsL0', 'clsA0', 'clsL', 'clsInv', 'clsR2']
def cl(r):
    """The first class that contains the vector: (theorem, sub-class). The theorems of faf1f18
    first (Problem.cls, clsR, clsRP, clsRG, clsD, Problem0.cls, clsK), then the new sub-classes of
    ProblemX.cls (a227), then those of ProblemW.cls (a235)."""
    d = r[2]
    f = lambda k: d.get(k) == '1'
    if d.get('kind') == 'uni':
        for k in U:
            if f(k): return ('Problem.cls', k)
        if f('clsRT'): return ('Problem.clsR', 'clsRT')
        if f('clsRTP'): return ('Problem.clsRP', 'clsRTP')
        if f('clsRTG'): return ('Problem.clsRG', 'clsRTG')
        if f('clsDep'): return ('Problem.clsD', 'normDep')
        if f('uClass0'): return ('Problem0.cls', 'uClass0')
        if f('klClass'): return ('Problem0.clsK', 'klClass')
        if f('kkClass'): return ('Problem0.clsK', 'kkClass')
        if f('clsXP'): return ('ProblemX.cls', 'clsXP')
        if f('rd_twr'): return ('ProblemX.cls', 'twrRead, then clsU0')
        if f('rd_da'): return ('ProblemX.cls', 'daPost, then clsU0')
        if f('rd_mrg'): return ('ProblemX.cls', 'mrgRun, then clsU0')
        if f('rd_as'): return ('ProblemX.cls', 'asRead, then clsU0')
        if f('rd2'): return ('ProblemX.cls', 'two readings, then clsU0')
        if f('depU2'): return ('ProblemX.cls', 'normDep, then clsU2')
        if f('W_pf'): return ('ProblemW.cls', 'pfRd (two square roots as one), then clsU2')
        if f('W_sq'): return ('ProblemW.cls', 'clsSQC: a square root of a quadratic in one exponential, no pole')
        if f('W_sqr'): return ('ProblemW.cls', 'clsSQR: a square root over one exponential, a pole with a non-constant squared residue')
        if f('W_sq3'): return ('ProblemW.cls', 'clsSQ3: a square root of a cubic in one exponential, with poles (a248)')
    if d.get('kind') == 'trig':
        for k in ['clsHalf', 'clsTan']:
            if f(k): return ('Problem.cls', k)
        if f('tClass0'): return ('Problem0.cls', 'tClass0')
        if f('tClassKL'): return ('Problem0.clsK', 'tClassKL')
        if f('tClassKK'): return ('Problem0.clsK', 'tClassKK')
        if f('X_trigB'): return ('ProblemX.cls', 'trigB over clsU2')
        if f('X_trigN'): return ('ProblemX.cls', 'trigN over clsU2')
        if f('X_half'): return ('ProblemX.cls', 'tan(x/2) over clsU2')
        if f('X_tan'): return ('ProblemX.cls', 'tan x over clsU2')
    if d.get('kind') == 'where':
        if f('clsCurve'): return ('Problem.cls', 'clsCurve')
        if f('W_log'): return ('ProblemW.cls', 'clsLog: a curve log x = Q(y) read in y')
        if f('W_exp'): return ('ProblemW.cls', 'clsExp: a curve N(y) = exp(x) M(y) read in y')
    if r[4] or 'done' not in d: return ('unknown', 'class check over the time limit')
    return None
def rt(b):
    if b is None: return '(not in the dump)'
    if b[2] == 'other' and b[0] == 'N' and not any('certif' in t for t in b[4]): pass
    return route(b[4]).replace(' on', '')
if __name__ == '__main__':
    rn = {}
    if os.environ.get('NOCERT'):
        for l in open(os.environ['NOCERT']):
            r = json.loads(l); rn[r[1]] = r
    c = collections.Counter(); out = collections.Counter(); ex = {}; kinds = collections.Counter()
    outn = collections.Counter(); exn = {}
    ans = collections.Counter()
    rows = []
    for r in rs:
        k = cl(r); c[k] += 1
        b = rb.get(r[1])
        bn = rn.get(r[1])
        rows.append((r[0], r[1], '/'.join(k) if k else '-', rt(b), b[2] if b else '?',
                     rt(bn) if bn else '', bn[2] if bn else ''))
        if k is None:
            out[rt(b)] += 1; ex.setdefault(rt(b), r[1]); kinds[r[2].get('kind')] += 1
            ans[b[2] if b else '?'] += 1
            if bn: outn[rt(bn)] += 1; exn.setdefault(rt(bn), r[1])
    print('vectors', len(rs))
    tot = collections.Counter()
    for k, v in c.items():
        if k: tot[k[0]] += v
    print('per theorem:', dict(tot))
    for k, v in sorted(c.items(), key=lambda t: -t[1]): print(v, k)
    print('outside by kind', dict(kinds), 'by answer kind', dict(ans))
    print('routes outside:', len(out))
    for k, v in out.most_common(int(os.environ.get('TOP', '50'))): print(v, '\t', k, '\t', ex[k])
    # per route: all / in a class of faf1f18 / added by ProblemX / outside
    for name, col in (('default', 3), ('nocert', 5)):
        per = collections.defaultdict(lambda: [0, 0, 0, 0, ''])
        for row in rows:
            if not row[col]: continue
            p = per[row[col]]; p[0] += 1
            if row[2] == '-' or row[2].startswith('unknown'): p[3] += 1; p[4] = p[4] or row[1]
            elif row[2].startswith('ProblemX') or row[2].startswith('ProblemW'): p[2] += 1
            else: p[1] += 1
        with open(f'census-by-route-{name}.tsv', 'w') as f:
            f.write('route\tvectors\tin a class of faf1f18\tadded by ProblemX.cls or ProblemW.cls\toutside\texample outside\n')
            for k, p in sorted(per.items(), key=lambda t: -t[1][0]):
                f.write(f'{k}\t{p[0]}\t{p[1]}\t{p[2]}\t{p[3]}\t{p[4]}\n')
    if rn:
        print('routes outside (--nocert):', len(outn))
        for k, v in outn.most_common(int(os.environ.get('TOP', '50'))): print(v, '\t', k, '\t', exn[k])
    with open('census-rows.tsv', 'w') as f:
        f.write('expected\tformula\tclass\troute (default mode, a221 dump of faf1f18)\tanswer kind\troute (--nocert, a227 dump)\tanswer kind\n')
        for row in rows: f.write('\t'.join(row) + '\n')
