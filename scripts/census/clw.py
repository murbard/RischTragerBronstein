"""The class of a census row (the function cl of census_tab.py, as a module)."""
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
