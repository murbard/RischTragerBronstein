# Survey a174 (seventh survey): what `rtb` decides on the merged main after a170–a173 (2026-12-19)

Continues `notes/survey161.md`. Binary: the main copy `~/src/rtb/.lake/build/bin/rtb` on the Mac mini,
rebuilt with a170–a173 merged (6402 lines in `tests/integrals.txt`), unchanged by a174 (no Lean change, no
clone). Generators, inputs, raw runs and scripts: `/media/bigdisk/rtb-scratch/agents/a174/` (`gen/`,
`survey174_in.txt`, `survey174_reasons.tsv`, `raw/`, `scripts/`, `chk/`, `newvectors.txt`,
`newvectors-checks.tsv`). 25 s limit per run, nice 15. The rerun of the 305 inputs and three quarters of the
new sample ran one `rtb` at a time beside the four-mode benchmark of the main copy and the Lean builds of
a175–a177; the rest two at a time after the benchmark ended. Load averages on the Mac during the runs:
6–12 during the rerun, 15–23 at the start of the new sample, 8–10 afterwards: **all times are inflated**
(upper bounds), and a few 16 s / 25 s non-answers of the default mode would be answers on an idle machine.

## Method

* **Rerun (305).** survey161's inputs (`survey161_in.txt`) × 4 modes with a161's runner
  (`scripts/run174_v1.py` = `run161.py`), compared with the previous rerun
  (`a166/work/survey_merged.jsonl`) by `scripts/cmp.py`.
* **New sample (455 inputs, 1820 runs).** No input occurs, after removing whitespace and writing `**` as
  `^`, in `tests/integrals.txt`, `tests/proposal-only.txt`, the inputs of surveys a120–a161, a153's Rubi
  runs or any `*_in.txt`/`newvectors*.txt` of the agents' scratch directories (`gen/excl.py`: 25412
  expressions; 34 candidates of the new families were dropped as already used).
  * 81 from a130's 27-class generator at seed 174 (`gen.py 174`, stratified, ids `g…`), 27 from
    `gen2.py 1742` (clusters 2–10, `c…`), 56 from a152's `gen4.py 1744` (`f…`).
  * **291 from families that no earlier survey sampled** (`gen/gen7.py 1747`, ids `n…`; Rubi `r…`):
    * (a) 43: algebraic functions over transcendental levels that are not a radical of one monomial —
      derivatives of `√(x + √(eˣ+1))`, `√(log x + eˣ)`, `x ∛(log x + eˣ)`, `log(log x − √x)`,
      `√(eˣ+1) √(log x+1)`, …; the same shapes undifferentiated; pole factors `log² x − x`,
      `e^{2x} − x` whose roots are algebraic over the base; `where` curves with `log x`/`eˣ` in the
      equation or in the integrand.
    * (b) 69: height-3 and height-4 exp/log towers with poles (derivatives of `1/(log log x + x)`,
      `exp(1/log log x)`, `log(e^{eˣ} + log x)`, `exp(exp(exp(exp x)))`, …), classical N towers, and
      dependent data: `exp(x/2)`, `exp(x/3)` beside `exp x`, `log(x²)`, `log(x³)`, `log(2x)` beside
      `log x`, `x^{1/3} log x`, `x^x`, `x^{√2}`.
    * (c) 44 Rubi integrands from sections not drawn before: 1.2.2–1.2.4 (quartic and general
      trinomials), 1.3 (miscellaneous algebraic), 2 (exponentials), 3 (logarithms), 4 (trig), 6
      (hyperbolic), `scripts/rubi/rubi_extract.py --sample 400 --seed 174`, half by a shape score
      (radicals beside trig/exp), half at random (`gen/rbx174.py`, `gen/pick174.py`). Sections
      5.4–5.6 and 7.4–7.6 gave nothing (`acot`, `asec`, … are filtered by the extractor).
    * (d) 90 classical table integrals: 16 Chebyshev binomials `x^m (a + b x^n)^p` with fractional
      `m, n` (label by Chebyshev's criterion); 12 **pseudo-elliptic** integrals from polynomial Pell
      units (`gen/pell.py`: continued fraction of `√D` over `ℚ(x)` for the 33 000 quartics
      `x⁴ + a x² + b x + c`, `|a| ≤ 10`, `|b| ≤ 16`, `|c| ≤ 24`; 154 units of degrees 3 (136), 4 (10),
      5 (6), 6 (2); `∫ (p′/q)/√D = log(p + q√D)`, the class `(∞₊) − (∞₋)` of order `deg p`), with the N
      twin obtained by adding a multiple of `dx/√D`; 22 **third-kind integrals at torsion points**
      `∫ (αx+β) dx/((x − a)√f)`, `f` cubic, of orders 3, 4, 5, 6 (`A² − B² f = (x − a)^N`) with the N
      twin `1/((x − a)√f)`; 5 Goursat-type integrals (`u = x ± 1/x`, `x² + 1/x²`); 35 table entries
      with their textbook answers (Ei, Si, dilogarithm, elliptic, …).
    * (e) 45: 30 derivatives of random expressions of depth 4–5 with three kinds of nodes (exp/log,
      radicals, trig/inverse) and 15 of them plus one classical non-elementary term (`F′ + g` is
      elementary iff `g` is: Ei, li, Si, erf, elliptic, …; reason per input in
      `survey174_reasons.tsv`).
* **Checks.** (1) Known label by construction or from the literature: 364 of 455 inputs. Every E
  rewritten by hand (Pell, third kind, Goursat) is checked in the generator: `d/dx F = integrand`
  numerically at ≥ 4 real points, 40 digits (`gen/g7_F.tsv` keeps `F`). (2) sympy
  `risch_integrate`/`integrate` on all 455 (`chk/hints.py`, one process, 20 s each): 221 decisive.
  (3) Across the four modes. (4) Every antiderivative printed by the default mode on an E answer
  differentiated numerically at complex and real points (`chk/adcheck2.py`).
* **A generator bug, not a tool error.** The first Chebyshev labels were computed with
  `sp.Integer(m + 1)`, which truncates a fractional `m`; five labels were wrong (n113, n114, n120,
  n121, n122). The tool's four answers contradicted them and were right; the labels in
  `survey174_in.txt` are Chebyshev's criterion proper (`gen7.py` keeps the old value only to draw
  the same inputs).

## Results

**No wrong answer.** No answer of any mode contradicts a known label (364 inputs) or another mode;
all 163 parsed antiderivatives differentiate back (235 E answers in default mode: 163 checked at
complex points, 156 also on the real line, 70 printed after a substitution or as a certificate and not
parsed by the checker, 1 not evaluable, 1 skipped for overflow). The rerun's 170 E answers: 113 checked,
109 on the real line, 57 unparsed, no mismatch. sympy differs on 9 inputs, all with a known E label and
all E for `rtb`: `exp(eˣ + 2x)` and `exp(e^{eˣ} + eˣ + x)` (sympy's `risch_integrate` says
non-elementary: a sympy bug, the antiderivatives are `(eˣ − 1) e^{eˣ}` and `e^{e^{eˣ}}`), and seven where
`integrate` returns a hypergeometric or Γ form of an elementary function (f011, f030, f049 Euler
radicals, `x^{1/3} log x`, `log² x/x^{2/3}`, `1/((x−1)^{2/3}(x+1)^{4/3})`, `√(1+√(1+√x))`). Of the 91
inputs without a known label, 68 are decided; 26 of those agree with a sympy hint and none disagrees.

### Rerun of survey161's 305 inputs

| mode | E | N | decided / 305 | previous rerun | a161 | outside (`O`) | no answer (`U`) | timeout 25 s (`T`) | median | 90th pct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| default | 170 | 125 | **295** | 286 | 261 | — | 9 | 1 | 0.13 s | 1.31 s |
| `--ref` | 169 | 125 | **294** | 284 | 261 | 5 | 4 | 2 | 0.07 s | 0.55 s |
| `--total` | 169 | 125 | **294** | 285 | 260 | 5 | 5 | 1 | 0.13 s | 1.53 s |
| `--nocert` | 167 | 125 | **292** | 283 | 261 | 6 | 2 | 5 | 0.07 s | 0.52 s |

Ten inputs changed, all from a non-answer to an answer, none from an answer to a non-answer, no answer
changed between E and N:

| id | input | before (d/r/t/n) | now | note |
|---|---|---|---|---|
| c005 | `sin(exp(exp(x)))*cos(x)` | UOOO | NNNN | a173 `TrigExp2Sum` |
| f036 | `log(x)*tanh(sin(x))` | UOOO | NNNN | a173 `LaurentLogDecide` |
| g015 | `sqrt(-3x²+3x+1)(3x³−3x²+x+3)/(x−2)^(1/4)` | NUNN (10 s) | NNNN (0.1 s) | `--ref` now answers; 100× faster |
| g025 | derivative, `exp` over two logarithms | UTUT | EEEE (0.2 s) | was 16 s / 25 s |
| r106 | `(3x+2)^(3/2)/(7x+5)^(7/6)` | UTOT | NNNN (0.1 s) | Möbius reading |
| r111 | `1/(sqrt(2−2x²)·sqrt(x²−1))` | UOOO | EEEE | |
| r504 | `sqrt(7)·sqrt(x)/(3 acos(5x)+2)` | UOOO | NNNN | |
| r507 | `(3x+2)² atan(3x+2)/(9x²+12x+5)^(1/3)` | UOOO | NNNN | |
| r700 | `sqrt(3−12x²)/acosh(2x)^(3/2)` | UOOO | NNNN | |
| r706 | `1/((3−12x²)^(5/2) acosh(2x)^(3/2))` | UOOO | NNNN | |

The ten remaining default-mode non-answers: c002, g018, g040 (one radical on a curve of genus ≥ 2:
16 s limit; `--ref` "search budget exhausted at step 60 … supPts/supMob over a number field of degree
6/4" in 0.8–2 s, 25 s timeout for g040), f002 (`where y² = 3x⁴+…`, 25 s in all modes), g003, g017
(cube root over a height-2 mixed tower), g082 (`√(2x+4) e^{√x} e^{√(2x+3)}`), g080 (`⁵√ · ⁴√` of
different radicands), and the two generator artefacts f040, f059. `r107` `(3x^{2/3}+2x)^{−3/2}` is still
answered (E) by the default mode only.

### New sample (455 inputs)

| inputs | n | default | --ref | --total | --nocert |
|---|---:|---:|---:|---:|---:|
| gen.py 174 (a130 classes) | 81 | 73 | 72 | 73 | 72 |
| gen2.py 1742 (clusters 2–10) | 27 | 24 | 24 | 24 | 24 |
| gen4.py 1744 (a152 families) | 56 | 52 | 52 | 52 | 52 |
| (a) algebraic over transcendental levels | 43 | 30 | 28 | 29 | 28 |
| (b) height-3/4 towers, dependent data, `x^a` | 69 | 68 | 67 | 67 | 67 |
| (c) Rubi 1.2.2–1.2.4, 1.3, 2, 3, 4, 6 | 44 | 35 | 33 | 35 | 33 |
| (d) classical tables, pseudo-elliptic, torsion | 90 | 89 | 87 | 88 | 87 |
| (e) depth 4–5 derivatives and perturbations | 45 | 20 | 19 | 20 | 19 |
| **all** | 455 | **391** (86 %) | **382** | **388** | **382** |
| earlier generators only | 164 | 149 (91 %) | 148 | 149 | 148 |
| new families only | 291 | 242 (83 %) | 234 | 239 | 234 |

| mode | E | N | decided | outside (`O`) | no answer (`U`) | timeout 25 s (`T`) | median | 90th pct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| default | 235 | 156 | 391 | — | 63 | 1 | 0.24 s | 4.05 s |
| `--ref` | 227 | 155 | 382 | 51 | 10 | 12 | 0.13 s | 1.45 s |
| `--total` | 232 | 156 | 388 | 48 | 18 | 1 | 0.17 s | 4.05 s |
| `--nocert` | 227 | 155 | 382 | 51 | 8 | 14 | 0.07 s | 1.21 s |

Two thirds of the run time is spent on non-answers (default: 442 s of 656 s; `--ref` 458 of 570 s).
Slowest answers of the default mode: f043 15.2 s, n212 12.1 s, r3004 5.4 s; a group of answers at
4.04–4.09 s (n001, n014, n030, n039, n046, n058, n062, n065, n105, n130, n197, r1200, r1201, …) is the
default mode waiting for its 4 s stage, not computation (`--ref` answers the same inputs in 0.05–0.5 s).

What is decided completely: all 12 Pell pseudo-elliptic integrals and their N twins (orders 3–6,
0.2–1.1 s; order 4 `n130` 4.1 s in default), all 22 third-kind torsion integrals and N twins (orders 3–6,
≤ 0.2 s), all Goursat and table entries, 15 of 16 Chebyshev binomials with fractional exponents, 68 of 69
towers (heights 3 and 4, `exp(x/2)` and `exp(x/3)` beside `exp x`, `log(x²)`, `log(2x)`, `x^x`,
`x^{√2}`, `x^{1/3}` beside `log x`).

Nine inputs are answered by the default mode and not by `--ref` (the modes never disagree between E and
N): g025 (E; E also `--total`), n007 (E; 25 s timeout in `--ref`), n024 `x ∛(log x + eˣ)` (N; also
`--total`), n096 `log(x³)/(x(log(x²)+1))` (E, default only), n116 `x⁵√(2 − 1/√x)` (E, default only),
n191 `√tanh x`, r6001 `cosh^{4/3}/sinh^{4/3}`, r6002 (E; also `--total`), n210 (E; also `--total`).

## The 64 default-mode non-answers of the new sample, by cause, ranked

1. **Nested radicals and several different radicals over a mixed tower (17).**
   *Inputs:* n021 `√(x + √(eˣ+1))`, n031 `√(x + √(log x+1))`, n025 `√(eˣ+1)·√(log x+1)`
   (undifferentiated; their derivatives n000, n006, n012 are decided E); n033
   `log x/(x √(log x + √(log²x+1)))` (E: Euler substitution in `u = log x`); from family (e) n203, n204,
   n205, n207, n220, n221, n228 (E by construction) and their perturbations n232, n233, n238, n239 (N),
   n234 (`√(exp(atan(log(x²+1))))`), and g061 `√(√(4−3x)+2)·(e^{2−2x} + log(√x+3) + log(√(2x+1)+3))`.
   *Messages:* `unsupported: several different radicals` (`integratePE`, `CLI/Parse.lean` l. 6842, 8
   inputs), `unsupported: a radical inside exp, log or another radical` (l. 6830, n234), or the same
   followed by `(the search for a certified antiderivative was abandoned after 8 s)` (7 inputs: the
   proposal search `withThree` of `Main.lean`); `--ref`: `outside the class of uDecide` in 0.2–1.5 s, 25 s
   timeout for n204, n239.
   *What it needs:* (i) for n033: the Euler reading `eulerG` (a167) accepts `√(x² + c)` in `x` only; the
   same reading with `u = log x` (or `eˣ`) as the variable, i.e. `twrRead`-then-`eulerG`, decides it. (ii)
   for n021, n031, n025: an algebraic extension of degree 4 of `ℚ(x, eˣ)` or `ℚ(x, log x, eˣ)` — the
   algebraic case over a transcendental tower (below). (iii) n232 = n225 + `sin x/x`: n225 alone is
   decided E in 4 s, the sum is not: the term-wise route (`StepExt`) does not split a sum whose terms
   live in different readings; splitting off the summands that share no node with the rest would decide
   n232, n238 and n234 (their non-elementary summands `sin x/x`, `eˣ/x`, `log log x` are decided N alone).
2. **Trigonometric functions of an argument that is not a polynomial in `x`, beside other nodes (16).**
   *Inputs:* c014 `√x sin(x/(x+1))`, f036 `cos x · tan(e^{eˣ})` (a173 decides the `sin`/`cos` form
   `sin(e^{eˣ}) cos x`, not `tan`), g048 (derivative of `sin(log x)·atan(eˣ)`), n211 (argument
   `(x/3+1)/√(1−(x/3+1)²)`), n213 (`∛(x e^{x+3} sin x · asin(tan(x)/3))`), n214, n237 (`sin(x/(x+3))`
   under a square root), n215, n235 (`cos(log log(log²x+1))`), n223, n244 (`tan x` beside
   `√(log(x+1))`), n224 (`tanh(∛log(cos²(∛(2x+2))+1))`), n227 (`sin √(x+2)` beside `∛(e^{x−2})`),
   n240, n241 (`tan(log ∛(x(x²+1)))`), n243.
   *Messages:* `unsupported: trigonometric functions of these arguments: …` (l. 6211, 11 inputs),
   `… with these logarithms` (l. 6171, n223, n244), `… inside exp, log or radicals, or with logarithms and
   exponentials together …` (l. 6198, n213); `--ref`: `outside the class of uDecide (uClass is false);
   trigonometric functions of the arguments …` in 0.1–0.5 s (25 s timeout for n224, n244).
   *What it needs:* `tan(u) = −i(E²−1)/(E²+1)` with `E = e^{iu}` over a tower containing `u` — the
   transcendental exponential case over `ℚ(i)(x, θ₁, …)` with `θ` a logarithm (g048, n215, n235, n241:
   `u = log …`), a rational function (c014, n214, n237, n240: `u = x/(x+3)`; `runTrigG` takes polynomial
   arguments only) or a height-2 exponential (f036: a173's `xe2Decide` extended from Laurent polynomials
   in `e^{iu}` to rational functions of it). n211, n224, n227 have the exponential over an algebraic
   extension.
3. **One radical on a curve of genus ≥ 1 whose torsion search does not end (7).**
   *Inputs:* c020 (cube root of a sextic), g040 (cube root of a cubic, quadratic pole), g062 (cube root
   of a quintic), f021 `1/(y+1) where y³ = 3x³+x²−x−3`, c016 `1/(√3 √(−x) + √(−x²+3x−1))`, r1301
   `(7x+5)/(√(3x³−2)(−3^{1/3}x + 2^{1/3}(1−√3)))`, r1302 `(3x+2)/((x+2^{2/3})√(−x³−1))` (Rubi 1.3: an
   elliptic curve with a pole at a point defined over `ℚ(2^{1/3})`).
   *Messages:* `no answer within the time limit (16 s; --no-limit removes it)`; `--ref`: `no answer:
   search budget exhausted at step 60 (rtb --ref): the front end supMob/supPts over a number field of
   degree 3/6, with an order search of bound 80` (a161's budget, `a161Msg`) for g040, g062, 25 s timeouts
   for the others; r1301, r1302, c016 say `unsupported: several different radicals` in default mode
   (the constant roots `2^{1/3}`, `√3` count as radicals). `--no-limit` (150 s cap, load 9–15): none of f021, g040, g062, c020, c016, r1302 ends in 150 s.
   *What it needs:* speed of `Sup.torsSearch`/`supPrincipalC` over number fields (a166's multimodular
   proposals cover the square-root case; the cube-root front ends `supPts`/`supMob` do not use them), a
   bound on the torsion order from two good reductions in place of the search to 80 — the same item as
   survey161's cluster 1.
4. **Radicals over two transcendentals refused by a gate; curves with transcendental data (9).**
   *Inputs:* n002, n004, n013 — derivatives of `x ∛(log x + eˣ)`, `x √(log²x + eˣ)`,
   `(eˣ + log x)^{2/3}` (E by construction): `no answer: a root over x, log(x) and exp(k*x) in a
   denominator, outside the light class (…), where the Risch equation over the two transcendentals does
   not end in a reasonable time; refused at once (Uni.xlRefuse)` in 2–40 ms, all four modes
   (`Mixed/UnifiedSwapXL.lean`, `xlRefuseText`). n020 (derivative of `(x + √(log x + x))/(eˣ+1)`):
   16 s / 25 s. n035, n036, n037 `… where y³ − 3y = log x`, `y² + y = eˣ`: `unsupported: the equation
   must be a polynomial in x and y, monic in y up to a constant` (`algText`, l. 8867); n041, n042
   `y log x where y² = x³+1`: `unsupported: the integrand must be a rational function of x and y`
   (l. 8869). The explicit forms are decided: `(√(1+4eˣ) − 1)/2` (n038, E), `3x² log x/(2√(x³+1)) +
   √(x³+1)/x` (n039, E).
   *What it needs:* the gate `xlRefuse` admits only square roots of the light shape; a cube root or a
   squared logarithm under the root is refused at once. All three are exact derivatives `(R·y)′` of a monomial in the root: an
   exact-derivative proposal (as `apRun` stage 1 does for radicals over `ℚ(x)`) run before the gate would
   answer them; it was not tried here. For the curves: the language of `where` (a parser and `algText` item), then the algebraic case
   over a transcendental base.
5. **Fractional powers of trigonometric and hyperbolic functions (5, Rubi 4 and 6).**
   *Inputs:* r4000 `cos(17x+13)^{53/3}(5cos²+3cos+2)`, r4002 `cos(5x+3)^{7/3}/√(2 sin(5x+3)+2)`, r4003
   `(3cos(11x+7)+2) cos(11x+7)^{2/3}`, r6000 `1/sinh(5x+3)^{2/3}`, r6003 `sinh^{2/3}x/cosh^{8/3}x` (E:
   `tanh^{2/3}x/cosh²x`, which is decided E in 0.3 s when typed that way; `cosh^{4/3}/sinh^{4/3}`, r6001,
   is decided by the default mode).
   *Messages:* `unsupported: trigonometric functions of these arguments: (17*x + 13)` (the radical of a
   cosine is not read), `unsupported: several different radicals` for the hyperbolic ones. Probe:
   `cos(x)^(2/3)` alone: 16 s limit; `sin(x) cos(x)^(2/3)`: E in 0.04 s.
   *What it needs:* the reading `u = cos x` (or `tan`, `tanh`) for an integrand `R(cos x, sin² x)·cos^{p/q}`
   with an odd power of the other function absent — the algebraic integrand `u^{p/q} R/√(1−u²)` (two
   radicals, `MonoFresh`) — and for r6003 the merge `sinh^a cosh^b = tanh^a cosh^{a+b}` when `a + b` is an
   integer. Rubi's answers for r4000, r4002, r4003, r6000 are hypergeometric; these are Chebyshev-type
   and most likely N.
6. **Inverse trigonometric/hyperbolic functions beside radicals of another conic, or beside two other
   transcendentals (5).** g021 `√(1−x²) acos(x/2)/(x²+1)` (`unsupported: sines, cosines or arctangents
   together with the radical y² = 12 + 40u² + 12u⁴ (a curve that is not a conic)`, l. 6370: a primitive
   over a genus-1 curve), g026 (derivative of `(asinh √x + atan(x−3))/(eˣ+2)`), g064
   `asin(x/2)/(atan(log x)+3)` (`unsupported: arctangents together with more than one other
   transcendental`, l. 6276), f006 (derivative of `acosh(x²+2)/x`: `unsupported: the reading of the
   radicals (simpRad) does not have the values of the input` — `√(x²+1)√(x²+3)` against
   `√((x²+2)²−1)`), f027 (`acosh(x+2)/(2√(x²/4+1)) + asinh(x/2)/(√(x+1)√(x+3))`, 16 s; typed with
   `√(x²+4)` and `√(x²+4x+3)` it is decided E in 4 s).
   *What it needs:* for f027 and f006 the normalization of radicands (content `1/4` taken out,
   `√(x+1)√(x+3)` merged into the radical under the `acosh`) before the readings; for g026, g064 the
   arctangent as a logarithm over `ℚ(i)` in a tower of height 3; g021 is a logarithm over an elliptic
   curve (mixed case).
7. **Missing cheap readings (5).** Each is decided at once when typed in the normalized form:
   * g063 `√x · log(√(−3x−2))`: 16 s limit, 25 s timeout in `--ref`; `√x · log(−3x−2)` is E in 0.04 s.
     The logarithm of a root is not read as `(1/2) log`; the root inside the logarithm becomes a second
     radical. (`√x log √(3x+2)` behaves the same.)
   * n121 `x^{7/3}/(1+3/x)^{1/6}` (N by Chebyshev): 16 s limit, `--ref` outside; typed
     `x^{7/3} x^{1/6}/(x+3)^{1/6}` it is N in 0.05 s (default), 1.1 s (`--ref`). The radical of a rational
     function with a pole at 0 is not split into radicals of polynomials.
   * r1208 `(−√(x²−1) + √(x²+1))/√(x⁴−1)` (Rubi: E): `several different radicals`; typed
     `1/√(x²−1) − 1/√(x²+1)` it is E in 0.4–0.9 s. Needs `√(x⁴−1) = √(x²−1)√(x²+1)` when both factors
     are radicands of the input (a167's `MonoFresh` in the other direction).
   * n097 `log(x²+x)/(log x + log(x+1))²`: `no answer at this bound` (`curveShow`/`withBounds`), `--ref`
     outside; `1/(log x + log(x+1))` is N in 0.08 s. Needs `log(ab) = log a + log b + c` for a logarithm
     whose argument is a product of arguments of other logarithms of the input (the dependent-logarithm
     reading exists for `log(x²)`, `log(2x)`: n090–n096 are decided).
   * r2002 `(5·2^{7√(13x+11)/√(187−221x)} + 3)²/(121−169x²)`: `no answer at this bound`; a constant base
     to the power of a quotient of two square roots (`√((13x+11)/(187−221x))` is one radical).

### `--no-limit` on the time-outs (150 s cap, two at a time, load 9–15)

None of the ten ends within 150 s with `--no-limit` (`raw/probes2.jsonl`): f021 `1/(y+1) where y³ = …`,
g040, g062, c020 (cube roots, genus ≥ 2), c016, r1302, n020, g063 `√x log √(−3x−2)`, n121
`x^{7/3}/(1+3/x)^{1/6}`, f027. So the 16 s limit is not what stops them; for g063, n121, f027 the
normalized input is decided in 0.04–4 s (`raw/probes.jsonl`):

| typed | default | normalized | default |
|---|---|---|---|
| `sqrt(x)*log(sqrt(-3*x - 2))` | 16 s limit | `sqrt(x)*log(-3*x - 2)` | E 0.04 s |
| `x**(7/3)/(1 + 3/x)**(1/6)` | 16 s limit | `x**(7/3)*x**(1/6)/(x + 3)**(1/6)` | N 0.05 s |
| `(-sqrt(x^2-1) + sqrt(x^2+1))/sqrt(x^4-1)` | several radicals | `1/sqrt(x^2-1) - 1/sqrt(x^2+1)` | E 0.9 s |
| `log(x**2 + x)/(log(x) + log(x + 1))**2` | no answer at this bound | `1/(log(x) + log(x + 1))` | N 0.08 s |
| `sinh(x)^(2/3)/cosh(x)^(8/3)` | several radicals | `tanh(x)^(2/3)/cosh(x)^2` | E 0.3 s |
| `acosh(x+2)/(2*sqrt(x**2/4+1)) + asinh(x/2)/(sqrt(x+1)*sqrt(x+3))` | 16 s limit | `acosh(x+2)/sqrt(x**2+4) + asinh(x/2)/sqrt(x**2+4*x+3)` | E 4.0 s |
| `cos(x)^(2/3)` | 16 s limit | `sin(x)*cos(x)^(2/3)` (another input) | E 0.04 s |

## What the full Risch–Trager–Bronstein algorithm would decide here that `rtb` does not

(Over the 64 default non-answers of the new sample and the 10 of the rerun.)

**(i) Inside the classes of the proved deciders; only time, a budget, a gate or a missing normalization stops them (20 + 4 of the rerun).**
* One radical over `ℚ(x)`, genus ≥ 1 (`uDecideS`, `radDecideD_spec`): c020, g040, g062, f021, c016
  (after `w = √(−x)`: `√(−w⁴−3w²−1)`), r1301, r1302 (constants in `ℚ(2^{1/3}, 3^{1/3}, √3)`); rerun:
  c002, g018, g040, f002. Bronstein: the algebraic case, Trager's algorithm; the open step is the test
  that a divisor is principal up to torsion over a number field.
* Radicals over two transcendentals refused by `xlRefuse`: n002, n004, n013; n020 (time).
* Height-2/3 towers behind a missing normalization: g063, n121, r1208, n097, f027, f006, r6003 (the
  normalized inputs are decided in under 5 s).
* n232, n238 (a decided E summand plus a decided N summand).

**(ii) Outside every implemented class (44 + 4 of the rerun), by the case of the algorithm:**
* *Algebraic extension of a transcendental tower that is not a simple radical of one monomial —
  Bronstein's mixed algebraic case (Trager's Hermite reduction and residues over `K(θ₁, …, θₙ)(x)`,
  with the Risch differential equation over the curve for the exponential part):* n021, n031, n025,
  n033 (genus 0 after `u = log x`), g061, n203, n204, n205, n207, n220, n221, n228, n233, n234, n239,
  the `where` curves n035, n036, n037, n041, n042; rerun: g003, g017, g082 (two conics under
  exponentials: the exponential case over a genus-1 base), g080.
* *Hyperexponential monomial `e^{iu}` over a tower in which `u` is not a polynomial in `x` — the
  transcendental exponential case over `ℚ(i)(x, θ₁, …)` (Hermite reduction, the residue criterion,
  the Risch differential equation with a rational or logarithmic `u′`):* c014, f036, g048, n214, n215,
  n223, n235, n237, n240, n241, n243, n244; with `u` algebraic (exponential over an algebraic
  extension): n211, n213, n224, n227.
* *Radicals of `cos`, `sinh` — a Kummer extension of `ℚ(i)(e^{ix})`, purely algebraic after
  `u = cos x`:* r4000, r4002, r4003, r6000.
* *Primitive (logarithmic) monomials over an algebraic curve or in a height-3 tower over `ℚ(i)` — the
  primitive case of the mixed algorithm:* g021 (genus 1), g026, g064.
* r2002 (an exponential `2^{√R}` of an algebraic function: exponential case over a conic).

**(iii) Outside the scope of the decision problem as posed (2 of the rerun, 0 new):** f040, f059
(generator artefacts `y eˣ/y where …`: not a rational function on the curve). Three further inputs are
decided but only up to a choice the differential-field statement leaves open, and are reported for that
reason: n092 `log(x²)/(x log x)`, n090, n091 (decided for every constant `c` in `log(x²) = 2 log x + c`),
and `log(x²)/log(x)` (n095), which is `2` when `log(x²) = 2 log x` and `2 + c/log x`, non-elementary, for
`c ≠ 0`: the tool answers E in all four modes (0.1–0.2 s), i.e. it reads `log(x²)` as `2 log x` — the
function semantics; the certificate line of `--ref` says so (`certified decision under ExpLogRel,
LogHomRel and LogExpRel … fsDecide`), and the default mode prints `normalized: (log(x) + log(x))*1/(log(x))`.

## Proposed vectors

`newvectors.txt` (40 inputs under a `# a174` header; `newvectors-checks.tsv`: how each was checked and
its four times). All are decided alike by the four modes in under 5 s on the loaded machine (34 of them under 0.6 s, the slowest 1.1 s). None repeats the shape of a suite vector:
* 9 pseudo-elliptic integrals from Pell units of degrees 3, 5, 5, 6, 6 and four N twins;
* 8 third-kind integrals at torsion points of orders 3, 4, 5, 6 with their N twins;
* 3 Goursat integrals (`u = x ± 1/x`);
* 10 algebraic-over-transcendental inputs (`√(x + √(eˣ+1))′`, `log(x + √(x + log x))′`,
  `(√(eˣ+1)√(log x+1))′`, `1/(log²x − x)` N, `1/(e^{2x} − x)` N, `(√(1+4eˣ) − 1)/2`, …);
* 8 towers with poles or dependent data (`exp(1/log log x)′`, `(e^{x/2}/(x+eˣ))′`,
  `(e^{x/3}/(e^{x/2}+log x))′`, `exp(eˣ − x)` N, `exp(e^{eˣ} + x)` N, `x e^{x/2}/(eˣ − 1)` N,
  `1/(log(x²) + log x)` N, `log(2x)/log x` N);
* `1/(x^{2/3}(1 − x^{3/2})^{2/3})` (N, Chebyshev with fractional `m`, `n`), `x^{√2} log x` (E).

## Not done

* `--no-limit` was capped at 150 s and run under load; "does not end in 150 s" is not "does not end".
* 70 of the 235 E answers of the new sample print their antiderivative after a substitution or as a
  certificate that `adcheck2.py` does not parse; they agree with the known labels and across the modes.
* sympy was limited to 20 s per input (one process): 221 of 455 decisive.
* Rubi sections 5.4–5.6, 7.4–7.6 (`acot`, `asec`, `acsc`, `acoth`, `asech`, `acsch`) are dropped by
  `rubi_extract.py`'s input filter; section 8 (special functions) was not drawn.
* The Pell scan found no unit of degree 7–12 in its box; the higher torsion orders asked for (7–12)
  are sampled only through the known order-8 example of the rerun (`t017`, still E).
* The causes name the function that prints the refusal; no profile (`sample`) was taken, the Mac being
  shared with three building agents.
