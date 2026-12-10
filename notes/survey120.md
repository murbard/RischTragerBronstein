# Survey a120: what `rtb` still cannot decide (2026-12-10)

Binary: the clone `~/src/rtb-a120` at its initial state (main 22dcc19 + a109–a119, 3123 vectors).
Generator: `survey/gen.py` (plain Python + sympy, seed 120), 1446 integrands in 27 classes, **not**
modelled on `tests/integrals.txt`. Each was run through `rtb --ref` and the default mode, 20 s
limit, 4 at a time (`survey/run.py`; raw output `survey/raw.jsonl`, one JSON line per input and
mode, with the first 3000 characters of the tool's output). Unknown answers got a sympy hint
(`survey/hints.py`, `hint1.py`: `risch_integrate` first, an *independent* decision on its class;
otherwise `integrate` with a numeric derivative check: marked **unverified**).

Classes (sizes controlled by the generator):

* `rat` — random `P/Q`, `deg P ≤ 6`, `deg Q ≤ 7`, repeated factors (answer E).
* `drv-explog`, `drv-alg`, `drv-mixed`, `drv-trig`, `drv-log` — **derivatives** (sympy `diff`, half of
  them through `together`) of random elementary functions of depth 1–3 over the four sub-grammars
  (exp/log towers; radicals of degree 1–4 polynomials, n = 2…5, nested, two radicals, log of
  algebraic; radicals of exp/log and exp/log of radicals; sin/cos/tan/atan/asin/sinh/cosh/tanh/asinh
  of polynomial, exponential, logarithmic and square-root arguments, products and quotients), and
  `F′ + c G′/(G+k)` (answer E by construction).
* `nonel-*` — classical non-elementary families with random parameters, a third of them plus a
  random derivative (answer N by Liouville/Chebyshev): `c·exp(p)`, `deg p ≥ 2`; `exp(ax)/(x+b)`,
  `xᵏ eˣ log(x+a)` (Ei); `sin/cos/sinh/cosh(ax)/(x+b)` (Si/Ci/Shi/Chi); `xᵏ/log(x+a)` (li);
  `log x/(x+a)` (dilog); `1/√p`, `deg p ∈ 3…6` squarefree, and `√(cubic)` (elliptic/hyperelliptic);
  `sin/cos(p)`, `deg p ∈ 2, 3` (Fresnel-type); `exp(eˣ)`, `log log`, `xˣ`, `atan x/x`, `e^{sin x}`,
  `sin x/x²`; `exp(−ax²+bx)`; `(quadratic)^{1/3}`, `(quadratic)^{1/4}`, `1/∛(deg 4, 5)`.
* `rnd-*` — random expressions of the same sub-grammars, plus products/quotients/powers of trig and
  inverse trig with exp/log/radicals (`rnd-trigprod`), radicals of polynomials of degree 1–6 with
  n ∈ {2,3,4,5,6}, two radicals, nested, in denominators, `1/(√p+√q)` (`rnd-rad`), radicals of
  exp/log and exp/log of radicals (`rnd-radtrans`) (answer unknown: sympy hint).
* `book` — 97 textbook/CAS-suite shapes reproduced from memory (Bronstein's book examples by family,
  Rubi/Timofeev-style rational, algebraic, trig, inverse-trig, hyperbolic, log; 92 with a known
  answer, 5 marked unknown).
* `syntax` — 56 easy integrals written the way users type them (`x**2`, `e^x`, `ln(x)`,
  `sqrt[3](x)`, `sin x`, `sin^2(x)`, `x²`, `√x`, `Log(x)`, `1/x dx`, `log10(x)`, …).

## The table (classes × outcomes)

"correct": the answer known by construction; "agrees (sympy Risch)": with sympy's
`risch_integrate` decision; "agrees (sympy hint)": with `integrate` (elementary antiderivative
checked numerically, or a special function in the result) — unverified; "answered, unchecked": no
reference. "no answer in time" = the default mode's own 16 s limit; "timeout 20s" = killed.

**default mode**

| class | n | correct | agrees(sympy Risch) | agrees(sympy hint) | answered, unchecked | WRONG | disagrees w/ hint | refused (reason) | no answer at bound | no answer in time | timeout 20s | parse error |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| book | 97 | 92 | 1 | 1 | 3 |  |  |  |  |  |  |  |
| drv-alg | 110 | 102 |  |  |  |  |  | 7 |  | 1 |  |  |
| drv-explog | 110 | 103 |  |  |  |  |  |  | 1 | 6 |  |  |
| drv-log | 40 | 31 |  |  |  |  |  | 3 |  | 6 |  |  |
| drv-mixed | 90 | 76 |  |  |  |  |  | 7 | 2 | 5 |  |  |
| drv-trig | 110 | 92 |  |  |  |  |  | 13 |  | 5 |  |  |
| nonel-Ei | 22 | 22 |  |  |  |  |  |  |  |  |  |  |
| nonel-Si | 13 | 13 |  |  |  |  |  |  |  |  |  |  |
| nonel-dilog | 7 | 7 |  |  |  |  |  |  |  |  |  |  |
| nonel-ellip | 26 | 23 |  |  |  |  |  | 2 |  | 1 |  |  |
| nonel-erf-shape | 8 | 8 |  |  |  |  |  |  |  |  |  |  |
| nonel-exp-poly | 14 | 14 |  |  |  |  |  |  |  |  |  |  |
| nonel-fresnel | 10 | 8 |  |  |  |  |  | 1 |  | 1 |  |  |
| nonel-li | 9 | 8 |  |  |  |  |  | 1 |  |  |  |  |
| nonel-nested | 6 | 5 |  |  |  |  |  | 1 |  |  |  |  |
| nonel-root | 8 | 7 |  |  |  |  |  | 1 |  |  |  |  |
| rat | 89 | 89 |  |  |  |  |  |  |  |  |  |  |
| rnd-alg | 100 |  | 16 | 19 | 32 |  | 1 | 16 |  | 16 |  |  |
| rnd-explog | 100 |  | 90 | 1 | 5 |  |  |  | 3 | 1 |  |  |
| rnd-mixed | 90 |  | 12 | 10 | 39 |  |  | 16 | 7 | 6 |  |  |
| rnd-rad | 90 |  |  | 8 | 28 |  | 2 | 13 |  | 39 |  |  |
| rnd-radtrans | 62 |  | 1 | 5 | 48 |  |  |  | 6 | 2 |  |  |
| rnd-trig | 100 |  | 21 | 21 | 31 |  |  | 24 |  | 3 |  |  |
| rnd-trigprod | 79 |  |  | 21 | 42 |  |  | 16 |  |  |  |  |
| syntax | 56 | 28 |  |  |  |  |  |  |  |  |  | 28 |
| syntax (after a120) | 56 | 52 |  |  |  |  |  |  |  |  |  | 4 |
| **all (before a120)** | 1446 | 728 | 141 | 86 | 228 | **0** | 3 | 121 | 19 | 92 |  | 28 |

**`--ref` (the verified reference function)**

| class | n | correct | agrees(sympy Risch) | agrees(sympy hint) | answered, unchecked | WRONG | disagrees w/ hint | refused (outside uClass) | timeout 20s | parse error |
|---|---|---|---|---|---|---|---|---|---|---|
| book | 97 | 91 | 1 | 1 | 3 |  |  | 1 |  |  |
| drv-alg | 110 | 91 |  |  |  |  |  | 16 | 3 |  |
| drv-explog | 110 | 95 |  |  |  |  |  | 3 | 12 |  |
| drv-log | 40 | 25 |  |  |  |  |  | 10 | 5 |  |
| drv-mixed | 90 | 67 |  |  |  |  |  | 14 | 9 |  |
| drv-trig | 110 | 82 |  |  |  |  |  | 18 | 10 |  |
| nonel-* (10 classes) | 123 | 115 |  |  |  |  |  | 6 | 2 |  |
| rat | 89 | 89 |  |  |  |  |  |  |  |  |
| rnd-alg | 100 |  | 16 | 18 | 31 |  | 1 | 18 | 16 |  |
| rnd-explog | 100 |  | 90 | 1 | 5 |  |  | 3 | 1 |  |
| rnd-mixed | 90 |  | 12 | 10 | 33 |  |  | 29 | 6 |  |
| rnd-rad | 90 |  |  | 8 | 26 |  | 2 | 16 | 38 |  |
| rnd-radtrans | 62 |  | 1 | 5 | 47 |  |  | 7 | 2 |  |
| rnd-trig | 100 |  | 21 | 20 | 25 |  |  | 33 | 1 |  |
| rnd-trigprod | 79 |  |  | 21 | 38 |  |  | 19 | 1 |  |
| syntax | 56 | 28 |  |  |  |  |  |  |  | 28 |
| syntax (after a120) | 56 | 52 |  |  |  |  |  |  |  | 4 |
| **all (before a120)** | 1446 | 683 | 141 | 84 | 208 | **0** | 3 | 193 | 106 | 28 |

Summary: of 1446 inputs the default mode answers 1186 (82 %), `--ref` 1119; 1119 are answered by
both modes and **the two modes never disagree**. **No wrong answer**: 0 against the 728 known
answers, 0 against the 141 sympy-Risch decisions. The 3 "disagreements" are sympy's: `log(√(3x−2)+2)`,
`∛(−2x)/(2x−1)`, `1/((−3x−3)(−x−3)^{1/4})` all have linear radicands (rationalisable: E, as the
tool says); sympy's `integrate` returned a `meijerg`/`gamma` form. The 5 `book` inputs marked
unknown: `(1+2x log x)e^{x²}`, `(2log²x−log x−x²)/(log³x−x² log x)` (residue `x` at `log x = 0`:
N), `x/√(x⁴+10x²−96x−70)`, `eˣ tan x`, `atan x/(1+x)` — all answered N. **Every one of the 97 book
integrals is answered by the default mode** (92 known-correct); the failures below come from
larger, random inputs.

## Ranked clusters (commonness × feasibility)

### 1. Input syntax (usability) — CLOSED by a120

28 of 56 typed variants were parse errors: `sqrt[3](x)`, `sin x`, `sin^2(x)`, `exp x`, `log x`,
`cbrt x`, `Log(x)`/`Sin[x]` (Mathematica), `E^x`, `x²`, `x·exp(x)`, `√x`, `−x` (U+2212),
`x^{2}`, `{x+1}^2`, `[x+1]^2`, `1/x dx`, `∫ …`, `log10(x)`, `log(x, 2)`, `log2(x)`, `1e3*x`,
`tg`/`ctg`/`cosec`, `xexp(x)`. Very common (the first thing a user types); purely CLI glue. Fixed in
`CLI/Parse.lean` (tokenizer and `pAtom` only): 52/56 now parse; the rest are deliberate (`abs`,
`π`/`Pi` — a transcendental constant, now with a clear message, `X`, `atan2`). See
`README-paragraph.md`.

### 2. Core exp/log towers: coefficient explosion in the Hermite reduction (performance)

drv-explog 7/110 and drv-log 6/40 without answer in the default mode, 12 + 5 `--ref` timeouts —
inside the class the README calls decided in "1–90 ms". Minimal reproducers (no answer in 40 s in
either mode; `rtb --quick` alone does not finish):

- `d/dx[1/((3x+1)(log(eˣ+1)+3))]` = `(-(3*x + 1)*exp(x) - 3*(exp(x) + 1)*(log(exp(x) + 1) + 3))/((3*x + 1)**2*(exp(x) + 1)*(log(exp(x) + 1) + 3)**2)`
- `d/dx[(x+1)/(x(log(eˣ+1)+1))]` (`survey/min127.txt` line 5)
- 0127 `(-3*(3*x + 1)*(8*x + 5)*exp(3*x) - 7*(exp(3*x) + 1)*(log(exp(3*x) + 1) + 3))/((3*x + 1)**2*(exp(3*x) + 1)*(log(exp(3*x) + 1) + 3)**2)` (> 120 s with `--no-limit`)
- 0105 `(6*x*(exp(x) + log(x) + 1) + (3*x - 2)**2*(-x*exp(x) - 1))*exp(-3*x/(3*x - 2))/(x*(3*x - 2)**2*(exp(x) + log(x) + 1)**2)`
- 0140, 0151, 0156 (`survey/raw.jsonl`); `d/dx[x/(log(eˣ+1)+1)]` takes 2.4 s and prints an
  antiderivative with coefficients like `514131492864*x*t0^9` for `x/(L+1)`.

Reason given: "no answer within the time limit". A `sample` profile of the hanging `rtb --quick`
(`frontIntegrateF → elMWF → stepMW → GPoly.hermiteLoop → solveBezout → GPoly.egcd`) spends all
its time in `GPoly.add`/`GPoly.mul`/`Rat.add`/GMP on growing coefficients: the extended Euclid in
`Q(x)(t₀)[t₁]` does not normalise (content / primitive part / fraction-free subresultant) the
coefficients of the nested fraction fields. Commonness: high for anything with a log over an
exponential or a rational coefficient with a non-trivial denominator (every derivative-shaped input
of height 2). Feasibility: engineering only (a normalising `egcd`/`redFrac`, or the Hermite step by
the Mack/linear-system variant over the tower), with a `@[csimp]` equality proof as the README's
other speed-ups; but it lives in the low-level `GPoly`/`COps` files (outside this agent's remit).
**Recommended next task.**

### 3. One radical of a random-coefficient polynomial of degree 3–6 (time)

Unanswered: radicands of degree 4: 11/35, degree 5: 7/19, degree 6: 7/14, degree 3: 6/54. Textbook
radicands (`1−x⁴`, `x⁴+1`, `x³+1`, `1−x³`, `2−x⁴`, `x⁴+x+1`) are fast; random ones are not:

- 0860 `sqrt(-2*x**4 + 2*x + 3)` (> 300 s with `--no-limit`), 0818 `sqrt(-2*x**4 - 3*x**2 + x - 3)`
- `cbrt(2*x^3+x+1)` (> 300 s), 0848 `(-2*x**3 - x**2 + x - 3)**(1/3)`, `cbrt(-x^3+x+1)`
- 1176 `(-x**2 + 2*x - 3)*sqrt(3*x**4 + x**3 - 2)`, 1198 `(x + 1)*sqrt(2*x**5 - …)/(3*x + 1)`
- also with a rational root: `sqrt((x+1)*(x^3+2))`, `sqrt(-3*x^2+x+2)*sqrt(-x^2+3*x+2)` (merged by
  `pSig` into one quartic with rational roots; still > 16 s)

Reason: "no answer within the time limit" (default), timeout (`--ref`). It is not the leading
coefficient alone (`sqrt(2x⁴+x+1)`, `sqrt(-x⁴+x+3)`, `cbrt(8x³+x+1)`, `cbrt(x³+2x+5)` are instant).
A `sample` profile of `rtb --no-limit 'sqrt(-2*x^4+2*x+3)'` shows the time in `Sup.hypMobFront`:
`torsSearch → supPrincipalC → colsNF/branchesN` (the torsion search for the divisor at infinity in
the field of one branch point, degree 4, `NFC.norm`), `mobData` (the Möbius data, `CPoly.mul` on
growing coefficients), `Kron.basisL`, and a concurrent `integrateRational` (`PrimPolyExample`)
whose Hermite loop runs on large coefficients.
Commonness: moderate (elliptic/hyperelliptic integrands with "ugly" coefficients). Feasibility:
medium — for integrands `A(x)·y^j` without finite poles (`∫√p`, `∫∛p`) the decision only involves
the place(s) at infinity: a `superFront`-style reduction over `ℚ(√lc)` (resp. `ℚ(∛lc)`) instead of
the branch-point field would answer without the degree-4–6 field.

### 4. Radicals over a transcendental tower: "no answer at this bound"

19 in the default mode (`rnd-mixed` 7, `rnd-radtrans` 6, `rnd-explog` 3, drv 3). Examples:

- 0872 `sqrt(exp(x) + 2)*log(x + 2)`; 0876 `x*(exp(x) + 3)**(1/3)*log(x)`
- 1284 `sqrt(log(2 - x) + 2)*exp(x)`; 1290 `sqrt(-3*x + log(x) - 2)*exp(x)`
- 1287 `sqrt(exp(2 - 2*x) - 3)*exp(x)`; 1238 `exp(2*x - 1)/(exp(1 - 2*x) + 3)**(1/3)`

Reason: the root-tower certificates (`rootTower`, `sqrtTower`, `rootTowerX`) are tried with a
bounded search and give up. Commonness: moderate (`√(eˣ+2)·…`, `eˣ√(log …)`). Feasibility:
medium: the README's "eventual answer" statement (`clsRT e → ∃ N, (uRun (.rootTower n a N) e).isSome`)
is the missing theorem; for 1287/1238 also the constant `e²` (see 9).

### 5. Arctangent/arcsine of a transcendental or algebraic argument beside other transcendentals

8 "arctangents together with more than one other transcendental" + 6 "this tower of two
generators is not one of the decided shapes" + 1–2 "sines, cosines or arctangents together with
the radical … (a curve that is not a conic)":

- 1106 `atan(exp(x))/sqrt(x)`; 1081 `x**(1/4)*atan(log(x))`; 1127 `exp(-sqrt(x))*asin(x)`
- 0400 `… + (exp(x) - tanh(x)**2 + 2)*atan(tanh(x**2 + x + 1))` (a derivative: E)
- 0466 (a derivative with `asin(x/2)`, `exp(x)`, `exp(2x)`: E)

Commonness: moderate (`atan(eˣ)`, `asin x` with an exponential appear in exercise lists).
Feasibility: medium: read `atan(a) = (1/(2i)) log((1+ia)/(1−ia))` with the algebraic constant `i`
(already a node for `uDecide0`), so the arctangent becomes a logarithm over the tower and the
existing log/exp machinery with algebraic constants applies; the curve `y² = 1 − u⁴` case needs the
genus-1 primitive (`conDecide` is conic-only).

### 6. Trigonometric functions of non-polynomial arguments

26 "trigonometric functions of these arguments" (default):

- 1100 `cos(x)*tan(sqrt(x))`; 1111 `sqrt(x)*tan(log(x))` (alone `tan(√x)/√x`, `tan(log x)/x` work)
- 0477 `exp(x)*exp(exp(x))*cos(exp(exp(x))) + 1/(2*sqrt(1 - x**2/4))` (each term alone works)
- 0430 `tanh(tan(exp(x))/(x e^x + 3))′`; 0423 `sin(asin(x/2)/(cosh(…)+2))′`; `cos(exp(exp(x)))`

Commonness: low–moderate. Feasibility: medium: the substitutions `x = u²`, `x = eᵘ` are applied
only when they rationalise everything; two different arguments (`x` and `√x`) need the tower
`ℚ(i)(u)(exp(i u))(exp(i u²))` with an independence check (the `tDecideXBR`/`T4` machinery has it
for polynomial arguments).

### 7. Sums of terms from different classes with one non-elementary term

- 0604 `x/log(x + 2) + cos(log(x))/x`; 0640 `3*sin(x**3 + …) + 1/(2*sqrt(x)*sqrt(x + 1))`
- 0626 `exp(x)*cos(exp(x)) + 1/sqrt(sextic)`; 0655 `(…)/(x + sqrt(-2*x - 1)) + exp(sin(x))`
- 0643 `(3x²+2x+1)/(cubic)^(2/3) + sin(cubic)`

The terms are decided one at a time already when all are elementary (`termwise`,
`HasElementaryIntegral.add`); "exactly one term not elementary ⇒ not elementary" needs each term's
decision in the field of the whole sum. Theory available: `combL_spec` (Tan4Sum) and
`hasElementaryIntegral_elementary_iff` (the whole field is elementary over the field of one term);
missing is a several-generator version of `subG_spec` (the field of the sum = field of the term +
finitely many exp/log/algebraic generators, each over the previous). Commonness: low in ordinary
integrals (mostly an artefact of this survey's N construction). Feasibility: medium.

### 8. Several different radicals (unmerged, nested, of different indices)

60 "several different radicals" + most of the `rnd-rad` timeouts (39):

- 1141 `1/(sqrt(-2*x**3 + 3*x**2 + 3*x) + sqrt(3*x**5 - …))` (also `1/(√p+√q)` = `(√p−√q)/(p−q)`)
- 1157 `sqrt(2*x**2 - 3*x)*(x**3 + 3*x + 3)**(1/3)`; 1150 `(3x²+x+1)^{1/3}·√(quintic)`
- 1173 `sqrt(x + sqrt(-x**3 + x**2 - 3*x - 2))` (nested, inner curve not parametrisable)
- 0208, 0245 (derivatives of products of two radicals: E)

Commonness: low–moderate (textbook nested radicals have parametrisable inner curves and work).
Feasibility: low: needs Trager's algorithm on a curve given by two generators (compositum), or an
integral basis of the compositum; the E side of derivative-shaped inputs could be served by the
`towerProp` proposal + check.

### 9. Transcendental or algebraic constants inside sums; dependent exponentials

- 0113, 0756 `exp(x)*exp(x**2 - 3*x + 1)*exp(-exp(x**2 - 2*x))`, 0771
  `(exp(3*x) + exp(2*x + 3))*log(exp(2*x/3 + 1/3) + 3)`, 0721 `log(log(x + 2))/(exp(x)*exp(3/2 - 9*x/2) + 1)`
  (exponents dependent over ℚ up to constants: `e^{3/2}`, `e³`): "no answer at this bound" /
  outside `uClass`.
- 0340, 0539 `(sqrt(2)*(…) + 4*sqrt(-x**2 - x + 1)*cosh(x - 2))/(…)`, 1074 `sqrt(2)*sqrt(x)*cosh(exp(x))`:
  "a root of a constant that is not a perfect power in Q" (the constant inside a sum, not a factor).

Commonness: low–moderate (CAS output is full of `sqrt(2)`, `exp(1)` factors). Feasibility: the
dependent-exponential case needs the function semantics (`FrontSem`) as the semantics of `UE`
(README, "dependent exponentials"); the `√2` case: `uDecide0` with the constant as a node of the
whole expression (works for products: `cfDecide`).

### 10. A conic without rational point under a logarithm

- 1246 `log(x + sqrt(3*x**2 + 3*x + 2))`; 0832 `log(x + sqrt(-3*x**2 + 2*x - 2))`;
  1253 `log(sqrt(-3*x**2 - 2))`; `log(x+sqrt(2*x^2+3))`, `log(1+sqrt(2*x^2+3))`, `log(sqrt(2*x^2+3))`
  (all > 16 s; with a rational point, `log(x+√(x²+x+1))`, `x·asinh x`, are instant).

Feasibility: cheap–medium: `UnifiedEuler` (`w = x + √(x²+c)`) generalised to `w = √a·x + y` with
the constant node `√a` (and `uDecide0`), or the shift/scale `y = √a·√((x+β)² + γ/a)`.
Commonness: low (textbook conics usually have a rational point).

### Smaller observations

- `--ref` is slower than the default on the height-2 towers (106 timeouts vs 92 "no answer in
  time"), and refuses 193 (`uClass` false) — mostly trig/inverse-trig mixtures, several radicals,
  algebraic constants.
- No crash, no output that the classifier could not read, no mode disagreement.

## Files

- generator `survey/gen.py`, inputs `survey/survey_in.txt` (id | class | known | expr)
- runner `survey/run.py`; raw outputs `survey/raw.jsonl` (2892 lines), `survey/raw_syntax2.jsonl`
  (syntax class on the a120 binary), sympy hints `survey/hints.jsonl` (`hints.py`, `hint1.py`)
- analysis `survey/analyze.py` → `survey/analysis.md`; `survey/table.py` → `survey/table.md`;
  features `survey/feat.py` → `survey/feats.json`; minimal reproducers `survey/min127.txt`
