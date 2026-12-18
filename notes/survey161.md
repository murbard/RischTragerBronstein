# Survey a161: what `rtb` decides on main 371a78d (2026-12-18)

Continues `notes/survey152.md` (fifth survey). Binary: the main copy `~/src/rtb/.lake/build/bin/rtb`
at 371a78d (5274 vectors), unchanged by a161. Generators, inputs, raw runs and scripts:
`/media/bigdisk/rtb-scratch/agents/a161/survey/` (`gen/`, `survey161_in.txt`, `raw/survey161.jsonl`,
`run161.py`, `causes.py`, `classify.py`, `chk/`). 305 inputs × 4 modes (1220 runs), 25 s limit,
two `rtb` at a time at nice 15 on the Mac mini, beside other agents' builds and benchmarks (load
12–15: times are inflated).

## Method

* **Inputs (305).** 95 from a130's 27-class generator at a new seed (`gen.py 161`, stratified,
  ids `g…`); 30 from `gen2.py 1612` (clusters 2–10, `c…`); 85 from a152's `gen4.py 1614` (inverse
  functions beside exp/log/radicals, trig towers, `aˣ`, offsets, nested radicals, `where` curves,
  height-3 towers, `f…`); 45 Rubi integrands drawn from the shapes of a153's refusal clusters
  (`rb1`/`rb5`/`rb7` extractions: linear and quadratic radicals, radicals beside `atan`/`asin`/
  `acosh`/`asinh`, `atanh(tanh(…))` beside half-integer powers, `r…`); 50 classical integrals with
  their textbook answers (Chebyshev binomials, Euler substitutions, elliptic, Ei/Si/li/erf,
  `t…`). Inputs whose text occurs in `tests/integrals.txt` or in the inputs of surveys a120–a152
  or of a153's Rubi runs were dropped; 21 classical inputs are spelled differently from a suite
  vector but equal to it after whitespace/`**` normalization (they are counted here, and not
  proposed as new vectors).
* **Checks.** Every answer against the answer known by construction or from the literature (235
  inputs), against sympy `risch_integrate`/`integrate` (`chk/hints.py`, all 305; 66 decisive),
  across the four modes, and every antiderivative printed in the default mode on an E answer
  differentiated numerically at 12 complex and 12 real points (`chk/adcheck2.py`: 155 E answers,
  109 checked complex, 106 real, 46 printed after a substitution and not parsed by the checker).

## Results

**No wrong answer.** No answer contradicts a known label, a decisive sympy answer or another mode;
every checked antiderivative differentiates back. Eight E answers where sympy returns a special
function (`N?`: f011, f030, f049, f068 nested Euler radicals, r100, r103, r108, t022) are
elementary by Chebyshev's criterion or by the Euler substitution, and four of them are checked by
differentiation.

| inputs | n | default | --ref | --total | --nocert |
|---|---:|---:|---:|---:|---:|
| gen.py 161 (a130 classes) | 95 | 87 | 87 | 87 | 87 |
| gen2.py 1612 (clusters 2–10) | 30 | 28 | 28 | 28 | 28 |
| gen4.py 1614 (a152 families) | 85 | 73 | 73 | 73 | 73 |
| Rubi refusal shapes (a153) | 45 | 23 | 23 | 22 | 23 |
| classical tables | 50 | 50 | 50 | 50 | 50 |
| **all** | 305 | **261** | **261** | **260** | **261** |

Median / 90th percentile time: default 0.22 / 4.1 s, `--ref` 0.10 / 1.1 s, `--total` 0.27 / 3.6 s,
`--nocert` 0.11 / 0.9 s. The modes disagree on four inputs only (an answer in one mode, none in
another): r101 (E in `--ref`/`--nocert`, 16 s limit in default/`--total`), r110 (E in `--nocert`
only), r107 (E in default only), r114 (E except `--nocert`).

## The 44 default-mode non-answers by cause, ranked

1. **Inverse trigonometric/hyperbolic functions beside algebraic radicals (15).**
   `√atan(2x)` or `atan(2x)^{5/2}` times `(12x²+3)^{k/2}` (r500, r502, r506, r508, r509),
   `acosh(2x)^{3/2}`/`asinh(2x)^{5/2}` with `√(3−12x²)` (r700, r701, r706), `√x/(3acos(5x)+2)`
   (r504), `(11−55x)^{3/2}(3asin(5x)+2)²/(35x+7)^{3/2}` (r501, a chain of two substitutions ending
   in "a root of a constant"), `atan(3x+2)/(9x²+12x+5)^{1/3}` (r507, arctangent beside a
   non-conic curve), and four true-E derivatives of `asech(x²/4)`, `acsch(log x)` whose
   derivative brings `√(1−x⁴/16)` beside the radical inside `asech` (f025, f044, f063, f082).
   The default mode says "several different radicals"; `--ref` "outside the class of uDecide".
   This is a153's rubi5/rubi7 cluster, confirmed on fresh integrands.
2. **`atanh(tanh(3x+2))` beside half-integer powers of x (5):** r702, r704, r705, r707, r709.
   After `y² = x` the search runs out the 16 s limit (25 s timeouts in `--ref`/`--nocert`).
   `atanh(tanh(u)) = u` for real `u` would reduce all five to Chebyshev binomials.
3. **Mixed towers with several radicals over exp/log (5):** g003, g025 (16 s limit), g082
   (`√(2x+4)·exp(√x)·exp(√(2x+3))`), f007 (`√(x²+1)·asinh(x−3)`: two conics), g017 (`no answer
   at this bound` after `y² = x`).
4. **Two radicals of different index or of linear factors (5):** g044, g080 (a fifth root beside
   a fourth or square root), r106 (`(3x+2)^{3/2}/(7x+5)^{7/6}`, 16 s), r124 (three square roots
   of linear factors over `(5x+7)^{3/2}`: an elliptic curve, 16 s), r101
   (`(x+1)^{−1/3}(x²−x+1)^{−1/3} = (x³+1)^{−1/3}`, E by Chebyshev; answered by `--ref`).
   The last one would be answered by merging radicals of one index into the radical of the
   product before the search.
5. **Trigonometric functions of non-linear arguments beside other functions (3):** c005
   (`sin(eᵉˣ)cos x`), f018 (`tanh(sin √(−2x−3))…`), f036 (`log x · tanh(sin x)`).
6. **One radical over a curve of genus ≥ 2, 16 s limit (3):** c002 (cube root of a quartic),
   g018 (fourth root of a quartic), g040 (fourth root of a sextic): the torsion searches of
   `uDecideS` (25 s timeouts in `--ref`, see the a161 search budget).
7. **Radicands that are perfect powers (3):** r110 (`√(9x⁴+12x²+4) = 3x²+2`), r123 (`√(x⁻⁴)`),
   r111 (`√(2−2x²)·√(x²−1) = √−2·(x²−1)` up to branch): "a root of a constant that is not a
   perfect power" or "several radicals". r110 is answered by `--nocert` only.
8. **`… where F(x, y) = 0` curves (4):** f002, f021 time out in all modes (genus 1 curve
   `y² = 3x⁴+…` with a pole at `y = −1`; `y³ = −x³+…`); f040, f059 are generator artefacts
   (`y·exp(x)/y`: not rational in x, y), refused as unsupported.
9. **A radical over exp with a constant offset (1):** f051 `√(eˣ + e^{3x−2})`, "no answer at
   this bound".

## Not done

* sympy's `integrate` gave a decisive answer on 66 inputs only; the 46 E answers printed after a
  substitution were not checked by differentiation (the checker does not parse them); they agree
  with the known labels and across the modes.
* The 25 s limit and the load (12–15) mean the times above are upper bounds.
