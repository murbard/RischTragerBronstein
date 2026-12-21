# Survey a208 (ninth survey): what `rtb` decides on main at 7ba5ea4, after a190–a202 (2026-12-21)

Continues `notes/survey194.md` (a194's survey and the a196–a202 follow-ups). Binary: an APFS clone
(`cp -c`) of the main copy's `~/src/rtb/.lake/build/bin/rtb` on the Mac mini, built at 7ba5ea4
(a190–a202 merged; `tests/integrals.txt` 6929 lines), copied to `~/a208/rtb` so that a rebuild of the
main copy during the runs could not change it. No Lean change, no clone, no build. Everything is in
`/media/bigdisk/rtb-scratch/agents/a208/`: generators `gen/`, inputs `survey208_in.txt`
(id | family | label | input), reasons `survey208_reasons.tsv`, raw runs `raw/*.jsonl`, scripts
`scripts/`, checks `chk/`, `newvectors.txt`, `newvectors-checks.tsv`. 25 s process limit per run,
nice 15, at most two `rtb` at a time (one runner, two threads: two modes of one input at a time).
Five other agents built on the Mac during the runs: load averages 8–24 (median 13–14). **All times
are upper bounds.**

## Method

* **Reruns.** survey194's 723 inputs, survey174's 455 and survey161's 305, four modes each (default,
  `--ref`, `--total`, `--nocert`), with a194's runner `scripts/run194.py` (`--time` on every run),
  compared with a194's merged runs (`a194/raw/survey194_merged.jsonl`, `rerun174_merged.jsonl`,
  `rerun161_merged.jsonl`) by `scripts/cmp208.py`, which also counts survey194's 96 default-mode
  non-answers by a194's eight causes.
* **Retries.** Every run that failed only by time (process timeout, the 16 s limit of the default and
  `--total` modes, "abandoned after") was run once more after all the main runs (`scripts/mkretry.py`):
  95 runs of the new sample, 102 of the survey194 rerun, 39 of the survey174 rerun, 7 of the survey161
  rerun (load 13–17). **One of the 243 retries answered**: g003 (survey161) in `--nocert`, E in 23.2 s
  (25.0 s at the first run; 20.9 s at a194). The time-limited non-answers below are stable.
* **New sample (684 inputs, 2736 runs).** No input occurs (whitespace removed, `**` as `^`) in
  `tests/integrals.txt` or `tests/proposal-only.txt` at 7ba5ea4, a194's inputs and Rubi draws, the
  inputs of surveys a120–a174, or any `*_in.txt`/`newvectors*.txt` of the scratch directories
  a12x–a20x (`gen/excl.py`, extended from a194's to a194 and the a2xx agents; 773 generated inputs
  dropped as already used). Assembled by `gen/pick208.py`:
  * 174 from the earlier generators at new seeds: 60 from a130's `gen.py 208` (`g…`), 24 from
    `gen2.py 2082` (`c…`), 40 from a152's `gen4.py 2084` (`f…`), 50 from a174's `gen7.py 2087` (`o…`,
    Chebyshev labels recomputed with exact fractions inside `pick208.py`, a194's `fixlabels.py` fix).
  * 217 from a194's `gen8.py` at two new seeds (2088, 20882; `w…`): only the randomly drawn parts of
    its families survive the exclusion (the hand-written lists were all used by a194): (a) 54 `where`
    curves (implicit derivatives on Kummer and non-Kummer curves over `x`, `log x`, `eˣ`), (b) 23 roots
    over exp/log towers with poles, (c) 28 Chebyshev products and derivatives of radicals with
    multiplicities, (d) 41 superelliptic torsion/non-torsion integrals of genus 2–6, (e) 20 fractional
    powers of trig/hyperbolic functions, (g) 11 algebraic beside log/exp/atan, (i) 40 depth-4–5
    derivatives and perturbations.
  * 49 Rubi integrands (sections 1.1–1.3, 2–7, `rubi_extract.py --sample 300 --seed 208`, half by
    a194's shape score, half at random; `gen/rbx208.py`).
  * **Two new families** (`gen/gen9.py 2089`), the areas a197–a202 changed:
    * (j) 140 **trigonometric/hyperbolic functions of non-polynomial arguments** (`t…`): 46 `tj-sub`
      — `h(φ(x))·φ′(x)` or `h(φ(x))` with `φ` ∈ {`log x`, `2 log x`, `log x + 1`, `√x`, `√(x+1)`,
      `x^{1/3}`, `1/x`, `eˣ`, `e^{2x}`, `x/(x+1)`} and `h` ∈ {`T(u)`, `T(u)/u`, `u T(u)`, `T(u)²`,
      `T(u)/(u+1)`, `T(u)/u²`, `eᵘ T(u)`, `T(u) T(2u)`, `1/(T(u)+2)`, `T(u)³/u`, `u² T(u)`}, `T` ∈
      {sin, cos, tan, sinh, cosh, tanh}, labelled by sympy's `risch_integrate` on the `u`-integrand
      rewritten through `exp(i u)`/`exp(u)`; 36 `tj-drv` derivatives of random `F` built from such
      functions beside `eˣ`, `log x`, radicals, `atan x` (E; `F′` compared numerically); 12 `tj-pert`
      (a `tj-drv` input plus a classical non-elementary term: N); 46 `tj-hand` (`sin(log x)`,
      `tan(log x)`, `sin(√x)/x`, `sinh(log x)/log x`, `sin(1/x)`, `x cos(eˣ) eˣ`, `sin(x/(x+1))`,
      `cos(2 atan x)`, …, labelled by a stated substitution and Si/Ci/Shi/Chi/Ei, 6 left `?`).
    * (k) 104 **`where` curves over exponentials** (`x…`): 43 `xk-drv` implicit derivatives `d/dx G(x, y)`
      on 18 curves (`y² + y = eˣ`, `y³ ± y = eˣ`, `y⁵ + y = eˣ`, `y³ + y = 2eˣ + 1`, `y⁴ + y = eˣ + 1`,
      `y⁴ − 2y² = eˣ`, `y² + 2y = eˣ − 1` — the shape `P(y) = c eˣ + d` that a197 reads in `u = y` — and
      mixed curves `y² + y eˣ = x`, `y³ − y eˣ = x`, `y³ + y² = x² eˣ`, `y³ + eˣ y = 1`, `x y² + y = eˣ`,
      `y³ + y = x + eˣ`, `y² + x y = eˣ`, Kummer `y² = eˣ + x`, `y³ = e^{2x} + 1`); 36 `xk-sub` on
      `P(y) = c eˣ + d` (`x = log((P(y) − d)/c)`, label: sympy `risch_integrate` of the `y`-integrand);
      10 `xk-pert` (a derivative plus `e^{x²}`, `eˣ/x`, `1/log x`, `x/(eˣ+1)`, `e^{eˣ}`, `1/(x(eˣ+1))`: N,
      the term lies in `ℚ(x, eˣ)` and an elementary integral over the algebraic extension would give one
      over `ℚ(x, eˣ)`); 15 `xk-open` (Chebyshev after `u = eˣ` where it applies, else `?`).
* **Checks.** (1) Known label by construction, a stated argument or Rubi: 605 of 684 inputs. (2) sympy
  `risch_integrate`, else `integrate` with a numerical check, on the 520 inputs without `where`
  (`chk/hints.py`, 60 s each): 222 decisive. (3) Across the four modes. (4) Every antiderivative
  printed by the default and `--total` modes differentiated numerically at 4 complex and up to 12 real
  points (`chk/adcheck2.py`), also on the three reruns' default mode. (5) For the proposed vectors, `F`
  written from the construction and differentiated independently of `rtb` (`chk/vecs208.py`; on
  `where` curves at every root `y`).

## Results

**No wrong decision.** No answer (E or N) of any mode, in the new sample or the three reruns,
contradicts a known label (605 + 584 + 364 + 235 inputs) or another mode; on the 66 unlabelled
inputs that the default mode decides in the new sample, sympy is decisive on 18 and agrees on all 18.
sympy differs only where a known E is returned by `integrate` as a hypergeometric/Γ form (f011, f030,
r1301, w067, w068, w071, w072 in the new sample; the same 20 as a194 in the rerun of its inputs).

**No wrong antiderivative either, but one ambiguous print.** t098 `sec(sqrt(x))**2` — default and
`--total` answer E and print, after the substitution `x = u²`,

    antiderivative in u = x^(1/2):
      (in u)
      (1)*(2*u)*((-2*u)/(-1 + u^2)) + sum over the roots a of -1 + a^4 of (8*a)/(4*a^3) * log(u - a)

The checker reads every `u` as `√x` and finds a mismatch at all points. The second `u` (inside the
fraction and the logarithms) is the half-angle variable `tan(u/2)` of the trig integrator: read so,
the expression is `2u tan u + 2 log cos u` (+ constant), which differentiates to `2u sec² u` (checked
at 4 points to 10⁻¹⁶). Without the substitution the same route prints `antiderivative, with u =
tan(x/2): (1)*(x)*((-2*u)/(-1 + u^2)) + …` (probe s03 `x sec² x`), i.e. it names the half-angle
variable; after `x = u²` the root variable and the half-angle variable are both printed `u` and the
"with … = tan(…/2)" line is dropped. Probes (`raw/probes_sec.jsonl`, default and `--total`):
`sec(√x)²`, `1/cos(√x)²`, `1/sin(√x)²` print the clashing form; `sec(√x)²/√x`, `tan(√x)²` print
`tan(u/2)` explicitly and are fine. The decisions of the probes are all right, including the N ones
(`sec(x^{1/3})²` → `3u² sec² u`, `1/cos(log x)²` → `eᵘ sec² u`, `√x sec(√x)²`, `sec(√x)`,
`1/(cos √x + 2)`: each reduces to `∫ u tan u`, `∫ eᵘ tan u`, `∫ u sec u`, `∫ u/(cos u + 2)`). A
cosmetic fix for the printer (the `decideExp_spec_subst` branch: name the half-angle variable, as the
unsubstituted branch does). Not a wrong answer.

The antiderivative check (default mode unless stated):

| run | E answers | checked at complex points | also on the real line | not parsed by the checker | mismatch |
|---|---:|---:|---:|---:|---:|
| new sample, default | 375 | 155 | 154 (2 without real points) | 218 | 2, both the checker's: t098 (above), r1303 |
| new sample, `--total` | 372 | 135 | 135 (1) | 235 | the same two |
| survey194 rerun | 378 | 200 (+1 not evaluable) | 196 (5) | 178 | 0 |
| survey174 rerun | 249 | 163 (+1) | 156 (8) | 84 | 0 |
| survey161 rerun | 172 | 113 | 109 (4) | 59 | 0 |

r1303 `(273x³ + 608x² + 449x + 110)^{-3}` is the checker's (values of order 10⁻¹²; the finite
difference loses the digits): the printed antiderivative (rational part plus a log-sum over the roots
of `(13x + 11)(7x + 5)(3x + 2)`) differentiates to the integrand at 5 real and complex points to 15
digits (mpmath, 50 digits, `chk/r1303_check.py`).

### Rerun of survey194's 723 inputs

| mode | E | N | decided / 723 | a194 | outside (`O`) | no answer (`U`) | timeout 25 s (`T`) | median | 90th pct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| default | 378 | 291 | **669** | 627 | — | 54 | 0 | 0.34 s | 2.92 s |
| `--ref` | 357 | 285 | **642** | 596 | 36 | 15 | 30 | 0.26 s | 2.46 s |
| `--total` | 367 | 285 | **652** | 611 | 40 | 31 | 0 | 0.34 s | 4.04 s |
| `--nocert` | 358 | 285 | **643** | 596 | 37 | 13 | 30 | 0.24 s | 2.44 s |

58 inputs changed (`raw/cmp_rerun194.txt`): **42 from a non-answer to an answer in the default
mode, none lost, no E↔N change**; 16 changes in the other modes only (w288, w294, w310, w362, w369
gained in `--ref`/`--nocert`; the rest between non-answers: `--ref` now stops at its budget, 15 s,
where it hit the 25 s process timeout, a202's budgets). survey194's 96 default non-answers by a194's
causes:

| cause (survey194) | n | decided now: default | `--ref` | `--total` | `--nocert` | which |
|---|---:|---:|---:|---:|---:|---|
| 1 `where` curves over log/exp, not Kummer | 26 | **16** | 16 | 16 | 16 | w001 w006 w021 w056–w059 w085 (exp, a197); w018 w026 w029 w030 w034 w035 w083 w091 (log, a202) |
| 2 trig of non-polynomial arguments beside other nodes | 16 | **2** | 2 | 2 | 2 | r4005 (a198), w277 |
| 3 fractional powers with two exponents | 13 | **12** | 12 | 12 | 12 | all but r4000 (a196, a199) |
| 4 roots over exp/log towers with poles | 14 | **3** | 3 | 3 | 3 | w470, w496 (a196), w116 (default only) |
| 5 one radical, genus ≥ 1 (torsion search) | 11 | **5** | 5 | 5 | 5 | w235 w236 w239 w245 w249 (a200's Cantor-chain non-torsion, 0.6–1.4 s) |
| 6 curve over ℚ with one log/exp on top | 7 | **4** | 4 | 4 | 4 | w379 w395 w397 w398 (a201, 3–7 s) |
| 7 products of radicals of different radicands | 5 | 0 | 0 | 0 | 0 | |
| 8 depth 4–5, several radicals and inverse functions | 4 | 0 | 0 | 0 | 0 | |
| **all** | 96 | **42** | | | | |

Still not decided from these: cause 1 — w000, w020 (`y² + y eˣ = x`), w004, w015, w019 (mixed curves
over `eˣ`), w023, w025 (shape test), w008, w013 (time, now the 16 s limit), w088 (pole algebraic over
the level); cause 2 — 14 (g020, g042, o031, o035, o036, o040, o046, w262, w466, w473, w474, w494,
w497, w502); cause 3 — r4000; cause 4 — 11; cause 5 — g018, o015, f002, r1300–r1302; cause 6 — w375,
r5000, r5002; causes 7, 8 — all.

### Rerun of survey174's 455 inputs

| mode | E | N | decided / 455 | a194's rerun | outside | no answer | timeout | median | 90th pct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| default | 249 | 173 | **422** | 418 | — | 33 | 0 | 0.22 s | 2.91 s |
| `--ref` | 245 | 172 | **417** | 410 | 25 | 3 | 10 | 0.10 s | 1.24 s |
| `--total` | 247 | 173 | **420** | 414 | 27 | 8 | 0 | 0.21 s | 4.04 s |
| `--nocert` | 243 | 171 | **414** | 410 | 28 | 2 | 11 | 0.10 s | 1.19 s |

17 changed (`raw/cmp_rerun174.txt`): 5 gained in the default mode (c020, g062 cube roots N 1.2–4.5 s;
**n007 E in 0.4–0.9 s** — a196's fix, `--nocert` still no answer as a196 said; n025 N; n223 E), r6001,
r6002 and n191 gained in `--ref`/`--nocert`, n243 in `--total`. **Lost:**

* **n020** (default E in 16.1 s at bbbcca3, the derivative of `(x + √(x + log x))/(eˣ+1)`): now
  "no answer" at 16.3 s — it was answered at the edge of the 16 s limit; the retry (load 17) again stops at 16.4 s in the
  default and `--total` modes. A loss by time at the limit, not by route.
* **n231 and n234 in `--nocert`** (E in 0.06 s and N in 9.2 s at bbbcca3; the other modes still
  answer): a regression of a196's reading `root(exp u, n) = exp(u/n)`. `--nocert` now reads
  `√(exp(atan(log(x² + 1))))` as `exp(atan(log(x² + 1))/2)` first and then answers "outside the class
  of uDecide" in 0.05 s, where before it decided the unread input by `rtDecideE` (a certified
  checker of a proposed `F`). Minimal (`raw/probes_nocert.jsonl`, four modes): `x·√(exp(atan(log(x²+1))))/((x²+1)(log²(x²+1)+1))`
  and `√(exp(atan(log x)))/(x(log² x + 1))` — E in default/`--ref`/`--total` (0.3–0.5 s), **O in
  `--nocert`**; also the read form typed directly (`x exp(atan(log(x²+1))/2)/…`) is O in `--nocert`;
  `√(exp(atan x))/(x² + 1)` and `exp(atan(x)/2)/(x² + 1)` are E in all four modes. So the cause is
  that `--nocert` decides `exp(½ atan(L))` with `L` a logarithm by no route, and the reading now
  hides the form `rtDecideE` accepts. Fix (not done here, a survey): in `--nocert` try the unread input
  when the read one is outside, or skip `rootExp` when the radicand's argument is not a polynomial
  in `x`. Not a wrong answer.
* n233 (`--ref`/`--nocert` N in 21 s at bbbcca3): now T at 25 s in both, also at the retry (load 16–17).

### Rerun of survey161's 305 inputs

| mode | E | N | decided / 305 | a194's rerun | outside | no answer | timeout | median | 90th pct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| default | 172 | 130 | **302** | 300 | — | 3 | 0 | 0.16 s | 1.33 s |
| `--ref` | 172 | 130 | **302** | 300 | 2 | 0 | 1 | 0.08 s | 0.61 s |
| `--total` | 171 | 130 | **301** | 299 | 3 | 1 | 0 | 0.15 s | 1.44 s |
| `--nocert` | 169 | 130 | **299** | 298 | 3 | 0 | 3 | 0.08 s | 0.49 s |

Three changed, none lost: f002 (`1/((x+2)(y+1)) where y² = 3x⁴ + 2x² − x + 3`, TTTT → NNNN in 6.5 s),
g018 (fourth root of a quartic, NNNN in 1.4–1.6 s; was 16 s/25 s), g003 (`--nocert` E at 21 s → T at
25 s; E in 23.2 s at the retry, so unchanged after merging). The three default non-answers: g003,
g017, g040.

### New sample (684 inputs)

| inputs | n | labelled | default E | default N | default | `--ref` | `--total` | `--nocert` | any mode |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| gen.py 208 (a130 classes) | 60 | 45 | 21 | 37 | 58 | 56 | 58 | 56 | 58 |
| gen2.py 2082 (clusters 2–10) | 24 | 21 | 18 | 5 | 23 | 23 | 23 | 23 | 23 |
| gen4.py 2084 (a152 families) | 40 | 23 | 26 | 14 | 40 | 40 | 40 | 40 | 40 |
| gen7.py 2087 (a174 families) | 50 | 50 | 26 | 13 | 39 | 41 | 39 | 41 | 42 |
| (a) `where` curves | 54 | 54 | 33 | 4 | 37 | 36 | 36 | 36 | 37 |
| (b) roots over exp/log towers with poles | 23 | 23 | 11 | 8 | 19 | 20 | 19 | 20 | 20 |
| (c) radicals with multiplicities | 28 | 28 | 20 | 8 | 28 | 28 | 28 | 26 | 28 |
| (d) genus 2–6 superelliptic, torsion | 41 | 41 | 18 | 23 | 41 | 41 | 41 | 41 | 41 |
| (e) fractional powers of trig/hyperbolic | 20 | 20 | 8 | 12 | 20 | 19 | 20 | 19 | 20 |
| (g) algebraic beside log/exp/atan | 11 | 11 | 10 | 0 | 10 | 10 | 10 | 10 | 10 |
| (h) Rubi | 49 | 23 | 22 | 18 | 40 | 40 | 40 | 40 | 40 |
| (i) depth 4–5 derivatives, perturbations | 40 | 40 | 17 | 8 | 25 | 24 | 23 | 22 | 25 |
| **(j) trig/hyperbolic of non-polynomial arguments** | 140 | 134 | 82 | 56 | **138** | 137 | 138 | 135 | 138 |
| **(k) `where` curves over exponentials** | 104 | 92 | 63 | 15 | **78** | 79 | 78 | 79 | 79 |
| **all** | 684 | 605 | 375 | 221 | **596** (87.1 %) | 594 | 593 | 588 | 601 |

| mode | E | N | decided | outside (`O`) | no answer (`U`) | timeout 25 s (`T`) | median | 90th pct | total time | on non-answers |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| default | 375 | 221 | 596 | — | 88 | 0 | 0.28 s | 4.07 s | 1046 s | 622 s |
| `--ref` | 371 | 223 | 594 | 29 | 36 | 25 | 0.14 s | 3.08 s | 1248 s | 812 s |
| `--total` | 372 | 221 | 593 | 38 | 53 | 0 | 0.26 s | 4.10 s | 1101 s | 663 s |
| `--nocert` | 367 | 221 | 588 | 32 | 36 | 28 | 0.13 s | 2.98 s | 1282 s | 891 s |

Per class (default decided / n): tj-sub 45/46, tj-drv 35/36, tj-pert 12/12, tj-hand 46/46;
xk-sub 36/36, xk-drv-nk-exp 23/24, xk-drv-kummer 4/4, xk-drv-nk-mix 2/15, xk-open 10/15, xk-pert 3/10;
wa-drv-kummer 18/19, wa-drv-nk-x 8/8, wa-drv-nk-exp 6/14, wa-drv-nk-log 1/9, wa-sub-log 4/4;
wb-drv 11/13, wb-pert 8/10; wc 28/28; wd 41/41 (torsion 10, twins 9, cube roots of genus 3–6 8,
non-torsion 14); we-frac 20/20; wg-drv 10/11; wi-drv 17/26, wi-pert 8/14; o: nd-cheb 10/10, nd-pell
8/8, nd-third 8/8, na/nb 8/8, ne-drv3 5/10, ne-pert 0/6; Rubi 40/49.

What the two new families show: **(j) is decided almost completely** (138/140, the two exceptions
below); a198's logarithm-as-variable and the root-of-`x` and exp readings cover the arguments of the
generator (`log x`, `c log x + d`, `√x`, `√(x+1)`, `x^{1/3}`, `1/x`, `eˣ`, `e^{2x}`, `x/(x+1)`,
`atan x`, `log(x²+1)`, `√(x²+1)`), including the N cases by Si/Ci/Shi/Chi and the hyperbolic ones that
are rational in disguise (`tanh(log x)`, `cosh(2 log x)/(x²+1)`). **(k) is decided exactly on the
curves `P(y) = c eˣ + d`** (a197's reading: xk-sub 36/36, xk-drv-nk-exp 23/24, a194's w001–w085
now) and **not at all on the mixed curves** where `eˣ` multiplies a power of `y` or `x` appears beside
`eˣ` (2/15 derivatives; both answered ones are quadratics read by the formula).

The modes differ on 20 inputs, never between E and N (`raw/tables_survey208.txt`). Default-only
answers: o041, t035 (`cosh(x/(x+1)) cosh(2x/(x+1))/(x+1)²`, also `--total`), g004, g025, w124,
w150, w193 (`--ref` stops at its budget or is outside); answers of `--ref`/`--nocert` that the default
mode misses at its 16 s limit: o036, o044, o046, w211, x028 (14–23 s).
Slowest default answers: w142 15.4 s, w002 11.4 s, o041 9.8 s, w131 9.4 s, w212 8.3 s; 21 answers at
4.0–4.2 s (the default mode's 4 s stage).

## The 88 default-mode non-answers of the new sample, by missing piece, ranked

(`raw/causes_survey208.txt` groups them by the message printed. Times d/r/t/n in seconds.)

1. **Non-Kummer `where` curves over an exponential that are not `P(y) = c eˣ + d` (25, family (k)
   and (a)).** `y³ − y eˣ = x` (w003, w022, w187, x015, x032, x090), `y³ + y² = x² eˣ` (w010, w184,
   x013, x030), `y³ + y = x + eˣ` (x002, x020, x037, x091), `y³ + eˣ y = 1` (x016, x033, x094, x095 —
   x095 is `−y′/y`, E), refused at once in all modes: `unsupported: a curve of degree n in y over
   logarithms or exponentials that is not read as a radical or a quadratic; the non-Kummer front end …
   does not apply`; `x y² + y = eˣ` (x001, x019, x036, x044): `unsupported: the equation must be a
   polynomial in x and y, monic in y up to a constant` (0.1 s); the quadratics `y² + y eˣ = x` (w188,
   x089) and `x y + y² = eˣ` (x028): 16 s / no answer at this bound (x028: `--ref` E in 19.8 s, as a
   square root of `x²/4 + eˣ`). *What it needs:* a197 showed that `nk_decidesTEV`/`TRE` need
   `nkShape0` and cover only Kummer curves; for these curves `x` is not a rational function of `y` and
   `eˣ`, so the reading in `u = y` does not apply either. They are Bronstein's mixed algebraic case
   over `ℚ(x, eˣ)` (Trager's integral basis and Hermite reduction over the exponential level, residues
   over the curve) — or, for the curves linear in `eˣ` (`eˣ = (x − y³)/(−y)`, `eˣ = (y³ + y²)/x²`,
   `eˣ = (1 − y³)/y`, `eˣ = y³ + y − x`), the field `ℚ(x, y)` with `eˣ` eliminated: `ℚ(x, eˣ, y) =
   ℚ(x, y)` with the derivation given by the curve — a *non-algebraic* derivation on `ℚ(x, y)`
   (`y′ = (rational in x, y)`), the case of an exponential extension written as a curve. 18 of the 25
   are derivatives (E by construction), so the E half would come from the same Hermite reduction.
2. **Non-Kummer curves over a logarithm with poles, derivatives (8, family (a)).** w006, w016,
   w182, w191, w196, w201 (`y⁴ + y = log x`, `y³ + y = log x`, `x y² + y³ = log x` with `(y − x)²`,
   `(x + y)`, `(y + 1)³` below): 16 s in default/`--total`, 25 s in `--ref`/`--nocert` ("the curve
   front end", a202's clock); w015, w192 (`y³ + y log x = x`, mixed): refused at once. a202's reading
   in `y` decides w026–w091 (a194) and wa-sub-log 4/4 here, but these derivatives have `x` beside `y`
   in the denominators, so after `x = exp Q(y)` they are in `ℚ(y, e^{Q(y)})` with poles at
   `y = e^{Q(y)}` — the transcendental case with a non-trivial Risch equation; the time goes there
   (not profiled).
3. **Trigonometric functions of non-polynomial arguments beside other nodes (17; (i), o, g, Rubi).**
   `unsupported: trigonometric functions of these arguments: …`: g020 `sin(cosh √x + tanh x)`, g026,
   o034, o040, o049 (`cos(log(x²+1))` with `x(−2x−3) + log …`), w148, w157, w175, w177; with time:
   o048, t081 (`tan(log(x²+1)/2)` products, E), w140, w176 (`sin(x²+3)`, `cos x` in one denominator:
   16 s/25 s); r4004 `cos(3x+2)³/sin(6x+4)^{11/2}` (Rubi E; the arguments are polynomial but
   `6x + 4 = 2(3x + 2)` is not recognised as a multiple with an offset, and the power is half-integral);
   t018 `tanh(log x + 1) tanh(2 log x + 2)/x` (E: `u = log x + 1`, or rational in `x` with the
   constant `e`): "no answer at this bound" / `--ref` outside — the shifted logarithm `log x + 1`
   inside a hyperbolic function is the only (j) input missed besides t081; w144, r7001 (with `atan`,
   `atanh`).
   *What it needs:* as a194's cause 2: `e^{iu}` over a tower where `u` is a rational function of
   several nodes, or a logarithm of a non-monomial (`log(x²+1)`, `log(x + log(…))`); a198 covers
   `log(c xᵏ)` only.
4. **`P(y) = c eˣ + d` curves whose integrand has nodes outside the reading (9, family (k)).**
   w017, w197 (`log x` in the integrand: after `x = log P(y)` it is `log log P(y)`), x041
   (`√(y² + 1)`: a radical over the curve), x043, x045, x050 (N perturbations `e^{x²}`, `eˣ/x`,
   `e^{eˣ}`: refused at once, `unsupported: a curve of degree n …`), x047, x049, x052 (`+ 1/log x`:
   16 s/25 s, the curve front end). *What it needs:* a197's reading `ecOK` requires the integrand in
   `ℚ(x, eˣ, y)`; with another node the read integrand is in a log tower over `ℚ(y)` with the extra
   node on top (`log log P`, `exp(log² P)`, `1/log log P`) — `uDecideS` could take it if the reading
   passed the node through; for the perturbations the N answer would also follow from a "term-wise"
   split (a183's sums sharing nodes) since the added term lies in `ℚ(x, eˣ)` alone.
5. **Mixed algebraic case: several radicals over towers with inverse functions (10, (i), o, Rubi).**
   `several different radicals`: o043, o044, o047, w038, w143, w152, w171, r5003 (`(3 − 12x²)^{3/2}
   √(asin 2x)`); r5006 (`acos(5x)^{5/2}/x`), w136 (`asin(√x)` with `(1−x)^{1/6}`), o046.
   o044 and o046: `--ref`/`--nocert` N in 14–19 s (default stops at 16 s). As a194's cause 8.
6. **Time on depth-4–5 inputs and Rubi (10).** o035, o045 (`√(9 − (x + √(x²+1) + e^{−2x−2})²)`),
   r4005 (`√(5 tan⁴ + 3 tan² + 2) tan²`, Rubi), w146, w173, w153, w158, w165, o036 (`--ref` E 13.9 s),
   r6004 (`(3 sinh² + 2)^{3/2} tanh⁵`): 16 s or "no answer at this bound".
7. **Roots over exp/log towers with poles (5, family (b)).** w190 (`y³ = x + eˣ` with `(y − x)²`
   below), w211 (`∛(x + eˣ) − 1` below; `--ref` E 19.3 s), w042 (16 s), w034 (`no answer: a root over
   x, log(x) and exp(k*x) in a denominator, outside the light class`), w038. As a194's cause 4: the
   radicand mixes `x` with the monomial.
8. **Two radicals over ℚ(x) (3, Rubi 1.1, 1.3).** r1100, r1101 (`x^{5/2}(7x² + 5)/(3x² + 2)^{9/4}`,
   `…^{7/4}` (E), 16 s/25 s: a sum of two Chebyshev binomials with radicals `√x` and
   `(3x²+2)^{1/4}`), r1300 (constants `3^{1/3}`, `2^{1/3}`, `√3`).
9. c013 `√x atan(eˣ)`: `this tower of two generators is not one of the decided shapes`.

### What the full algorithm would decide here that `rtb` does not

* *Inside a proved class; time, a gate or a front end stops it:* the 9 inputs of cause 4 (a reading
  that keeps the extra node), r1101/r1100 (one radical of order 4 after `√x = w²`: `w⁶(7w⁴ + 5)/(3w⁴ +
  2)^{9/4}`… still a radical over `ℚ(w)`, genus ≥ 1), x028/w188/x089 (square roots over `ℚ(x, eˣ)`),
  o036, o044, o046, w211 (answered by `--ref` after 14–23 s), t018 (`u = log x + 1`).
* *Outside every implemented class:* cause 1 (mixed non-Kummer curves over `eˣ`, 25), cause 2 (8),
  cause 3 (17), cause 5 (10); the depth-4–5 inputs of cause 6.
* *Outside elementary integration as posed:* none.

## Assessment against survey194

* **Closed since survey194 (four modes, sample evidence):** `P(y) = c eˣ + d` curves (a197: 0/11 →
  all of a194's, 36/36 xk-sub, 23/24 derivatives); logarithmic curves with residues read in `y` (a202:
  8/8 of a194's); fractional powers with two exponents (a196, a199: 12/13 of a194's, 20/20 here);
  genus 4–5 non-torsion (a200: 5/5 of a194's, 14/14 here in 0.1–0.6 s); curves over ℚ with a log/exp on
  top (a201: 4/4 of a194's); trig of a logarithm (a198) and the whole new trig family (j): 138/140.
* **Unchanged:** mixed non-Kummer curves over `eˣ` (now the largest cause, 25); trig of non-polynomial
  arguments beside other nodes (17 here, 14 of a194's 16 still open); several radicals over towers with
  inverse functions; roots over towers whose radicand mixes `x` with the monomial (11 of a194's 14
  still open; 5 here).
* **New finding:** the default mode reaches the answer of `--ref` on fewer inputs than before only
  where its 16 s limit cuts in (o036, o044, o046, w211, x028; n020 lost at the edge).

## Proposed vectors

`newvectors.txt` (40 inputs under a `# a208` header; `newvectors-checks.tsv`: the independent check and
the four times). All are decided alike by the four modes, under 1.5 s each on the loaded machine, none
in `tests/integrals.txt` at 7ba5ea4: 13 trig/hyperbolic of non-polynomial arguments (6 E, 7 N:
Si/Ci/Shi, sympy Risch on the `u`-integrand, a Ci perturbation); 14 `where` curves over exponentials
(10 E implicit derivatives and substitutions, 4 N: two perturbations by `x/(eˣ+1)` and `1/log x`, two
sympy-Risch N on `y² + y = eˣ`, `y⁵ + y = eˣ`, one Chebyshev N after `u = eˣ`); 2 non-Kummer curves
over `eˣ` and one over `log x` from a194's generator; a root over a tower and its erfi perturbation;
Chebyshev N; genus-4 and genus-6 cube-root torsion integrals; a genus-2 non-torsion N; `sinh^{3/2}
cosh^{−7/3}` N; a depth-3 derivative with `tan(log(…))`; a third-kind elliptic integral; a binomial N.
E labels: `F` differentiated independently of `rtb` (21, `chk/vecs208.py`, 7–20 points each, on
curves at every root `y`) or Chebyshev; N labels: classical non-elementary summand, Chebyshev, sympy
`risch_integrate` after an explicit substitution, reduction modulo primes.

## Not done

* No `sample` profiles (the Mac was shared with five building agents); "where the time goes" is read
  from the messages, not measured.
* The `--nocert` regression (n231, n234, a196's `rootExp` reading) and t098's ambiguous print are
  located to a route but not fixed (a survey: no code change).
* sympy: 222 of 684 decisive (the `where` inputs are not given to it); 6 `tj-hand` and 13 `xk-open`
  inputs have no label; 157+ printed antiderivatives (after substitutions, readings, on curves) are
  not parsed by the checker.
* `--no-limit` probes (120 s cap, two at a time, load 15; `raw/probes_nolimit.jsonl`): w006
  (`y⁴ + y = log x` derivative), w188 (`y² + y eˣ = x`), t081 (`tan(log(x²+1)/2)` products) do not end
  in 120 s; x047 (`y³ + y = 2eˣ + 1` derivative `+ 1/log x`) ends in 90.6 s with "no answer: … the
  deciders for several places (nk_decidesTR, nkInfVG) have no front end; and the trace test
  (nk_trace_nec) does not settle the question". "Does not end in 120 s" is not "does not end".
* Rubi sections 5.4–5.6, 7.4–7.6 and 8 are still filtered out by the extractor; section 0 gave no
  input after exclusion.
