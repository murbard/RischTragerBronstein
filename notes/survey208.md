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

## Follow-up a215 (2026-12-23): `where` curves in `u = y` beyond `P(y) = c eˣ`, further nodes, the reading of `log x = Q(y)` first

(Continues `notes/survey208.md`: its causes 1, 4 and 2 — "items 1, 5, 6" of a215's task. Files:
`Mixed/ExpCurve215.lean`, `CLI/EC215.lean`, three hunks of `Main.lean`. Built on the Mac mini in
`~/src/rtb-a215`, a clone of the main copy at 016003a.)

### What the causes were, and what was done

* **Cause 1, curves linear in `eˣ` over `ℚ[y]`** (`y³ + eˣ y = 1`: x016, x033, x094, x095). a208
  wrote that "`x` is not a rational function of `y` and `eˣ`, so the reading in `u = y` does not
  apply". It does: `eˣ = N(y)/M(y)` is a rational function of `y` alone, `x = log(N/M)` up to a
  constant, and the field `C(x, eˣ, y)` is `C(y, log(N(y)/M(y)))`, a logarithm over `C(y)`.
  `Uni.EC215.ecrSpec` is a197's `ecSpec` with `P/c` replaced by `N/M`: `W y′ = N M`
  (`W = N′M − N M′`), `φ = W/(N M)`, and the one new point is `M(y) ≠ 0`, from a Bézout
  certificate `αN + βM = 1` checked by `ecrOK` (`M(y) = 0` would give `N(y) = t M(y) = 0`).
* **Cause 1, `x y² + y = eˣ`** (x001, x019, x036, x044): a179's quadratic reading asked for a
  rational leading coefficient. `Uni.EC215.whereSqNM_spec` completes the square with a leading
  coefficient `c`: `(c y + c₁/2)² = c₁²/4 − c c₀`, and the field generated with `c y + c₁/2` is the
  one generated with `y` when `c ≠ 0`; `a215SqPre` takes `c = q xʲ` (`monoX_val_ne_zero`: nonzero
  since `x′ = 1`). x001, x019, x044 are then decided in 0.2–2.5 s; x036 (a double pole at `y = x`)
  and `(y² − eˣ)/((y+1)²(2xy+1))` are read but the radical deciders over `ℚ(x, eˣ)` are slow
  (the second: `--ref`/`--nocert` E after 37–51 s; x036: no end within 20 s / 60 s; default: "no
  answer within the time limit" for both).
* **Cause 4, further nodes** (w017, w197: `log x`; x041: `√(y² + 1)`; x043, x047, x049, x050,
  x052: perturbations `e^{x²}`, `1/log x`, `e^{eˣ}`). a197's reading refused every integrand not
  in `ℚ(x, eˣ, y)`; the curve front end then ran to the 16 s limit on the `1/log x` ones. The
  observation that makes the general statement cheap: every clause of `UE.Realizes` (`ρ(exp a)′ =
  a′ ρ(exp a)`, `ρ(log a)′ = a′/a`, the arctangent, the roots) is homogeneous of degree one in the
  derivation, so a realization for `d/dx` is one for `φ d/dx` (`Uni.EC215.realizes_rescale`).
  `ecrSpecN` therefore takes *any* realization `ρ` of the nodes of the read integrand for `d/dx`
  (hypothesis `UE.Realizes y ρ (e + 0·log(a))`) instead of building one for a single node: the
  proof no longer looks at the nodes at all, and the node `log(a)`, `a = N/M`, is `x` up to a
  constant because its derivative is `(N(y)/M(y))′/(N(y)/M(y)) = t′/t = 1`. The read integrands
  (`1/log(log(u³ + u − 1) − log 2)`, `exp(log(u³+u)²)`, `exp(u³ + u)`, `√(u² + 1)`) are towers
  over `ℚ(u)` that `uDecideS` and the one-radical deciders decide in 0.05–0.25 s.
* **`x` a rational function of `y`** (task item 2, second half): `A(y) + x B(y) = 0` with an
  integrand that has `eˣ` or `log x` (`exp(x)*y where y^3 + x*y = 1`: refused before, "the top
  generator of the tower is an exponential"). `Uni.EC215.xrSpecN`: `W y′ = M²`, `φ = W/M²`, the
  same proof. Without such a node the curve integrator decides already (`linDecide_spec`) and
  `a215XCurvePre` declines.
* **Cause 2, logarithmic non-Kummer curve derivatives with `x` in the denominators** (w006, w016,
  w182, w191, w201: 16 s, `--ref` 25 s). *Why they did not end:* `whereF` calls `a202NKText`,
  which runs a193's `a193NKText` (the front end `frontNKLogP`: logarithmic and polar parts at the
  poles, trace test) and takes a202's reading in `y` only when a193 *refuses*; on these inputs
  a193 neither decides nor refuses within 16 s (`--nocert`: E after 30–38 s on three of them, no
  end in 60 s on w006, w016). The reading in `y` (`x = exp(Q(y))`: the integrand becomes a
  rational function of `u` and `exp(Q(u))`) decides every one of them in 0.04–0.11 s (measured on
  the main binary with the read integrand typed by hand, then through the new hook). `Main.answer`
  now runs `a202LogSwapText` first, for at most 3 s in its own thread; `--no-limit` keeps the
  former order. Not found: why `frontNKLogP` is slow there (no profile taken; the Mac was running
  benchmarks).

### Before/after, four modes (answer and seconds; `–` no answer or refusal, `T` cut at 20 s, 60 s for `--nocert`)

Main binary at 016003a against the clone's; the Mac was running two benchmarks during both runs
(load 9–10), so the times are upper bounds. `vE…`, `vS…`, `q…` are inputs written for this work.

| id | input | before: default / `--total` / `--ref` / `--nocert` (answer, s) | after |
|---|---|---|---|
| w003 | `(y*exp(x) + 1)/(x*(3*y^2 - exp(x))) - y/x^2 where y^3 - y*exp(x) = x` | – 0.2 / – 0.1 / – 0.1 / – 0.1 | – 0.0 / – 0.1 / – 0.1 / – 0.1 |
| w010 | `-x*(x + 2)*exp(x)/(y*(y + 1)^2*(3*y + 2)) where y^3 + y^2 = x^2*exp(x)` | – 0.1 / – 0.1 / – 0.1 / – 0.1 | – 0.1 / – 0.1 / – 0.1 / – 0.1 |
| w188 | `-(-y*exp(x) + 1)/((y + 1)^2*(2*y + exp(x))) where y^2 + y*exp(x) = x` | – 16.4 / – 16.3 / T 20.0 / E 41.1 | – 16.4 / – 16.3 / T 20.0 / E 42.9 |
| x001 | `(x*(-y^2 + exp(x)) + y*(2*x*y + 1))/(2*x*y + 1) where x*y^2 + y = exp(x)` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.5 / E 0.5 / E 0.2 / E 0.2 |
| x002 | `((-x - 1)*(exp(x) + 1) + (y - 1)*(3*y^2 + 1))/((y - 1)^2*(3*y^2 + 1)) where y^3 + y = x + exp(x)` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | – 0.0 / – 0.1 / – 0.0 / – 0.0 |
| x016 | `-y*exp(x)/(3*y^2 + exp(x)) where y^3 + y*exp(x) = 1` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.0 / E 0.0 |
| x019 | `-y^2/(x + 1)^2 + 2*y*(-y^2 + exp(x))/((x + 1)*(2*x*y + 1)) where x*y^2 + y = exp(x)` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 2.2 / E 2.5 / E 0.9 / E 0.9 |
| x028 | `(-y + exp(x))*(2*y + 1)/((x + 2*y)*(y^2 + y + 1)) where x*y + y^2 = exp(x)` | E 15.6 / E 15.4 / E 15.2 / E 15.0 | – 16.3 / – 16.3 / E 16.7 / E 16.8 |
| x033 | `-y*(-(x + y)/(y - 1)^2 + 1/(y - 1))*exp(x)/(3*y^2 + exp(x)) + 1/(y - 1) where y^3 + y*exp(x) = 1` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| x036 | `-(-y^2 + exp(x))/((-x + y)^2*(2*x*y + 1)) + (-x + y)^(-2) where x*y^2 + y = exp(x)` | – 0.0 / – 0.0 / – 0.1 / – 0.1 | T 20.0 / T 20.0 / T 20.0 / T 60.0 |
| x044 | `(x*(-y^2 + exp(x)) + y*(2*x*y + 1))/(2*x*y + 1) + 1/log(x) where x*y^2 + y = exp(x)` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | N 1.1 / N 1.2 / N 0.3 / N 0.2 |
| x089 | `1/(y + 1) where y^2 + y*exp(x) = x` | – 0.3 / – 0.3 / – 0.1 / – 0.1 | – 0.3 / – 0.3 / – 0.2 / – 0.1 |
| x094 | `y where y^3 + exp(x)*y = 1` | – 0.1 / – 0.1 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| x095 | `exp(x)/(3*y^2 + exp(x)) where y^3 + exp(x)*y = 1` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.1 / E 0.0 |
| vE01 | `-y*(x*exp(x) - 3*y - 2*exp(x))/(3*y + 2*exp(x)) where y^3 + y^2*exp(x) = 2` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| vE02 | `-y*exp(x)/((y + 1)^2*(3*y + 2*exp(x))) where y^3 + y^2*exp(x) = 2` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.0 / E 0.0 |
| vE03 | `-exp(x)/(4*y^3 + exp(x)) where y^4 + y*exp(x) = 3` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.0 / E 0.0 |
| vE04 | `(3*y^4 + 2*y^3*exp(x) + y^2*exp(x) + exp(x))/(y^3*(3*y + 2*exp(x))) where y^3 + (y^2 + 1)*exp(x) = 1` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.1 / E 0.0 |
| vE05 | `-2*y^2*(y - 4)*exp(x)/((y - 2)^2*(3*y^2 + 2*exp(x))) where y^3 + 2*y*exp(x) = 1` | – 0.1 / – 0.1 / – 0.1 / – 0.1 | E 0.1 / E 0.1 / E 0.0 / E 0.0 |
| vE06 | `(x*y^2 + 2*x*exp(x) + y)/(2*x*y + 1) where x*y^2 + y = 2*exp(x)` | – 0.1 / – 0.0 / – 0.0 / – 0.0 | E 0.5 / E 0.5 / E 0.2 / E 0.2 |
| vE07 | `(y^2 - exp(x))/((y + 1)^2*(2*x*y + 1)) where x*y^2 + y = exp(x)` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | – 19.8 / – 20.0 / T 20.0 / E 45.2 |
| vE08 | `-(2*x*y^2 - exp(x))/(2*x^2*y - 1) where x^2*y^2 - y = exp(x)` | – 0.1 / – 0.1 / – 0.0 / – 0.0 | E 0.7 / E 0.8 / E 0.3 / E 0.3 |
| vE09 | `(3*x*y^2 - x*exp(x) + 2*y)/(2*y^2*(x*y + 1)) where x*y^2 + 2*y = exp(x) + 1` | – 0.0 / – 0.0 / – 0.1 / – 0.1 | E 6.3 / E 6.2 / E 3.8 / E 3.5 |
| vS01 | `x*y where y^3 + exp(x)*y = 1` | – 0.0 / – 0.0 / – 0.0 / – 0.1 | N 0.1 / N 0.1 / N 0.1 / N 0.1 |
| vS02 | `x/y where y^3 + exp(x)*y = 1` | – 0.1 / – 0.1 / – 0.1 / – 0.0 | N 0.1 / N 0.1 / N 0.1 / N 0.1 |
| vS03 | `x*y where y^3 + exp(x)*y^2 = 2` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | N 0.1 / N 0.1 / N 0.1 / N 0.1 |
| vS04 | `y where y^3 + exp(x)*y^2 = 2` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| vS05 | `x where y^4 + exp(x)*y = 3` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.2 / E 0.1 / E 0.1 |
| vS06 | `x/(y + 1) where y^3 + exp(x)*(y^2 + 1) = 1` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | N 0.2 / N 0.2 / N 0.1 / N 0.2 |
| vS07 | `y^2*exp(x) where y^3 + exp(x)*y = 1` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| vS08 | `1/(x + y) where y^3 + 2*exp(x)*y = 1` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | N 0.1 / N 0.1 / N 0.1 / N 0.1 |
| q01 | `exp(x)*y where y^3 + x*y = 1` | – 0.1 / – 0.1 / – 0.0 / – 0.0 | N 0.1 / N 0.1 / N 0.1 / N 0.1 |
| q02 | `y where y^3 + x*y = 1` | E 0.0 / E 0.0 / E 0.0 / E 0.0 | E 0.0 / E 0.1 / E 0.1 / E 0.1 |
| w017 | `(-x*exp(x)*log(x) + y*(5*y^4 + 1))/(x*y^2*(5*y^4 + 1)) where y^5 + y = exp(x)` | – 6.0 / – 5.9 / – 5.6 / – 5.9 | E 0.2 / E 0.2 / E 0.1 / E 0.1 |
| w197 | `(x*exp(x)*log(x) + 3*y*(y^2 - 1))/(3*x*(y^2 - 1)) where y^3 - 3*y = exp(x)` | – 2.1 / – 2.1 / – 2.0 / – 2.0 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| x041 | `y*exp(x)/(sqrt(y^2 + 1)*(3*y^2 - 3)) where y^3 - 3*y = exp(x)` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| x043 | `(3*y^2 - 3*exp(x) + 2)/((-x + y)^2*(3*y^2 + 2)) + exp(x^2) where y^3 + 2*y = 3*exp(x)` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | N 0.2 / N 0.2 / N 0.2 / N 0.2 |
| x047 | `-4*y*exp(x)/((y^2 + 1)^2*(3*y^2 + 1)) + 1/log(x) where y^3 + y = 2*exp(x) + 1` | – 16.1 / – 16.1 / T 20.0 / T 60.0 | N 0.3 / N 0.3 / N 0.3 / N 0.3 |
| x049 | `(-y/(y + 2)^2 + 1/(y + 2))*exp(x)/(3*y^2 - 3) + 1/log(x) where y^3 - 3*y = exp(x)` | – 16.1 / – 16.1 / T 20.0 / T 60.0 | N 0.4 / N 0.3 / N 0.2 / N 0.3 |
| x050 | `exp(x)/((y^2 + 1)*(3*y^2 + 1)) + exp(exp(x)) where y^3 + y = exp(x)` | – 0.1 / – 0.1 / – 0.1 / – 0.1 | N 0.1 / N 0.1 / N 0.1 / N 0.1 |
| x052 | `-exp(x)/((y + 1)^2*(5*y^4 + 1)) + 1/log(x) where y^5 + y = exp(x)` | – 16.1 / – 16.1 / T 20.0 / T 60.0 | N 0.2 / N 0.2 / N 0.2 / N 0.2 |
| w006 | `(-x + y)^(-2) - 1/(x*(-x + y)^2*(4*y^3 + 1)) where y^4 + y = log(x)` | – 16.1 / – 16.1 / T 20.0 / T 60.0 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| w016 | `(x*(3*y^2 + 1) + 1)/(x*(x + y)*(3*y^2 + 1)) where y^3 + y = log(x)` | – 16.1 / – 16.1 / T 20.0 / T 60.0 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| w182 | `(2*y + 1)/(x*(4*y^3 + 1)*(y^2 + y + 1)) where y^4 + y = log(x)` | – 16.1 / – 16.1 / T 20.0 / E 31.3 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| w191 | `(y + 1)^(-2) - 2/((y + 1)^3*(3*y^2 + 1)) where y^3 + y = log(x)` | – 16.1 / – 16.1 / T 20.0 / E 30.1 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| w201 | `((y + 1)*(4*y^3 + 1) - 2)/((y + 1)^3*(4*y^3 + 1)) where y^4 + y = log(x)` | – 16.0 / – 16.1 / T 20.0 / E 37.7 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| w196 | `-2*y*(-y^2 + 1/x)/((y^2 + 1)^2*(2*x*y + 3*y^2)) where x*y^2 + y^3 = log(x)` | – 16.1 / – 16.0 / T 20.0 / T 60.0 | – 16.1 / – 16.1 / T 20.0 / T 60.0 |
| q03 | `exp(x)/y where y^3 + x*y = 1` | – 0.0 / – 0.0 / – 0.0 / – 0.0 | N 0.1 / N 0.1 / N 0.1 / N 0.1 |
| q04 | `log(x)*y where y^3 + x*y^2 = 2` | – 0.4 / – 0.5 / – 0.4 / – 0.4 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| q05 | `exp(x)*(y^3+2)/y^3 where y^3 + x*y^2 = 2` | – 0.1 / – 0.0 / – 0.0 / – 0.0 | N 0.1 / N 0.1 / N 0.1 / N 0.1 |
| q06 | `exp(-x^2) + y where y^3 + y = exp(x)` | – 0.1 / – 0.1 / – 0.1 / – 0.0 | N 0.1 / N 0.1 / N 0.1 / N 0.1 |
| q07 | `log(x)/x where y^3 + y = exp(x)` | – 1.1 / – 1.0 / – 1.0 / – 1.0 | E 0.1 / E 0.1 / E 0.1 / E 0.1 |
| q08 | `1/(x*log(x)) + y where y^5 + y = exp(x)` | – 7.2 / – 7.7 / – 7.4 / – 7.0 | E 0.2 / E 0.3 / E 0.2 / E 0.2 |

Of survey208's 28 inputs here, decided by default/`--total`/`--ref`/`--nocert`: 1/1/1/5 before, 20/20/21/22 after; 20 newly decided in all four modes (max 2.5 s). Of all 53 inputs: decided in all four modes 2 before, 44 after (x028 lost the default answer in this run by time alone: 15.6 s before, 16.3 s after, the 16 s limit; route unchanged).

### Vectors

`newvectors.txt` (42 inputs under `# a215`; `newvectors-checks.tsv`, written by `chk/check215.py`):
17 on curves `A(y) + eˣ B(y) = 0` (12 E, 5 N), 5 on quadratics with leading `x`, `x²` (4 E, 1 N),
11 with further nodes on `P(y) = c eˣ + d` (5 E, 6 N), 5 derivatives on `log x = Q(y)` (E), 4 on
`A(y) + x B(y) = 0` with `eˣ`, `log x` (1 E, 3 N). Two independent checks: **G** — a stated
antiderivative `G(x, y)` differentiated along every root `y` of the curve at four points (two
complex), by Newton continuation and a central difference at 40 digits (22 of the 27 E vectors);
**U** — sympy's own change of variable to `u = y`, computed from the curve by `solve`, and
`risch_integrate` on the `u`-integrand (35 vectors: 13 of the 15 N vectors and 22 E vectors,
among them the five without G). The two N vectors without a sympy decision are perturbations
(x044: `d/dx(x y) + 1/log x` on `x y² + y = eˣ`; x043: `d/dx(1/(y − x)) + e^{x²}`, on which
sympy's `risch_integrate` raises `NotImplementedError`): the added term lies in `ℚ(x, eˣ, log x)`
resp. `ℚ(x, e^{x²})` and is not elementary there, and an elementary integral over the algebraic
extension would give one below by the trace (a208's argument for its `xk-pert` family). No check
disagrees with a label or with `rtb`.

### Not done, and why

* **`y³ + y = x + eˣ`** (x002, x020, x037, x091): neither `x` nor `eˣ` is a rational function of
  `y`; the field is `ℚ(x, y)` with `y′ = (1 + y³ + y − x)/(3y² + 1)`, not a monomial extension in
  either order. Needs the mixed algebraic case over the exponential level (integral basis and
  Hermite reduction over `ℚ(x)(eˣ)`), as a208 said. Likewise `y³ − y eˣ = x`, `y³ + y² = x² eˣ`
  (linear in `eˣ` but with `x` in the coefficients: left to a210 by the task).
* **Square roots over `ℚ(x, eˣ)` with poles in `y`**: `y² + y eˣ = x` (w188: default no answer at
  16 s, `--nocert` E in 41 s; x089 `1/(y+1)`: "no answer at this bound" in 0.3 s), `x y + y² = eˣ`
  (x028: E in 15–17 s, at the edge of the default limit, before and after), x036 and
  `(y² − eˣ)/((y+1)²(2xy+1))` on `x y² + y = eˣ` (read by `a215SqPre`; default "no answer within
  the time limit" — printed after 31 s under load —; the second answers E with `--ref` after
  51 s, x036 does not end within 60 s with `--nocert`). The reading is proved;
  the time is in the radical deciders over an exponential (not profiled). These two inputs went
  from an immediate refusal to a slow non-answer in the default mode: the price of the reading.
  No budget was added for `--ref`/`--nocert` (a202's `RTB_MSR` gate covers one root over a tower
  of *two* exponentials/logarithms only).
* **`x y² + y³ = log x`** (w196) and **`y³ + y log x = x`**: `x` in the coefficients of a
  logarithmic curve; neither a202's reading nor an analogue of `xrSpecN` applies.
* **Curves `A(y) + log(x) B(y) = 0` with `B` not constant**, and further nodes (`eˣ`) on a202's
  `log x = Q(y)`: the same argument as `ecrSpecN` gives them (`x = exp(N(y)/M(y))`,
  `realizes_rescale`), no survey input asked for it; not written.
* **Why a193's front end does not end on w006…w201**: not profiled; the hook only tries the
  reading first.
* `a215SqPre` takes leading coefficients `q xʲ` only (nonvanishing proved from `x′ = 1`); a
  general leading coefficient `c(x, eˣ)` needs `c ≠ 0` in the model, which `whereSqNM_spec` has as
  a hypothesis (`hc0`) but the command line cannot discharge without a transcendence statement
  for the tower.
* In the answer the constant denominator of `N/M` is printed as `/((1))` when `M = 1` (a197's
  class with further nodes): cosmetic.

## a214: the regressions and the print fault of survey208 (continues `notes/survey208.md`, sections "Rerun of survey174's 455 inputs" and "No wrong antiderivative either, but one ambiguous print")

Built on the Mac mini clone `~/src/rtb-a214` of the main copy at 016003a (= fdda48d for the tool);
no Lean theorem added. Changes: `Main.lean` (`answer`), `CLI/Parse.lean` (`a214RenameId`, `a214InU`,
used by `rootTrigDecide`).

* **n231/n234 in `--nocert`.** Cause as survey208 located it: `a196Pre` rewrites `root(exp u, n)` to
  `exp(u/n)` before every mode; the read form of `√(exp(atan(log(x²+1))))` is in the class of no
  route that `--nocert` may use (`rtDecidePR` needs the proposal of `towerProp`), the typed form is
  decided by `rtDecideE` with the library's candidates (`RTS.cands`). Fix in `answer`: the input and
  the notes before `a196Pre`/`a206Pre` are kept (`sU`, `preU`); with `--ref`/`--nocert`, when the
  lines of the read input contain "outside the class" and `s != sU`, the reference function runs on
  `sU` (`withLimitA msR`, 15 s; `--no-limit`: no limit) and its answer replaces the refusal only
  when it is a decision; a note line says the later readings were not used (worded "beyond the
  class": the benchmark's old classifier looks for "outside the class"). Sound for the same reason
  the tool was before a196: the printed decision is the reference decision for `sU`, under the
  reading notes up to `sU`. The read form typed directly (`x*exp(atan(log(x**2+1))/2)/…`, survey208
  p05) is still outside `--nocert`: there is nothing to fall back on.
* **t098.** `rootTrigDecide` prints the lines of `trigAnti`/`expTrigAnti`/`towerAnti` for the
  integrand in `u` by replacing `x` with `u` and the header with `(in u)`; `trigAnti`'s header
  `with u = tan(x/2)` was lost and its `u` clashed. Only `trigAnti` names a variable `u`
  (`towerAnti` prints `tan(…/2)` through its atom names, `expTrigAnti` has no half-angle atom in its
  text), so `a214InU` tests the header for `with u = `, renames the identifier `u` to `w`
  (`a214RenameId`: not beside a letter, digit or `_`, so `sum` is untouched) before `x ↦ u`, and
  prints `(in u, with w = tan(u/2))`.
* **n020** (default E at the 16 s limit). `--no-limit`, `--ref --no-limit`, `--total --no-limit`,
  `--quick` do not end in 150 s: only `towerText` answers. `RTB_MSK=0` does not change the time, so
  the 3 s of a196's `kumF` are not the cause (it returns at once here); an experiment starting
  `towerText` beside `kumF` gained nothing and was removed. A stack sample (`sample`, seconds 4–12)
  has the whole `towerText` thread in `GenAnti.gCheck` (79% in the check itself, 21% in
  `GAnti.dcode`), nested `GPoly.mul`/`GPoly.add` over ℚ. Idle machine: 14.3–15.6 s (main), 14.4–15.6 s
  (clone); one run in four of the main binary stopped at 16.2 s. Recovering it needs a faster exact
  check (a `csimp` form of the `GPoly` arithmetic or a modular pre-check), not a route change.
* **n233** (`--ref`/`--nocert`). Not a regression of route: N in 22.6 s / 21.7 s on the main binary
  and 21.2 s / 21.1 s on the clone, idle machine (21 s at bbbcca3; the survey's T was the 25 s cap
  under load 16–17). Stack sample (12 s): the time is `refTextE` entered about ten times, 1.0–1.7 s
  each, from the readings of the chain (`a179ReadText`, `a179SplitText`, `a162PowText`,
  `a147SqText`, `termwiseRef`), each running the proposal search of `Uni.AP`
  (`Mixed/UnifiedAntiProp.lean`, Gaussian elimination) on the same part. A memo of that search
  across the readings would bring it to a few seconds; not attempted.

<!-- continues notes/survey208.md (after the sections of a214–a216); the profiling recipe also
     belongs with notes/explog-speed-notes.md -->

## a217 (2026-12-24): response time of non-answers and of the routes added in round 8

### What was wrong
Round 8 added readings and routes in three shapes, each of which can turn an instant refusal
into a long non-answer:

1. **A reading replaces the input** (a215 `a215SqPre`, `a215XCurvePre`; a216 `a216MonoPre`). When
   the deciders do not end on the read input, the input pays their clocks (16 s; 30–60 s with
   `--ref`), although it was refused at once as typed (`… where x*y^2 + y = exp(x)` with a pole
   in `y`; `sqrt(x)*(x + 1)^(1/3)*(x + 2)^(1/6)/(x*(x + 1))`).
2. **A route under a clock before the others** (a212, 4 s) or **after the others** (a211, 10 s;
   a205, 12 s): every refusal of a gated input comes that much later, and an input that the late
   route decides at once waits for the clocks of everything before it.
3. **A route without a clock inside a clocked block** (a210's three routes inside `whereF`): an
   undecided input uses the whole 15–16 s.

### What was done (all in `Main.lean`, `answer`)
* `raceRead ms limit A B (ms0)`: `A` and `B` in two threads; the first decision is the answer;
  `A` ended without a decision → `B`; `B` ended without a decision → `A` is awaited until `ms`
  after the start, then `B`'s refusal. With `ms0 > 0` a decision of `A` is taken only from `ms0`
  on while `B` runs, and `B`'s decision is preferred (`A` a bare decision, `B` the full answer).
  `--no-limit`: `A`, then `B`.
* `answer` = `a217Read1` (a179/a197/a215 readings; pure) → `answerRest` (`a217Read2`: a163, a179,
  a196, a206; then a216) → `answerCore` (a211 beside) → `answerCore1` (a212 beside) →
  `answerCore0` (the former body). The races:
  - a215 Sq/XCurve reading vs the input as typed, `RTB_MS215` (5000 `--ref`/`--nocert`, 8000
    otherwise: `vE09`-type inputs need 3 s resp. 5.7 s);
  - a216 reading vs the input before it, `RTB_MS216` 6000; the refusal of the reading when the
    input as typed has not ended by then (`aEnds`; `sqrt(x + 1)*(x - 1)^(1/3)/(x^2 + 1)` with
    `--ref`: the input as typed runs over 70 s). The 1 s probe of a216 is gone under the limit
    (kept for `--no-limit`): it cost up to 1 s before every reading — outside the clock that
    `--time` printed — and where it decided, the input alone did not always end in the modes
    other than `--nocert` (`x^(3/5)*(x - 1)^(2/5)/(x + 1)`: no answer in 16 s, over 70 s with
    `--ref`; now 0.2 s / 0.01 s). The read input takes a certified "elementary" as with
    `RTB_EARLYE=1` (default) and from 1 s (`--total`): no antiderivative is to come on these,
    and the r1101 vectors sat at 1 + 4 s for nothing;
  - a212 (`m212 = 1`: that route alone) vs the rest (`m212 = 2`), `RTB_MS212` 4000;
  - a211 (`a211Text`, started after 0.1 s) vs the rest, `RTB_MSX` 5000, `ms0 = RTB_MSE` (1000
    with `--ref`/`--nocert`).
* a210: `whereF` marks an undecided non-Kummer answer (`a210?`); the three routes then run under
  `RTB_MS210` (7000). Decided inputs of a210 need ≤ 1.9 s (vectors), 6 s (`x` in a coefficient).

### What the a211 route turned out to decide
Run beside the readings, `a211Text` decides the survey208 inputs that a215 left open on
quadratic curves over `eˣ` — they are exact derivatives of a factor of the integrand:
`x036` (`F = 1/(y − x)`), `vE07` (`1/(y + 1)`), `w188` (`1/(y + 1)` on `y² + y eˣ = x`), `x028`
(`log(y² + y + 1)` on `x y + y² = eˣ`), and n020 (`(x + √(x + log x))/(eˣ + 1)` differentiated)
in 20 ms of computation. All five are vectors now (1.0 s with `--ref`/`--nocert`, 4.0 s
otherwise: the wait `RTB_MSE` for an antiderivative from the other routes).

### Recomputation found by sampling (macOS `sample`, summarised by `sampsum.py`)
Recipe: `rtb … &; sample $pid 10 -file out`; inclusive counts per `lp_RischTragerBronstein_*`
symbol. Findings on the slowest vectors of `tests/baseline*.txt`:

| vector | where the time is | action |
|---|---|---|
| `1/((x²−2x+3)^(21/2)(2x²+x+1)^10)`, `1/((3−2x)^(21/2)(…)^10)` | 4.3 of 5.8 s in two failing candidate searches: `PS.polePts → CPoly.ratRootsF` (every divisor of `3²¹`, `2³¹` evaluated on the expanded denominator), `HL.placesOf → Kron.factorQ` on the expanded power | `Mixed/PoleGate217.lean`: squarefree part first. `--ref` 4.8 → 0.9 s, 4.1 → 0.5 s |
| n233-type refusals (a root among ≤ 8 nodes, end of the chain) | `a143Text`: `AP.propOf` run by `apRun`, again by `apRunC`, again by `apDepRun`/`apDepRunC` | `Mixed/AntiPropShare217.lean`: thunks shared. n233 `--ref` 21.6 → 15.1 s. A memo across readings does not apply: the ten calls of `a143Text` on n233 are on nine different expressions |
| `root(2x^6+1, 6)`, `x*y/(y + x) where y**3 = …` | `kumCertsT`: every candidate certificate recompiles the integrand (`KumCert.run → kumRaw → comp0`, 45–80 % of the samples) | **not done**: `KumCert.run` and its soundness proofs take the tree, not its code |
| `sqrt(exp(5x)−exp(3x)+log²x)/(…)`, `exp(x)/(exp(3x)+sin x)`, `log(x) tan³(x²+x)`, … | `GPoly.mul/add/divModAux` under `pellDSearch`, `residueCheck`, `hermiteLoop` (generic coefficient arithmetic through `COps`) | none: computation, not recomputation (see explog-speed-notes) |
| a209's level-2 input | `a193NKText` (`frontNKLogP`, `redL`) then `P209.finResFind` on the same reduction | **not done** (a193's interface) |
| default-mode answers at 4.0–5.x s | the wait `RTB_MSE` for an antiderivative after a certified "elementary" | policy, unchanged |

### Left
* The budgets are clocks: under load an input near a budget loses its answer (`o036` needs
  2.5 s of the 5 s of `RTB_MSX`; a210's `x`-in-a-coefficient case 6 of 7 s).
* `w196` (`x y² + y³ = log x`), `w190`, `w192`, r1100: 15–17 s non-answers as before round 8.
* The late route a205 (`RTB_MSA`, 12 s) still runs after the others.

## Follow-up a223 (2026-12-24): `where` curves of degree one in `eˣ` or `log x` (`y³ + y = x + eˣ` and relatives)

(Continues `notes/survey208.md`, after the a215 section: the curves a215's report lists as not
decided. Files: `Mixed/ExactLin223.lean`, `Mixed/ExactRead223.lean`, `Mixed/ExProp223.lean`,
`CLI/EC223.lean`, hunks of `Main.lean`. Built and measured on the Hyperstack VM in
`~/src/rtb-a223`, sources of faf1f18; VM times, about 2.5–3 times the Mac's.)

### What was in the way, and the observation

a215 read `A(y) + eˣ B(y) = 0` in `u = y` (`eˣ` a rational function of `y` alone). On
`y³ + y = x + eˣ`, `y³ − y eˣ = x`, `x y² + y³ = log x` neither `x` nor the node is a rational
function of `y`, and the curve front ends (a193, a202, a210) need a monic curve, a logarithm on
top, a single place at infinity or above `t = 0`; their identity check works modulo the curve
with coefficients in `K(t)` (`nkSubC`, `invModU`, `zeroModR`): 35 s on
`−(eˣ + 1)/((y + 1)²(3y² + 1)) where y³ + y = x + eˣ` for the antiderivative `1/(y + 1)`,
nearly all of it in reductions of fractions of `K(t)` (perf: `redFrac`, `egcd`).

All these curves are of **degree one in the top generator** `t`: `A₀(y) + t A₁(y) = 0` with
`A₀, A₁ ∈ K[Y]`, `K` the tower below `t` (`K = ℚ(x)` here). If `A₀`, `A₁` are coprime, a root
`θ` is transcendental over `K` (else `t = −A₀(θ)/A₁(θ)` would be algebraic over `K`), the field
`K(t, θ)` is `K(θ)`, a rational function field, and the derivation is
`θ′ = Gn(θ)/Gd(θ)`, `Gd = A₀_Y A₁ − A₁_Y A₀`,
`Gn = −(A₀^δ A₁ − A₁^δ A₀ + w₀ A₁² − w₁ A₀ A₁)` for `t′ = w₀ + w₁ t`. So an identity
`f = h + ∑ c U′/U + ∑ (Wn/Wd)′` between elements written as fractions of polynomials in `y`
(with `t` in the coefficients, of degree at most one, replaced by `−A₀/A₁`) holds as soon as
the difference, computed as a formal fraction of `K[Y]`, has numerator the zero polynomial and
a nonzero denominator. That is the whole check (`L223.linRes`, `linChk`; `exLin` in a tower):
polynomial arithmetic in `K[Y]`, one `egcd` for the Bezout identity, no inverse modulo the
curve, no place condition, any kind of top level, any leading coefficient (also one containing
`t`: `y² log x + y = x`). The same identity as above: 55 ms.

Proved (`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`):

* `Curves.MT.L223.hyp_of_chk`, `L223.lin_eq` — in a differential field with `t′ = w₀ + w₁ t`,
  `θ` a root of `A₀ + t A₁`, `linChk = true`:
  `Nu(θ)/De(θ) = Hn(θ)/Hd(θ) + ∑ c U′/U + ∑ (Wn/Wd)′`.
* `MTower.lin_eq`, `MTower.lin_eq0` — the same in a realization of a tower, the coefficients
  given as `LC` lists (`evθ`, `logsV`, `dersV`), for every `θ` with `∑ evP(Pᵢ) θⁱ = 0`.
* `Front.frontEx_valid`, `frontEx_sound`, `frontExLine_valid`, `frontExLine_sound` — on
  expressions: `frontEx cs es ds logs ders = true` ⇒ for every realization of the tower of the
  input and every root `y` of `∑ cᵢ yⁱ`, the integrand is the derivative of
  `∑ c log U + ∑ Wn/Wd` (and has an elementary integral).
* `Front.frontTr_sound`, `frontTrLine_sound` — the trace test (`nkTrace_sound`, a193) read on
  expressions without the condition "the top level is a logarithm".
* `Front.frontExTr_sound`, `frontExTrLine_sound` — `f = h + (exact)` by `exLin` and the trace
  test on `h` ⇒ not elementary.

### Routes (`CLI/EC223.lean`, `Main.answer`)

1. `a223ExactText` — first of all, every mode, for an input with one ` where `, a polynomial
   equation of degree ≥ 2 in `y`, one node, degree ≤ 1 in the node, an integrand rational in
   `y`. Unverified `P223.propose` (linear algebra over `ℚ` in `ℚ(x, y)`; rational part alone
   first, then with logarithms of the factors as typed) and the check by `frontEx`. Answers
   "elementary" with the antiderivative, or nothing. Budget: own thread, 3 s (`RTB_MS223`);
   measured 0.1–0.2 s when it answers, 0.05–0.15 s when it has no proposal. `--nocert` uses it
   too (a proposal through a proved checker).
2. `a223SplitText` — first in `whereF`: the terms with `y` are an exact derivative on the
   curve (`propose`), the terms without `y` are `h`; `frontExTr` (monic curve, `nkShape`: a
   single place at infinity) decides "not elementary". Nothing when there is no term without
   `y`.
3. `a223TraceText` — when a202/a193/a210 gave no decision: `frontTr`, gate: a denominator of
   degree ≤ 3 in `y` (measured on the VM: degree 2 ≈ 1 s, 3 ≈ 2 s, 4 ≈ 6 s — hence the gate),
   one exponential.
4. `a223KumText` — the input was read as a radical by a179/a215 and every route refused: the
   verified `Uni.uDecideKumX` (a182's gate `kumGate` asks for two nodes; a radicand over `x`
   and one exponential did not pass it). Own thread, 3 s.

For 2 and 3 a leading coefficient that is a nonzero rational function of `x` is divided out;
the answer line says that this step is outside the verified statement (which is about the
roots of the monic equation). Route 1 needs no such step.

### survey208's undecided `where` inputs, rerun (43 inputs, 45 s cap, VM)

| id | expected | before: default / --total / --ref / --nocert | after: default / --total / --ref / --nocert | input |
|---|---|---|---|---|
| w003 | E | U 0.7 / U 0.8 / U 0.8 / U 0.7 | E 0.2 / E 0.1 / E 0.1 / E 0.2 | `(y*exp(x) + 1)/(x*(3*y**2 - exp(x))) - y/x**2 where y**3 - y*exp(x) = x` |
| w006 | E | E 0.1 / E 0.1 / E 0.1 / E 0.1 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `(-x + y)**(-2) - 1/(x*(-x + y)**2*(4*y**3 + 1)) where y**4 + y = log(x)` |
| w010 | E | E 1.8 / E 1.7 / E 1.7 / E 1.7 | E 0.1 / E 0.1 / E 0.1 / E 0.2 | `-x*(x + 2)*exp(x)/(y*(y + 1)**2*(3*y + 2)) where y**3 + y**2 = x**2*exp(x)` |
| w015 | E | E 4.6 / E 4.6 / E 4.9 / E 4.7 | E 0.1 / E 0.1 / E 0.2 / E 0.1 | `(1 - y/x)/(3*y**2 + log(x)) where y**3 + y*log(x) = x` |
| w016 | E | E 0.3 / E 0.3 / E 0.3 / E 0.3 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `(x*(3*y**2 + 1) + 1)/(x*(x + y)*(3*y**2 + 1)) where y**3 + y = log(x)` |
| w017 | E | E 0.3 / E 0.3 / E 0.3 / E 0.3 | E 0.3 / E 0.3 / E 0.3 / E 0.3 | `(-x*exp(x)*log(x) + y*(5*y**4 + 1))/(x*y**2*(5*y**4 + 1)) where y**5 + y = exp(x)` |
| w022 | E | U 9.8 / U 10.3 / U 9.9 / U 10.1 | U 11.5 / U 11.3 / U 11.4 / U 11.5 | `(x*(y*exp(x) + 1)*log(x) + y*(3*y**2 - exp(x)))/(x*(3*y**2 - exp(x))) where y**3 - y*exp(x) = x` |
| w182 | E | E 0.2 / E 0.2 / E 0.2 / E 0.2 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `(2*y + 1)/(x*(4*y**3 + 1)*(y**2 + y + 1)) where y**4 + y = log(x)` |
| w184 | E | U 0.5 / U 0.5 / U 0.6 / U 0.5 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `(x**2*(x + 2)*exp(x) - y**2*(3*y + 2))/(x**2*y*(3*y + 2)) where y**3 + y**2 = x**2*exp(x)` |
| w187 | E | E 2.3 / E 2.3 / E 2.4 / E 2.2 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `2*(y*exp(x) + 1)/((y + 2)**2*(3*y**2 - exp(x))) where y**3 - y*exp(x) = x` |
| w188 | E | E 16.8 / E 16.8 / T 45.0 / T 45.0 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `-(-y*exp(x) + 1)/((y + 1)**2*(2*y + exp(x))) where y**2 + y*exp(x) = x` |
| w190 | E | U 16.1 / U 16.2 / T 45.0 / T 45.0 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `(3*y**2 - exp(x) - 1)/(3*y**2*(-x + y)**2) where y**3 = x + exp(x)` |
| w191 | E | E 0.1 / E 0.1 / E 0.1 / E 0.1 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `(y + 1)**(-2) - 2/((y + 1)**3*(3*y**2 + 1)) where y**3 + y = log(x)` |
| w192 | E | E 5.4 / E 5.5 / E 5.5 / E 5.5 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `2*y*(x - y)/(x*(3*y**2 + log(x))) where y**3 + y*log(x) = x` |
| w196 | E | U 16.1 / U 16.1 / U 15.1 / U 15.1 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `-2*y*(-y**2 + 1/x)/((y**2 + 1)**2*(2*x*y + 3*y**2)) where x*y**2 + y**3 = log(x)` |
| w197 | E | E 0.3 / E 0.3 / E 0.3 / E 0.3 | E 0.3 / E 0.3 / E 0.3 / E 0.3 | `(x*exp(x)*log(x) + 3*y*(y**2 - 1))/(3*x*(y**2 - 1)) where y**3 - 3*y = exp(x)` |
| w201 | E | E 0.1 / E 0.2 / E 0.1 / E 0.2 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `((y + 1)*(4*y**3 + 1) - 2)/((y + 1)**3*(4*y**3 + 1)) where y**4 + y = log(x)` |
| x001 | E | E 1.4 / E 1.4 / E 0.6 / E 0.6 | E 0.1 / E 0.1 / E 0.1 / E 0.1 | `(x*(-y**2 + exp(x)) + y*(2*x*y + 1))/(2*x*y + 1) where x*y**2 + y = exp(x)` |
| x002 | E | U 1.4 / U 1.4 / U 1.4 / U 1.4 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `((-x - 1)*(exp(x) + 1) + (y - 1)*(3*y**2 + 1))/((y - 1)**2*(3*y**2 + 1)) where y**3 + y = x + exp(x)` |
| x013 | E | E 2.6 / E 2.7 / E 2.8 / E 2.8 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `x*(x + 2)*(-2*y - 1)*exp(x)/(y**3*(y + 1)**2*(3*y + 2)) where y**3 + y**2 = x**2*exp(x)` |
| x015 | E | U 0.8 / U 0.7 / U 0.7 / U 0.7 | E 0.2 / E 0.1 / E 0.1 / E 0.2 | `(x*(y*exp(x) + 1) - y*(3*y**2 - exp(x)))/(x**2*(3*y**2 - exp(x))) where y**3 - y*exp(x) = x` |
| x016 | E | E 0.2 / E 0.1 / E 0.1 / E 0.1 | E 0.1 / E 0.1 / E 0.1 / E 0.1 | `-y*exp(x)/(3*y**2 + exp(x)) where y**3 + y*exp(x) = 1` |
| x019 | E | E 5.3 / E 5.9 / E 2.3 / E 2.2 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `-y**2/(x + 1)**2 + 2*y*(-y**2 + exp(x))/((x + 1)*(2*x*y + 1)) where x*y**2 + y = exp(x)` |
| x020 | E | U 3.4 / U 3.2 / U 3.2 / U 3.2 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `-2*x*(exp(x) + 1)/((y + 1)**3*(3*y**2 + 1)) + (y + 1)**(-2) where y**3 + y = x + exp(x)` |
| x028 | E | E 17.3 / E 17.2 / E 41.0 / E 39.7 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `(-y + exp(x))*(2*y + 1)/((x + 2*y)*(y**2 + y + 1)) where x*y + y**2 = exp(x)` |
| x030 | E | U 0.1 / U 0.1 / U 0.1 / U 0.1 | U 0.1 / U 0.1 / U 0.1 / U 0.1 | `y*(x**2*exp(x) + 2*x*exp(x))/(sqrt(y**2 + 1)*(3*y**2 + 2*y)) where y**3 + y**2 = x**2*exp(x)` |
| x032 | E | E 1.0 / E 1.1 / E 1.1 / E 1.0 | E 0.1 / E 0.1 / E 0.1 / E 0.2 | `2*y*(y*exp(x) + 1)/(3*y**2 - exp(x)) where y**3 - y*exp(x) = x` |
| x033 | E | E 0.3 / E 0.3 / E 0.2 / E 0.2 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `-y*(-(x + y)/(y - 1)**2 + 1/(y - 1))*exp(x)/(3*y**2 + exp(x)) + 1/(y - 1) where y**3 + y*exp(x) = 1` |
| x036 | E | T 45.0 / T 45.0 / T 45.0 / T 45.0 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `-(-y**2 + exp(x))/((-x + y)**2*(2*x*y + 1)) + (-x + y)**(-2) where x*y**2 + y = exp(x)` |
| x037 | E | E 3.0 / E 3.0 / E 3.0 / E 3.0 | E 0.2 / E 0.2 / E 0.2 / E 0.2 | `-(exp(x) + 1)/((y + 1)**2*(3*y**2 + 1)) where y**3 + y = x + exp(x)` |
| x041 | E | E 0.3 / E 0.2 / E 0.1 / E 0.1 | E 0.3 / E 0.2 / E 0.1 / E 0.1 | `y*exp(x)/(sqrt(y**2 + 1)*(3*y**2 - 3)) where y**3 - 3*y = exp(x)` |
| x043 | N | N 0.4 / N 0.4 / N 0.4 / N 0.4 | N 0.4 / N 0.4 / N 0.4 / N 0.4 | `(3*y**2 - 3*exp(x) + 2)/((-x + y)**2*(3*y**2 + 2)) + exp(x**2) where y**3 + 2*y = 3*exp(x)` |
| x044 | N | N 3.7 / N 3.7 / N 0.6 / N 0.6 | N 3.7 / N 3.8 / N 0.6 / N 0.6 | `(x*(-y**2 + exp(x)) + y*(2*x*y + 1))/(2*x*y + 1) + 1/log(x) where x*y**2 + y = exp(x)` |
| x045 | N | U 4.9 / U 5.0 / U 4.9 / U 5.0 | N 1.2 / N 1.2 / N 1.2 / N 1.2 | `((-x - 1)*(exp(x) + 1) + (y - 1)*(3*y**2 + 1))/((y - 1)**2*(3*y**2 + 1)) + exp(x)/x where y**3 + y = x + exp(x)` |
| x047 | N | N 0.5 / N 0.6 / N 0.5 / N 0.5 | N 0.6 / N 0.5 / N 0.5 / N 0.6 | `-4*y*exp(x)/((y**2 + 1)**2*(3*y**2 + 1)) + 1/log(x) where y**3 + y = 2*exp(x) + 1` |
| x049 | N | N 0.5 / N 0.5 / N 0.5 / N 0.5 | N 0.6 / N 0.6 / N 0.5 / N 0.5 | `(-y/(y + 2)**2 + 1/(y + 2))*exp(x)/(3*y**2 - 3) + 1/log(x) where y**3 - 3*y = exp(x)` |
| x050 | N | N 0.1 / N 0.1 / N 0.1 / N 0.1 | N 0.1 / N 0.1 / N 0.2 / N 0.1 | `exp(x)/((y**2 + 1)*(3*y**2 + 1)) + exp(exp(x)) where y**3 + y = exp(x)` |
| x052 | N | N 0.5 / N 0.5 / N 0.5 / N 0.5 | N 0.5 / N 0.6 / N 0.5 / N 0.5 | `-exp(x)/((y + 1)**2*(5*y**4 + 1)) + 1/log(x) where y**5 + y = exp(x)` |
| x089 | ? | U 0.9 / O 1.0 / O 0.4 / O 0.3 | N 1.0 / N 1.0 / N 0.4 / N 0.4 | `1/(y + 1) where y^2 + y*exp(x) = x` |
| x090 | ? | U 0.5 / U 0.5 / U 0.5 / U 0.5 | U 0.6 / U 0.6 / U 0.6 / U 0.6 | `y/x where y^3 - y*exp(x) = x` |
| x091 | ? | U 0.4 / U 0.4 / U 0.4 / U 0.4 | N 1.0 / N 1.0 / N 1.0 / N 1.0 | `exp(x)/(y + 2) where y^3 + y = exp(x) + x` |
| x094 | ? | E 0.1 / E 0.1 / E 0.1 / E 0.1 | E 0.1 / E 0.1 / E 0.1 / E 0.1 | `y where y^3 + exp(x)*y = 1` |
| x095 | E | E 0.1 / E 0.1 / E 0.1 / E 0.1 | E 0.1 / E 0.1 / E 0.2 / E 0.1 | `exp(x)/(3*y^2 + exp(x)) where y^3 + exp(x)*y = 1` |

* default: decided 29 -> 40 of 43; wrong 0; total time 171 s -> 27 s; slowest after 11.5 s
* total: decided 29 -> 40 of 43; wrong 0; total time 172 s -> 27 s; slowest after 11.3 s
* ref: decided 28 -> 40 of 43; wrong 0; total time 243 s -> 23 s; slowest after 11.4 s
* nocert: decided 28 -> 40 of 43; wrong 0; total time 242 s -> 23 s; slowest after 11.5 s

Newly decided (11): w003, w184, w190, w196, x002, x015, x020, x036 (E, 0.1–0.2 s; x036 was a
45 s timeout in every mode — the route here is not a fix of the x036/vE07 regression in the
radical deciders, which is a217's), x045 (N), x089 (N, the radical fallback), x091 (N, the
trace test). Faster: w188 and x028 (16–40 s → 0.2 s), w015, w192, x019 (5 s → 0.2 s).

Still refused (3), by cause:

| cause | count | inputs |
|---|---|---|
| two nodes: curve over `eˣ`, integrand with `log x` beside it (the proposer and `frontEx` are single-node; the antiderivative is `y log x`) | 1 | w022 (11.5 s, was 9.8 s: +0.2 s proposer, +1.5 s gated trace test; the rest is a210's routes) |
| a radical of `y` over the curve (`√(y² + 1)` on `y³ + y² = x² eˣ`): the integrand is not rational in `y`, and a215's reading in `u = y` with further nodes does not apply (`eˣ = (y³ + y²)/x²` is not a function of `y` alone) | 1 | x030 |
| a non-exact integrand on a curve with several places above `t = 0`/∞ (`y/x where y³ − y eˣ = x`): needs a residue criterion or an exact-part decision at these places (a219/a210's domain) | 1 | x090 |

A further probe of 20 non-exact integrands on the same curves (`probe/open.txt`; before → after
decided 9 → 11, the two gained by the trace test) ranks what is refused on the class itself:

| cause | count | examples |
|---|---|---|
| trace zero or elementary, a cubic over an exponential with one place at infinity: no decision of the exact part at an exponential level for these curves (a193/a202 need a logarithm on top) | 4 | `y`, `y^2`, `x*y where y^3 + y = x + exp(x)`; `y where y^3 + y = x*exp(x)` |
| several places above `t = 0` or at infinity (`nkShape` fails) and the integrand is not an exact derivative | 4 | `y`, `1/y where y^3 - y*exp(x) = x`; `y`, `1/y where y^3 + y^2 = x^2*exp(x)` |
| a quadratic read as a radical over `ℚ(x, eˣ)`: `uDecideKumX` has no answer at its bound | 1 | `x/(y + exp(x)) where y^2 + 2*y*exp(x) = x` |
| a leading coefficient with the node, integrand not exact (`y where y^2*log(x) + y = x`): no reading (a215's `c = q xʲ` only) | 1 | |

### New vectors

55 (`# a223`): 39 E, 16 N; decided by the baseline binary: 6 of 55 (the others were
"unsupported" at once or 16 s non-answers; total 363 s → 28 s in default). Checked
independently (`newvectors-checks.tsv`): E — the printed antiderivative differentiated
numerically along the curve (implicit differentiation, three random points, 45 digits) with
sympy/mpmath; N split — the identity `f = h + F′` the same way and `risch_integrate(h)`
non-elementary; N trace — the trace computed from the multiplication matrix and
`risch_integrate`; the two radical vectors — a stated argument (the swap `u = eˣ` gives a
square root over a logarithm that the baseline binary decides by another route).
## a225: recomputation in the reference chain (w466, w502, n233); the survey inputs over 10 s

(This section continues `notes/survey208.md`, after the section of a217. It is written against
faf1f18 + a217's diff. All times are from the Hyperstack VM, which is 2.5–3 times slower than
the Mac mini and was loaded at 30–60 on 32 cores during the work: read them as ratios.)

### What was recomputed, and the proved replacement
Every case is the same trap: a definition that *returns a function* (`fun j ↦ (table).getD j
false`, `NE.memo …`) is compiled to a closure that rebuilds its table at each call. The
replacements pass the tables as data, are proved equal to the originals, and are installed with
`@[csimp]` on the entry points that `CLI/Parse.lean` calls — nothing is decided differently.

| chain | what was rebuilt | file, statement |
|---|---|---|
| `TRX.rxDecide` (`trxH`/`trxS`/`trxU`): 90 % of w466 and w502 | `AX.clE`, `AX.radsOf` at every `AX.nzT`; `AX.fList (ctx e) 2` for every root in `RNG.plan`, every look-up in `RNG.step`, every atom in `TRX.fl2`; `rnTr 3 e` and two `rnIter 3` redo the same plans | `Mixed/RadNormShare225.lean`: `AX.nzTR_eq`, `AX.fListR_eq`, `RNG.planD_eq` (one normal form per distinct root), `RNG.rnIter_eq`, `TRX.rxDecideF_eq : rxDecideF = rxDecide`, csimp `trxH_eq_trxHF`, `trxS_eq_trxSF`, `trxU_eq_trxUF` |
| `RTX.rtDecidePR`, `RTX.rtDecideE`, a211's `EP211.epDecideL` | `RTX.fListD (e − L) 1` per proposal and once per *occurrence* of a node (`UE.nodes` lists occurrences); `AX.fRound` one test per occurrence | `Mixed/RadTransShare225.lean`: `AX.fListM_eq`, `RTX.fListDM_eq`, `RTX.rtCheckET_eq`, csimp `rtDecidePR_eq_rtDecidePRF`, `rtDecideE_eq_rtDecideEF`, `EP211.epDecideL_eq_epDecideLF`, `EP211.epFirst_eq_epFirstF` (`CLI/Exact211.lean` calls `epFirst`, by definition the loop it had) |
| `nestCert` → `NE.findSC` → `NE.idCheck` | `NE.flags`, `flags1`, `fl0` (a nonzero test `nzW` and a normal form per atom) at every flag look-up of `EX.nf3`/`inv3`/`nzM`; `logN`, `atanN` at every `nzPf` | `Mixed/NestFlagsShare225.lean`: `NE.idCheckP_eq`, `NE.findSCF_eq`, csimp `nestCert_eq_nestCertF` |
| `AP.propOf` (`a143Text`) | `AP.dinv` (a modular power) of the two denominators and of every node of negative exponent, for every term at every point | `Mixed/AntiPropInv225.lean`: `AP.termDI_eq`, `AP.solveStagePF_eq`, `AP.propOfF_eq`, csimp `apProps_eq_apPropsF` |

### The three inputs (VM, seconds: default / `--total` / `--ref` / `--nocert`)
| input | faf1f18 | + a217 | + a225 |
|---|---|---|---|
| w466 | unsup 26 / out 26 / >150 / >150 | unsup 16.6 / out 16.6 / >150 / >150 | unsup 5.1 / out 5.1 / out 5.1 / out 5.2 |
| w502 | unsup 26 / out 26 / >150 / >150 | unsup 16.2 / out 16.2 / >150 / >150 | unsup 11.9 / out 11.0 / out 10.1 / out 10.0 |
| n233 | (not run) / (not run) / N 82.5 / (not run) | unsup 16.2 / out 16.2 / N 55.4 / (not run) | unsup 16.2 / out 16.2 / N 50.0 / N 48.9 |

* w466: 3.8 s of computation (`RTB_MSX=100`); the answer is printed at 5.1 s because the
  exact-derivative route of a211 runs beside the others and does not end (39 s with
  `--no-limit`, all of it normal forms `AX.nf4 → nzTR → redR → RX.radC/LD.cleanH` of the
  proposals, no longer repeated ones), so the refusal waits for `RTB_MSX` (5 s).
* w502: the main thread is three calls of `rxDecideF` on three different expressions (the whole
  input, a term of the term-wise reading, a reading of `a179SplitText`: 40 % of the samples) and
  `NE.findSX` (6 %; `idCheckA` has the same trap through `flagsA`/`flagsA1`, not done). Inside
  `rxDecideF`: `ckListD` (a normal form per candidate) 36 %, `planD` 24 %, `AXS.cands` 18 %.
  What is left is the normal forms of different candidates, not repetition.
* n233: nine failing calls of `a143Text` on nine expressions (55 % of the samples: `AP.gauss`
  45 % of it, inverses 42 % before, removed) and `runBiquadU` (30 %: `comp0`, `kumRaw`, `GPoly`),
  which is the route that decides part 1. In default mode the refusal is the 16 s clock.

### Survey inputs of the tables of survey208/survey194 touched by these chains (VM, seconds)
The 20 inputs whose samples at faf1f18 are in one of the four chains; d / t / r / n.
`+ a217` is the tree this work started from.

| id | input | faf1f18 | + a217 | + a225 |
|---|---|---|---|---|
| o036 (s208) | `(-x*(x + 1)*(x**2 - tanh(3*x + 1) + 2) + (x + 1…` | E 16 / E 17 / E 15 / E 15 | E 4 / E 4 / E 1 / E 1 | E 4 / E 4 / E 1 / E 1 |
| o041 (s208) | `3*sqrt(x**3)*asinh(sqrt(x**3))/(x*sqrt(x**3 + 1…` | noans 18 / out 17 / out 14 / out 14 | noans 16 / out 8 / out 6 / out 6 | noans 16 / out 6 / out 5 / out 4 |
| o046 (s208) | `-2*x**2*exp((-asin(x/3 + 1/3))**(1/3))/(x**2 + …` | N 18 / N 18 / N 38 / N 38 | N 4 / N 4 / N 1 / N 1 | N 4 / N 4 / N 1 / N 1 |
| o048 (s208) | `(x*cosh(x) + sinh(x))*(tan(x*sinh(x))**2 + 1)*e…` | unsup 26 / out 26 / out 58 / out 58 | unsup 16 / out 16 / out 46 / out 46 | unsup 8 / out 8 / out 8 / out 8 |
| w038 (s208) | `2*(-2*x*exp(x) - 3*exp(x) - 3*log(x) - 2)/(3*x*…` | noans 26 / noans 26 / out 39 / out 35 | noans 16 / noans 16 / out 21 / out 20 | noans 16 / noans 16 / out 21 / out 20 |
| w144 (s208) | `(-4*x*(x + 3)**2*(x**2 + 1)*(sinh(x/(x + 3)) + …` | E 20 / E 19 / E 30 / E 27 | E 4 / E 4 / E 2 / E 2 | E 4 / E 4 / E 1 / E 1 |
| w165 (s208) | `(3*x*(-3*x - 2)*(x + 3)**(2/3) + (x**2*(x + 1) …` | noans 22 / out 22 / out 27 / out 26 | noans 14 / out 16 / out 11 / out 12 | noans 12 / out 15 / out 10 / out 10 |
| w211 (s208) | `(3*(x + exp(x))**(2/3)*((x + exp(x))**(1/3) - 1…` | E 16 / E 16 / E 40 / E 41 | E 4 / E 4 / E 1 / E 1 | E 4 / E 4 / E 1 / E 1 |
| t064 (s208) | `x*sinh(sqrt(x**2 + 1))*cosh(sqrt(x**2 + 1))/(sq…` | E 4 / E 3 / E 50 / E 53 | E 2 / E 2 / E 1 / E 1 | E 2 / E 2 / E 1 / E 1 |
| t081 (s208) | `(2*x**2*(tan(log(x**2 + 1)/2)**2 + 1) + (x**2 +…` | unsup 16 / out 16 / >80 / >80 | unsup 16 / out 16 / >80 / >80 | unsup 16 / out 16 / >80 / >80 |
| o035 (r194) | `-x*(1 - tanh(exp(1/sqrt(sin(x**2 + 3) + 2)))**2…` | noans 26 / noans 26 / >80 / >80 | noans 16 / noans 16 / >80 / >80 | noans 16 / noans 16 / >80 / >80 |
| o041 (r194) | `(3*x*log(x**(1/3)) + sqrt(1 - (x + 1)**2)*asin(…` | noans 26 / noans 26 / out 49 / out 35 | unsup 16 / noans 16 / out 30 / out 19 | unsup 16 / noans 16 / out 27 / out 18 |
| w111 (r194) | `(2*x*sqrt(x + log(x)**2) - x - 2*log(x))/(x*(-x…` | noans 16 / noans 16 / >80 / >80 | noans 16 / noans 16 / >80 / >80 | noans 16 / noans 16 / >80 / >80 |
| w120 (r194) | `(x*exp(x) + 1)**(2/3)*(5*x*exp(x)/3 + 5*exp(x)/…` | unsup 26 / out 26 / >80 / >80 | unsup 16 / out 16 / >80 / >80 | unsup 16 / out 16 / >80 / >80 |
| w125 (r194) | `(2*x*sqrt(x + log(x)**2) - x - 2*log(x))/(x*(-x…` | noans 28 / noans 29 / >80 / >80 | noans 18 / noans 18 / >80 / >80 | noans 18 / noans 18 / >80 / >80 |
| w466 (r194) | `(sin((x + 1)**(1/3))/(6*(2 + 1/sqrt(x + 1))*(x …` | unsup 26 / out 26 / >80 / >80 | unsup 16 / out 16 / >80 / >80 | unsup 5 / out 5 / out 5 / out 5 |
| w469 (r194) | `-((1 - tanh(x)**2)/tanh(x) + 2)/(2*(2*x + log(t…` | noans 18 / noans 18 / noans 16 / noans 16 | noans 16 / noans 16 / noans 15 / noans 15 | noans 16 / noans 16 / noans 15 / noans 15 |
| w479 (r194) | `(2*x*(x + 3)/(x**2 + 1) + log(x**2 + 1))/(2*(x …` | E 2 / E 17 / E 15 / E 15 | E 2 / E 4 / E 1 / E 1 | E 2 / E 4 / E 1 / E 1 |
| w497 (r194) | `(3*x + 4*sqrt(3*x + 2)*(sqrt(3*x + 2) + 2) - 6)…` | unsup 18 / out 18 / out 26 / out 27 | unsup 16 / out 16 / out 22 / out 22 | unsup 10 / out 9 / out 4 / out 4 |
| w502 (r194) | `(sin((x + 1)**(1/3))/(6*(2 + 1/sqrt(x + 1))*(x …` | unsup 26 / out 26 / >80 / >80 | unsup 16 / out 16 / >80 / >80 | unsup 10 / out 9 / out 9 / out 10 |

### Every survey input that needs more than 10 s in some mode at faf1f18 (VM)
Method: the 99 inputs of the two surveys that took 8 s or more in some mode in the raw data of
a208 (Mac mini, bbbcca3) were run at faf1f18 in the four modes on the VM (limit 80 s); 83 need
10 s or more in some mode. Because the VM is 2.5–3 times slower, this list is a superset of what
is over 10 s on the Mac mini. Cause: 10 s of `perf` samples (49 Hz) of the default and the `--ref` run,
the two heaviest chains, named by the last command-line route and the first library function
under it, with their share. Answers: E, N, `out` (outside the class), `unsup`, `noans` (a
clock), `>80`.

| id | input | d / t / r / n | where the samples are (default; `--ref`) |
|---|---|---|---|
| g004 (208) | `(sqrt(x**2 + 9)*cosh(x) + 1)/sqrt(x**2 + 9)` | E 1 / E 1 / noans 15 / noans 15 | — ; refTextE → Uni.depDecide 87% |
| g025 (208) | `(sqrt(x*(3 - 2*x))*sqrt(x + 3)*(4*x - 3)*(sqrt(x*(3 - 2…` | E 10 / E 11 / >80 / >80 | — ; multiQuadDecideG → MultiQuad.normK 62% |
| o035 (208) | `(x - 2*sqrt(x**2 + 1)*exp(-2*x - 2) + sqrt(x**2 + 1))/(…` | noans 26 / noans 26 / >80 / >80 | Tw_clev → GenAnti.cPrim 21%; Tw_clev → GenAnti.cPrim 19% ; refTextE → Uni.rexDecideN 34%; gaussM 16% |
| o036 (208) | `(-x*(x + 1)*(x**2 - tanh(3*x + 1) + 2) + (x + 1)*(x**2 …` | E 16 / E 17 / E 15 / E 15 | gaussM 32%; gaussM 24% ; a129Text → Uni.daTry 28%; a143Text → Uni.apRun 25% |
| o041 (208) | `3*sqrt(x**3)*asinh(sqrt(x**3))/(x*sqrt(x**3 + 1)*(asinh…` | noans 18 / out 17 / out 14 / out 14 | kumTotal → firstSomeAux 20%; kumTotal → Curves.MT.Front.boundTc 19% ; a143Text → Uni.apRunC 15%; a143Text → Uni.apRun 14% |
| o044 (208) | `(2*x*(x*(x**2 + 3) + 2) + 9*sqrt(9 - log(x**2 + 1)**(2/…` | noans 26 / noans 26 / N 31 / N 32 | gaussM 29%; a102Text → Uni.SPX.spxList 28% ; a102Text → Uni.SPX.spxList 85% |
| o045 (208) | `(x - 2*sqrt(x**2 + 1)*exp(-2*x - 2) + sqrt(x**2 + 1))/(…` | noans 26 / noans 26 / >80 / >80 | gaussM 25%; gaussM 25% ; refTextE → Uni.rexDecideN 32%; gaussM 15% |
| o046 (208) | `-2*x**2*exp((-asin(x/3 + 1/3))**(1/3))/(x**2 + 5)**2 + …` | N 18 / N 18 / N 38 / N 38 | refTextE → Uni.TRX.rxDecide 36%; gaussM 24% ; refTextE → Uni.TRX.rxDecide 86%; refTextE → Uni.RNG.rnRun 10% |
| o047 (208) | `sqrt((2 - 3*x)*exp(x + 3))*((2 - 3*x)*exp(x + 3)/2 - 3*…` | noans 26 / noans 26 / >80 / >80 | a102Text → Uni.SPX.spxF 30%; gaussM 24% ; a102Text → Uni.SPX.spxF 80% |
| o048 (208) | `(x*cosh(x) + sinh(x))*(tan(x*sinh(x))**2 + 1)*exp(tan(x…` | unsup 26 / out 26 / out 58 / out 58 | refTextE → Uni.NE.findSC 43% ; refTextE → Uni.NE.findSC 56%; refTextE → Uni.NE.findSC 16% |
| w002 (208) | `2*(2*y + 1)*log(x)/(3*x*y**2*(y**2 + y + 1)) where y**3…` | E 17 / E 17 / E 27 / E 0 | uSearch → Uni.uDecideS 30%; towerAnti → GenAnti.gCheck 17% ; a161Run → Uni.uSearchAns 89% |
| w038 (208) | `2*(-2*x*exp(x) - 3*exp(x) - 3*log(x) - 2)/(3*x**3*(exp(…` | noans 26 / noans 26 / out 39 / out 35 | integratePE → Curves.MT.Front.frontRootAutoShow 35%; PE_a190Kum_x3f → Uni.uDecideKumSX 15% ; PE_a190Kum_x3f → Uni.uDecideKumSX 39%; a143Text → Uni.apRunC 13% |
| w042 (208) | `(1/3 + 1/(3*x))/((x + log(x))**(2/3)*((x + log(x))**(1/…` | N 17 / N 17 / >80 / >80 | uSearch → Uni.uDecideS 28%; rootSum → Curves.MT.Front.frontRootSumP 21% ; a161Run → Uni.uSearchAns 65%; refTextE → Uni.uDecideRPL 26% |
| w131 (208) | `x**(1/3)*(1/(2*sqrt(x + 1)) + 1/(2*sqrt(x)))/(sqrt(x) +…` | E 16 / E 16 / E 20 / E 0 | kumTotal → firstSomeAux 26%; biquadDecideG → Biquad.norm4 19% ; biquadDecideG → Biquad.norm4 38% |
| w140 (208) | `(x*(cos(x) + 2)*sin(x**2 + 3) + (cos(x**2 + 3) + 2)*sin…` | unsup 16 / out 16 / >80 / >80 | refTextE → Uni.dTrigN 86% ; refTextE → Uni.dTrigN 92% |
| w142 (208) | `sqrt(sinh(x**2)*asin((x - 2)*(3*x + 3)*(x**2 + 2)/3))*(…` | noans 21 / noans 20 / E 28 / E 28 | gaussM 26%; gaussM 25% ; a102Text → Uni.SPX.spxList 30%; refTextE → Uni.AX.axS 15% |
| w144 (208) | `(-4*x*(x + 3)**2*(x**2 + 1)*(sinh(x/(x + 3)) + 2)*atan(…` | E 20 / E 19 / E 30 / E 27 | a133RootText → Uni.rpGate 43%; refTextE → Uni.rexDecideN 19% ; a133RootText → Uni.rpGate 43%; refTextE → Uni.rexDecideN 19% |
| w146 (208) | `(x*log(x**2*(3 - 3*x)**2 + 1) + tanh(2*x + 1))*(2*x*(x*…` | noans 18 / noans 18 / >80 / >80 | refTextE → Uni.depDecide 26%; towerAnti → GenAnti.gCheck 24% ; refTextE → Uni.depDecide 83% |
| w150 (208) | `2*x*(1 - tanh((x**2 + 2)*sinh((x**2 + 1)*(x**2 + 2))**(…` | E 5 / E 6 / noans 15 / noans 15 | — ; a129Text → Uni.daDecide 48% |
| w153 (208) | `(x*(x + 1)*(x**2 + 3)*(exp(x) + 3)*(2*x**2*(x + 1) + x*…` | E 16 / E 16 / E 15 / E 15 | PE_a182Kum_x3f → Uni.uDecideKumX 20%; PE_a190Kum_x3f → Uni.uDecideKumSX 14% ; a161Run → Uni.uSearchAns 28%; PE_a190Kum_x3f → Uni.uDecideKumSX 27% |
| w156 (208) | `(x - 2)*(2*x + 1)*cos(x + 3)/((x + 2)*(log(x + 2) + 3))…` | E 11 / noans 16 / E 42 / E 42 | refTextE → Uni.tDecide 32%; towerAnti → GenAnti.gCheck 30% ; refTextE → Uni.tDecide 96% |
| w161 (208) | `(-2*x*(x**2 + 1)*(x**2 + 2)*log((x + 1)**2 + 1)/(3*(x**…` | E 9 / E 9 / E 41 / E 41 | — ; uSearch → Uni.uDecideS 49%; refTextE → Uni.rexDecideN 36% |
| w163 (208) | `(-2*x**2*(-3*x - 1) + x**2*(x + 2) + cos(3*x + 1))*(14*…` | E 1 / E 4 / E 0 / >80 | — ; — |
| w165 (208) | `(3*x*(-3*x - 2)*(x + 3)**(2/3) + (x**2*(x + 1) + 1)*(3*…` | noans 22 / out 22 / out 27 / out 26 | gaussM 21%; gaussM 20% ; a143Text → Uni.apRun 27%; a143Text → Uni.apRunC 26% |
| w169 (208) | `(-2*x**2*(-3*x - 1) + x**2*(x + 2) + cos(3*x + 1))*(14*…` | N 0 / N 0 / N 0 / >80 | — ; — |
| w171 (208) | `sqrt(sinh(x**2)*asin((x - 2)*(3*x + 3)*(x**2 + 2)/3))*(…` | noans 26 / noans 26 / >80 / >80 | gaussM 24%; gaussM 24% ; a102Text → Uni.SPX.spxList 46%; refTextE → Uni.rexDecideN 12% |
| w173 (208) | `(x*log(x**2*(3 - 3*x)**2 + 1) + tanh(2*x + 1))*(2*x*(x*…` | noans 26 / noans 26 / >80 / >80 | refTextE → Uni.depDecide 36%; towerAnti → GenAnti.gCheck 20% ; refTextE → Uni.depDecide 83%; a170ExDecideN → Uni.exDecideN 9% |
| w176 (208) | `(x*(cos(x) + 2)*sin(x**2 + 3) + (cos(x**2 + 3) + 2)*sin…` | unsup 26 / out 26 / >80 / >80 | refTextE → Uni.dTrigN 89% ; refTextE → Uni.dTrigN 90% |
| w188 (208) | `-(-y*exp(x) + 1)/((y + 1)**2*(2*y + exp(x))) where y**2…` | E 17 / E 17 / >80 / >80 | towerAnti → GenAnti.gCheck 23% ; a161Run → Uni.uSearchAns 62% |
| w190 (208) | `(3*y**2 - exp(x) - 1)/(3*y**2*(-x + y)**2) where y**3 =…` | noans 16 / noans 16 / >80 / >80 | towerAnti → GenAnti.gCheck 26% ; qgcd → CPoly.SqfFast.sqfQ 10% |
| w193 (208) | `(2*x*y + x*exp(x) + 1)/(2*x*y*(x + y)) where y**2 = exp…` | E 8 / E 18 / E 15 / E 16 | — ; refTextE → Uni.uDecideS 27% |
| w196 (208) | `-2*y*(-y**2 + 1/x)/((y**2 + 1)**2*(2*x*y + 3*y**2)) whe…` | noans 16 / noans 16 / noans 15 / noans 15 | a193NKText → Curves.MT.Front.frontNKLogPShow 77% ; a193NKText → Curves.MT.Front.frontNKLogPShow 77% |
| w211 (208) | `(3*(x + exp(x))**(2/3)*((x + exp(x))**(1/3) - 1) - exp(…` | E 16 / E 16 / E 40 / E 41 | uSearch → Uni.uDecideS 28%; towerAnti → GenAnti.gCheck 28% ; a161Run → Uni.uSearchAns 79% |
| w212 (208) | `x*(-2*exp(x)*exp(exp(x))/3 - 2/(3*x))/(exp(exp(x)) + lo…` | noans 17 / noans 17 / noans 16 / E 15 | integratePE → Curves.MT.Front.frontRootAutoShow 18%; PE_a190Kum_x3f → Uni.uDecideKumSX 15% ; PE_a190Kum_x3f → Uni.uDecideKumSX 29%; PE_a190Kum_x3f → Uni.uDecideKumSX 21% |
| t064 (208) | `x*sinh(sqrt(x**2 + 1))*cosh(sqrt(x**2 + 1))/(sqrt(x**2 …` | E 4 / E 3 / E 50 / E 53 | — ; refTextE → Uni.RTX.rtDecideE 96% |
| t073 (208) | `(1 - tanh(x/(x + 1))**2)*(-x/(x + 1)**2 + 1/(x + 1))*at…` | E 7 / E 6 / E 7 / E 28 | — ; — |
| t081 (208) | `(2*x**2*(tan(log(x**2 + 1)/2)**2 + 1) + (x**2 + 1)*tan(…` | unsup 16 / out 16 / >80 / >80 | a178TrigGenText → Uni.tgChain 55%; refTextE → Uni.TRX.rxDecide 14% ; a178TrigGenText → Uni.tgChain 58%; refTextE → Uni.TRX.rxDecide 16% |
| t083 (208) | `(1 - tanh(x/(x + 1))**2)*(-x/(x + 1)**2 + 1/(x + 1))*at…` | N 6 / N 6 / N 6 / N 66 | — ; — |
| t091 (208) | `exp(x)*cosh(sqrt(x)) + (1 - tanh(2*sqrt(x))**2)/sqrt(x)…` | N 9 / out 22 / N 10 / noans 22 | — ; — |
| x028 (208) | `(-y + exp(x))*(2*y + 1)/((x + 2*y)*(y**2 + y + 1)) wher…` | E 17 / E 17 / E 45 / E 43 | integratePE → Curves.MT.Front.frontSqrtAutoShow 37%; uSearch → Uni.uDecideS 33% ; a161Run → Uni.uSearchAns 23% |
| r1100 (208) | `121*sqrt(11)*x^(5/2)*(7*x^2 + 5)/(3*x^2 + 2)^(9/4)` | noans 17 / noans 17 / >80 / >80 | a191TwText → Uni.twInfo 27%; refTextE → Uni.cfChain 27% ; refTextE → Uni.cfChain 43%; a191TwText → Uni.twInfo 43% |
| r4005 (208) | `sqrt(5*tan(11*x + 7)^4 + 3*tan(11*x + 7)^2 + 2)*tan(11*…` | noans 16 / noans 16 / >80 / >80 | uSearch → Curves.MT.Front.KS.kumCertsT 25% ; uSearch → Curves.MT.Front.KS.kumCertsT 19% |
| r6004 (208) | `(3*sinh(7*x + 5)^2 + 2)^(3/2)*tanh(7*x + 5)^5` | noans 16 / out 16 / noans 15 / noans 15 | a129Text → Uni.daDecideH 14%; a133RootText → Uni.rpGate 12% ; a129Text → Uni.daDecideH 13% |
| g018 (194) | `(3 - x)/((-x - 1)*(-3*x**5 + 3*x**3 + x**2 + 3*x)**(1/4…` | noans 16 / noans 16 / N 15 / N 14 | a207IdxText → Sup.supPtsFrontI 37%; integratePE → Sup.supPtsFrontC 34% ; a207IdxText → Sup.supPtsFrontI 79% |
| f002 (194) | `1/(y + x) where y**2 = -2*x**4 - x**2 - x - 1` | noans 16 / noans 16 / >80 / >80 | refTextE → Curves.MT.Front.totalRNS 74% ; refTextE → Curves.MT.Front.totalRNS 74% |
| o035 (194) | `-x*(1 - tanh(exp(1/sqrt(sin(x**2 + 3) + 2)))**2)*exp(1/…` | noans 26 / noans 26 / >80 / >80 | refTextE → Uni.TRX.rxDecide 28% ; refTextE → Uni.TRX.rxDecide 85% |
| o041 (194) | `(3*x*log(x**(1/3)) + sqrt(1 - (x + 1)**2)*asin(x + 1))/…` | noans 26 / noans 26 / out 49 / out 35 | gaussM 24%; gaussM 24% ; a133RootText → Uni.rpGate 29%; gaussM 18% |
| w000 (194) | `(2*y + 1)*(-y*exp(x) + 1)/((2*y + exp(x))*(y**2 + y + 1…` | E 18 / E 18 / >80 / >80 | integratePE → Curves.MT.Front.frontSqrtAutoShow 30% ; a161Run → Uni.uSearchAns 63% |
| w008 (194) | `(2*x*y**2 + y*(2*x + 3*y)*(y + 1) - 2)/(y*(2*x + 3*y)*(…` | noans 17 / noans 16 / noans 15 / noans 15 | a193NKText → Curves.MT.Front.frontNKLogPShow 87% ; a193NKText → Curves.MT.Front.frontNKLogPShow 90% |
| w011 (194) | `(2*y**2 - (x*exp(x) + 1)*log(x))/(2*x*y**3) where y**2 …` | E 4 / E 18 / E 15 / E 15 | — ; refTextE → Uni.uDecideS 79%; PE_a190Kum_x3f → Uni.uDecideKumSX 6% |
| w013 (194) | `-2*y*(x - y)/(x*(y**2 + 1)**2*(3*y**2 + log(x))) where …` | noans 16 / noans 16 / noans 15 / noans 15 | a193NKText → Curves.MT.Front.frontNKLogPShow 82% ; a193NKText → Curves.MT.Front.frontNKLogPShow 76% |
| w020 (194) | `(-2*y - 1)*(-y*exp(x) + 1)/(y**2*(y + 1)**2*(2*y + exp(…` | E 18 / E 18 / >80 / >80 | integratePE → Curves.MT.Front.frontSqrtAutoShow 26%; towerAnti → GenAnti.gCheck 24% ; a161Run → Uni.uSearchAns 68% |
| w023 (194) | `-(2*x - y)*log(x)/(y**2*(x + 3*y**2)) + 1/(x*y) where x…` | noans 16 / noans 16 / noans 15 / noans 15 | a193NKText → Curves.MT.Front.frontNKLogPShow 85% ; a193NKText → Curves.MT.Front.frontNKLogPShow 83% |
| w097 (194) | `(-(sqrt(x + exp(x)) - 1)*(exp(x)/2 + 1/2)/(sqrt(x + exp…` | noans 19 / noans 21 / >80 / >80 | integratePE → Curves.MT.Front.frontSqrtAutoShow 27%; towerAnti → GenAnti.gCheck 25% ; a161Run → Uni.uSearchAns 60%; relPE → Uni.uDecideKapRel 31% |
| w101 (194) | `(1/3 + 1/(3*x))/((x + log(x))**(2/3)*((x + log(x))**(1/…` | E 16 / E 16 / >80 / >80 | rootSum → Curves.MT.Front.frontRootSumP 34%; uSearch → Uni.uDecideS 31% ; a161Run → Uni.uSearchAns 63%; refTextE → Uni.uDecideRPL 29% |
| w111 (194) | `(2*x*sqrt(x + log(x)**2) - x - 2*log(x))/(x*(-x + sqrt(…` | noans 16 / noans 16 / >80 / >80 | uSearch → Uni.uDecideS 29%; towerAnti → GenAnti.gCheck 29% ; a161Run → Uni.uSearchAns 91% |
| w112 (194) | `(x*exp(x) + 1)**(2/3)*(5*x*exp(x)/3 + 5*exp(x)/3)/(log(…` | E 1 / E 1 / noans 15 / noans 15 | — ; refTextE → Uni.rexDecideN 47%; a133RootText → Uni.rpChain 34% |
| w116 (194) | `(-4*exp(x)/3 - 4/(3*x))/(x**2*(exp(x) + log(x))**(7/3))…` | noans 17 / noans 17 / noans 15 / noans 15 | integratePE → Curves.MT.Front.frontRootAutoShow 19% ; PE_a182Kum_x3f → Curves.MT.Front.frontRootSumNeg 25% |
| w120 (194) | `(x*exp(x) + 1)**(2/3)*(5*x*exp(x)/3 + 5*exp(x)/3)/(log(…` | unsup 26 / out 26 / >80 / >80 | refTextE → Uni.rexDecideN 21%; refTextE → Uni.rexDecideN 17% ; refTextE → Uni.rexDecideN 40%; refTextE → Uni.rexDecideN 19% |
| w125 (194) | `(2*x*sqrt(x + log(x)**2) - x - 2*log(x))/(x*(-x + sqrt(…` | noans 28 / noans 29 / >80 / >80 | integratePE → Curves.MT.Front.frontSqrtAutoShow 37%; uSearch → Uni.uDecideS 34% ; a161Run → Uni.uSearchAns 58% |
| w127 (194) | `exp(x)/((x + exp(x))**(1/3) - 1) - (exp(x)/3 + 1/3)*exp…` | noans 26 / out 26 / N 41 / N 39 | uSearch → Uni.uDecideS 40%; rootSumR → Curves.MT.Front.frontRootSumXR3 11% ; uSearch → Uni.uDecideS 84% |
| w190 (194) | `sqrt(x + 1)*(x - 1)**(1/3)/(x**2 + 1)` | noans 17 / noans 17 / out 20 / out 19 | a170LinRadMob → Uni.linRadMobDecide 21%; integratePE → Sup.extField 21% ; a170LinRadMob → Uni.linRadMobDecide 31%; uSearch → Uni.uSearchAns 22% |
| w192 (194) | `sqrt(x**2 + 1)*(x**3 + x + 1)**(1/3)/x` | noans 17 / noans 17 / out 18 / out 18 | refTextE → Uni.uDecideX 30%; integratePE → Curves.MT.Front.KS.frontStages 25% ; refTextE → Uni.uDecideX 72% |
| w362 (194) | `exp(sqrt(x))/(3*(x + 1)**(2/3)) + (x + 1)**(1/3)*exp(sq…` | E 2 / E 1 / E 64 / E 64 | — ; refTextE → Uni.uDecideRtX 32% |
| w364 (194) | `2*x*exp((x**2 + 1)**(1/3))/(3*(x**2 + 1)**(2/3))` | E 1 / E 16 / E 65 / E 65 | — ; refTextE → Uni.runRadTower 64% |
| w365 (194) | `(x**3 + (x**3 + 1)**(2/3)*((x**3 + 1)**(1/3) + 1)*log((…` | E 1 / E 16 / >80 / >80 | — ; refTextE → Uni.runRadTower 93% |
| w377 (194) | `x*exp(1/sqrt(x))/(2*(x**2 + 1)**(3/4)) - (x**2 + 1)**(1…` | E 2 / E 2 / >80 / >80 | — ; refTextE → Uni.uDecideRtX 92% |
| w385 (194) | `log(sqrt(x) + 1)*x**(1/3)` | E 3 / noans 16 / >80 / >80 | — ; refTextE → Uni.depDecide 68%; linRadDecideG → Curves.MT.Front.KS.kumCertsT 13% |
| w396 (194) | `log(x)*x**2/(x**3 + 1)**(2/3)` | E 1 / noans 16 / >80 / >80 | — ; refTextE → Uni.runRadTower 55% |
| w400 (194) | `x**(1/3)*log(1 + sqrt(x))/(1 + x)` | N 1 / N 10 / N 11 / N 13 | — ; refTextE → Uni.depDecide 94% |
| w463 (194) | `2*sqrt(x*(3*x - 3))*(1 - tanh(x + 2)**2)*log(log(tanh(x…` | noans 26 / noans 26 / noans 25 / noans 25 | gaussM 31%; uSearch → Uni.uDecideS 30% ; uSearch → Uni.uDecideS 81% |
| w465 (194) | `2*x**2*(x*tanh(x + 2))**(1/3)/(6 - 2*x) + 2*x*(x*tanh(x…` | E 16 / E 16 / E 15 / E 15 | qgcd → CPoly.SqfFast.sqfQ 34%; RF_mk_x27 → CPoly.SqfFast.sqfQ 29% ; qgcd → CPoly.SqfFast.sqfQ 38%; RF_mk_x27 → CPoly.SqfFast.sqfQ 34% |
| w466 (194) | `(sin((x + 1)**(1/3))/(6*(2 + 1/sqrt(x + 1))*(x + 1)**(2…` | unsup 26 / out 26 / >80 / >80 | refTextE → Uni.TRX.rxDecide 71% ; refTextE → Uni.TRX.rxDecide 82%; refTextE → Uni.NE.findSC 10% |
| w467 (194) | `-x*sqrt(x**2 + 2)*asin((x**2 + 2)*(x**2 + 3)/3)/(x**2 +…` | noans 26 / noans 26 / >80 / >80 | refTextE → Uni.asRead2 28%; gaussM 16% ; refTextE → Uni.asRead2 74% |
| w469 (194) | `-((1 - tanh(x)**2)/tanh(x) + 2)/(2*(2*x + log(tanh(x)))…` | noans 18 / noans 18 / noans 16 / noans 16 | towerAnti → GenAnti.gCheck 15%; integratePE → Curves.MT.Front.frontSqrtAutoShow 15% ; PE_a182Kum_x3f → Uni.uDecideKumX 27%; PE_a182Kum_x3f → Curves.MT.Front.frontRootSumNeg 26% |
| w479 (194) | `(2*x*(x + 3)/(x**2 + 1) + log(x**2 + 1))/(2*(x + 3)*sqr…` | E 2 / E 17 / E 15 / E 15 | — ; a161Run → Uni.uSearchAns 60% |
| w486 (194) | `(2*x*(x**2*(x + 1)**2 + 1)*atan(x*(x + 1)) - (2*x + 1)*…` | E 1 / E 1 / E 2 / E 41 | — ; — |
| w487 (194) | `(1 - tanh(sinh(sqrt(2*x + 1)))**2)*cosh(sqrt(2*x + 1))/…` | E 4 / E 4 / noans 15 / noans 15 | — ; a133RootText → Uni.rpGate 64% |
| w491 (194) | `(2*x*(x**2*(x + 1)**2 + 1)*atan(x*(x + 1)) - (2*x + 1)*…` | N 2 / N 2 / N 2 / N 41 | — ; — |
| w497 (194) | `(3*x + 4*sqrt(3*x + 2)*(sqrt(3*x + 2) + 2) - 6)/(4*sqrt…` | unsup 18 / out 18 / out 26 / out 27 | refTextE → Uni.TRX.rxDecide 27%; gaussM 10% ; refTextE → Uni.TRX.rxDecide 60%; refTextE → Uni.RNG.rnIter 14% |
| w501 (194) | `-x*sqrt(x**2 + 2)*asin((x**2 + 2)*(x**2 + 3)/3)/(x**2 +…` | noans 26 / noans 26 / >80 / >80 | gaussM 26%; refTextE → Uni.asRead2 25% ; refTextE → Uni.asRead2 75% |
| w502 (194) | `(sin((x + 1)**(1/3))/(6*(2 + 1/sqrt(x + 1))*(x + 1)**(2…` | unsup 26 / out 26 / >80 / >80 | refTextE → Uni.TRX.rxDecide 58% ; refTextE → Uni.TRX.rxDecide 61%; refTextE → Uni.NE.findSC 18% |
| r1302 (194) | `(3*x + 2)/((x + 2^(2/3))*sqrt(x^3 + 1))` | unsup 16 / out 16 / >80 / >80 | curveNFText → Uni.uDecideCurveNF 73% ; curveNFText → Uni.uDecideCurveNF 30% |

Read by cause (number of (input, mode) pairs of 135 sampled): `a161Run → uSearchAns` 12 (the
search of `uDecideS` rerun by a161 on a reading), `towerAnti → gaussM` 9 (default mode: the
tower antiderivative's linear algebra, then the 16 s clock), `depDecide` 7, `TRX.rxDecide` 9
(this work), `rexDecideN` 5, `frontNKLogPShow` (a193) 8, `frontSqrtAutoShow`/`frontRootAutoShow`
6, `SPX.spxList`/`spxF` (a102) 5, `rpGate` (a133) 4, `runRadTower` 3, `dTrigN` 4, the rest one
or two each. In default and `--total` most of the entries at 16–18 s and 26 s are clocks
(the 16 s limit; the 26 s are that limit followed by a late route under its own clock,
which a217 moved beside the others), not computation.

### Profiling recipe on the VM
`/usr/bin/perf` does not match the kernel; `perf_event_paranoid` is 4:
`sudo -n /usr/lib/linux-tools-6.8.0-60/perf record -F 49 --call-graph dwarf,24576 -o f.perf -- rtb --ref "…"`,
then `perf script --no-inline -i f.perf -F ip,sym | fold.py` (folded stacks; without
`--no-inline` `addr2line` takes minutes), `q.py f.folded incl|children|parents SYMBOL`, and
`cli.py f.folded` for the distribution over the chain of `RTB.CLI.*` frames. The scripts are in
the scratch directory of a225.

### Left
* w502 over 5 s and n233 far over on the VM; w466 held at the 5 s of `RTB_MSX` (above).
* `NE.findSX`/`idCheckA` (`flagsA`, `flagsA1`, `fl0`: the same closure trap, 6–12 % of w502).
* `AP.propOf` called directly by `APD.apRunP`, `UnifiedIndepNZ`, `UnifiedAntiPrint` still uses
  the slow `termD` (only `apProps` is replaced).
* None of the other causes of the list above was worked on.

## Follow-up a233 (2026-12-24): the exponential written as a curve — a decision in the variable `θ` (`y where y³ + y = x + eˣ`)

(Continues `notes/survey208.md`, after the a223 section: a223's "not done" items 1–3, scope-round10
T4. Files: `Mixed/ThetaStruct233.lean`, `Mixed/ThetaIrr233.lean`, `Mixed/ThetaDec233.lean`,
`Mixed/ThetaTower233.lean`, `Mixed/ThetaRead233.lean`, `CLI/Th233.lean`, one hunk of `Main.lean`.
They import a223's `Mixed/ExactLin223.lean`, `Mixed/ExactRead223.lean` and `CLI/EC223.lean`, not
a223's `Main.lean` hunks. Built and measured on the Hyperstack VM in `/ephemeral/src/rtb-a233`,
sources of faf1f18 plus a223's four modules; the VM had a load of 40–65 on 32 cores during the whole
session, so the times are upper bounds.)

### The setting

Tower `F₀ ⊆ … ⊆ F_m = K`, top generator `t = exp(a)` (`t′ = η t`, `η = a′ ∈ K`), curve
`A₀(Y) + c₁ t = 0` with `A₀ ∈ K[Y]`, `c₁ ∈ K` nonzero. Then `t = P(θ)`, `P = −A₀/c₁`, `θ` is
transcendental over `K` (a223: `hyp_of_chk`), `L = K(θ)`, and `θ′·Gd(θ) = Gn(θ)` with
`Gd = P_Y`, `Gn = η P − P^D` (a223's `L223.gd`, `L223.gn`). On `K[X]` put
`Δ = Gd·(coefficientwise ′) + Gn·d/dX` (`Th233.dl`): `(g(θ))′·Gd(θ) = (Δ g)(θ)` and
`Δ P = η Gd P`. Everything is done in `K[X]` with `Δ`; `t` is never used again.

### The structure theorem (`Mixed/ThetaStruct233.lean`)

* `Th233.dvd_of_darboux`: if `Gd`, `Gn` are coprime and `y′ = jηy` has no solution in `K` for
  `j ≥ 1`, an irreducible `q` with `q ∣ Δq` divides `P`. (At a root `β` of `q` in the algebraic closure,
  `Gd(β) ≠ 0` and `β′ = Gn(β)/Gd(β)` (`root_deriv`), so `P(β)` is an algebraic solution of
  `y′ = ηy`; a nonzero one would give a nonzero solution of `y′ = jηy` in `K`, `alg_hom_zero`.) So the special primes are
  the factors of `P`: the places above `t = 0`.
* `Th233.liouville_theta`: in the fraction field with `Δ`, with a single monic irreducible `q₀ ∣ P`
  and `Δq₀ = q₀Λ₀`: `G = ∑ cᵢ Δuᵢ/uᵢ + Δv`, `G` a polynomial, gives `v = w ∈ K[X]` and
  `G = Δw + Gd·∑ cᵢ eᵢ′/eᵢ + γ Λ₀` (`eᵢ ∈ K`, `γ′ = 0`). Proof: at a normal prime `q` (`q ∤ Δq`) a
  pole of `v` of order `k` gives one of order `k + 1` of `Δv` that nothing cancels (`regular_special`
  does the same at `q₀`, where the order stays `k` and the leading coefficient solves a homogeneous
  equation), and the residue `∑ cᵢ ord_q(uᵢ)` at `q` must vanish.
* **`Differential.theta_liouville`**: the same for an ambient differential field `L ⊇ K`, `θ ∈ L`
  transcendental with `θ′·Gd(θ) = Gn(θ)`, `(P(θ))′ = η P(θ)`, `P = p q₀^μ`: a Liouville form of
  `Fp(θ)` with `uᵢ, v ∈ K⟮θ⟯` and constants `cᵢ ∈ K` gives
  `Gd·Fp = Δw + Gd·C(∑ cᵢ eᵢ′/eᵢ + γ (η − p′/p)/μ)`.
* `Th233.rde_of_form`, `const_of_form`, `top_ratio`, `natDegree_le_of_dl`: for
  `G = Δw + Gd·C(r)`, `deg w ≤ deg G − deg Gd` unless `w` is constant, the coefficient `wᵢ` solves
  `b′ + i·(Gn_{ν+1}/Gd_ν)·b = (G − Δ(higher terms))_{ν+i}/Gd_ν` and
  `Gn_{ν+1}/Gd_ν = (η − pₙ′/pₙ)/n` (`ν = deg Gd = n − 1`, `pₙ` the leading coefficient of `P`): the
  homogeneous equation has no solution (it would give one of `y′ = iηy` after the `n`-th power), so
  each `wᵢ`, `i ≥ 1`, is unique.

### Irreducibility (`Mixed/ThetaIrr233.lean`)

**`Th233.irr_const_add_x`**: `k` a field, `K = k(x)` (`x` transcendental, every element a quotient
of polynomials in `x`), `α ∈ k[Y]` monic of degree ≥ 1, `d ≠ 0`: `α(Y) + d·x` is irreducible in
`K[Y]`. (`α(Y) + d X ∈ k[X][Y]` is primitive; exchanged it is `d X + α(Y) ∈ k[Y][X]`, of degree one
with a unit leading coefficient, irreducible; Gauss's lemma.) This is what makes the answer hold
for every field of constants: the constant term of `α` absorbs `c`.

### The decision (`Mixed/ThetaDec233.lean`, `Mixed/ThetaTower233.lean`, `Mixed/ThetaRead233.lean`)

* `T233.thGate` (codes): `c₁ ≠ 0`, `Gd ≠ 0`, a Bezout identity for `Gd`, `Gn` (proposed, checked),
  `deg P = n ≥ 1`, the denominator of the integrand free of `Y`; `thLoop` for `i = deg … 1` asks the
  solver `slv` for `wᵢ`; `thFin` checks `Gd·Fp − ΔW = Gd·r` exactly and returns `(W, some r)`, or
  `(W, none)` when the loop stopped or the remainder is not of that form.
* **`T233.th_E`**: `some (W, some r)` ⇒ `f = (W(θ))′ + r` (no hypothesis on the solver).
  **`T233.th_form`**: if `slv` refuses only when the equation has no solution, `P = κ q` with `q`
  monic irreducible and `κ` a nonzero constant, and `f` has a Liouville form over `K⟮θ⟯`, then the
  answer is `some (W, some r)` and `r = b₀′ + ∑ cᵢ eᵢ′/eᵢ + γη` over `K`.
* Over the tower: **`thT`** with `slvT` = `prdeC` on `⟨(i/n)·a, [(−i/n, pₙ)]⟩` (`slvT_none`:
  `MSpecs.rde`); `MTower.thT_E`; **`MTower.thT_nec`** — an elementary integral of `f` over the tower
  extended by `θ` (`T.exists_lift`, `liouville_strong` over `F_{m+1}⟮θ⟯ = F_m⟮θ⟯`) gives
  `some (W, some r)` with `HasElementaryIntegral r` (the term `γη = (γa)′`); `thT_not`, `thT_iff`,
  **`thT_decides`** (`elMWFR` on `r` as a code of level `m + 1`), `thT_pos`.
* The gate for N, `thIrr`: level 0, the base a line, `P = κ(α(Y) + c + d·x)` read on the codes
  (leading coefficient nonzero, coefficients of `Yʲ`, `j ≥ 1`, of derivative zero, constant term
  with a nonzero derivative and a zero second derivative); **`MTower.thIrr_spec`**.
* **`Front.frontThG`**, **`frontThG_sound`**, `frontThGLine_sound`: the coefficients as typed
  (`EE` lists, a223's `nkR_vals`); `HasElementaryIntegral (∑ eⱼθʲ / ∑ dⱼθʲ) ↔ b = true` for every
  root `θ` generating the field, for every display function.

### The command line

`a233ThetaText` (`CLI/Th233.lean`) reads the input with a223's `a223Read`, asks for one node
`exp(a)` and a denominator without `y`, and prints `W(y)` and the pieces of `∫ r` or the N answer.
`Main.answer` calls it after a211's route when the lines so far start with `unsupported`,
`outside the class` or `no answer` and the input has one ` where `: own thread, `RTB_MS233`
(5000 ms; `--no-limit`: none). No answered input changes; a refused `where` input pays the reading
(`a223Read`) and, with one exponential node and no `y` in the denominator, the decision itself
(the refusals of the table below: same times as before within the noise of the loaded VM).

| input (`where y^3 + y = x + exp(x)` unless stated) | before | after (VM) |
|---|---|---|
| `y` | unsupported, 0.3 s | N, 0.34 s |
| `y^2` | unsupported | N, 0.35 s |
| `x*y` | unsupported | N, 0.32 s |
| `y/x` | unsupported | N, 0.30 s |
| `exp(x)*y` | unsupported | N, 0.35 s |
| `y where y^5 + y = x + exp(x)` | unsupported | N, 0.37 s |
| `y where y^3 + y = x + exp(x^2)` | unsupported | N, 0.30 s |
| `y where 2*y^3 + y = x + exp(x)` | unsupported | N, 0.31 s |
| `y*(1 - exp(x)) + x^2*exp(x) where y^3 + y = x - exp(x)` | unsupported | E, 0.45 s |
| `y^6 + 2*y^4 + y^2 - 2*x*y^3 - 2*x*y` (`= e^{2x}`) | unsupported | E, 0.9 s |
| `y/x where y^3 - y*exp(x) = x` | unsupported, 0.4 s | unsupported, 0.4 s |
| `y where y^3 + y^2 = x^2*exp(x)` | unsupported, 0.3 s | unsupported, 0.3 s |

Hand check of the flagship: `P = θ³ + θ − x`, `Gd = 3θ² + 1`, `Gn = θ³ + θ − x + 1`. For `f = θ`:
the top equation gives `w₁ = 3` (`Δ(3θ) = 3θ³ + 3θ − 3x + 3`, `Gd·θ = 3θ³ + θ`), the remainder
`−2θ + 3x − 3` is not `Gd·r`: N.

### What is not done

1. `y³ − y eˣ = x`: the coefficient of `t` has `Y`, `t = (θ³ − x)/θ` is a rational function of `θ`;
   the special primes are then the factors of numerator and denominator of `t` (two places at
   infinity of the curve over `t`), and `liouville_theta` needs the form with several special
   primes and their relation `∑ μ_q Λ_q = η Gd`. Not written.
2. `y³ + y² = x² eˣ`: `P = (θ³ + θ²)/x²` has two prime factors `θ`, `θ + 1`: the Liouville form has
   `γ₁Λ₁ + γ₂Λ₂` and the Risch equations at the top are the same, but the final step is a problem
   in two constants. Not written. Both inputs stay the fast refusals they were.
3. `y` in the denominator of the integrand: the Hermite reduction at the normal primes of `K[θ]`
   under `Δ` and the residue criterion (Rothstein–Trager in `θ`), and the polar part at `q₀`.
   `liouville_theta` is stated for a polynomial `G` only.
4. "Not elementary" above level 0, over a base curve that is not a line, or for `P` not of the form
   `κ(α(Y) + c + d x)`: `th_form` and `thT_nec` are proved for any level with the irreducibility of
   `P/κ` as a hypothesis; only the certificate is missing (`thIrr` is `false` there, so the tool
   gives "elementary" answers only, by `thT_pos`). Without irreducibility the Risch equations of
   `rde_of_form` are still forced (they do not use it), so an N at a refusal of the solver could be
   proved for every `P` from a version of `liouville_theta` with several special primes and a
   degree bound on `∑ γ_q Λ_q`; not done.
5. `Gd`, `Gn` not coprime (the gate refuses), a curve of degree ≥ 2 in `t`, a logarithm on top
   (a193's front end decides `y where y^3 + y = x + log(x)`; `Δ P = η Gd` there, no special prime).
6. The two-node case (w022): not started.

<!-- a231: continues notes/survey208.md (rows 270–285, "trigonometric functions of these
arguments") and a198's section of notes/survey194.md (line 779). Append to notes/survey208.md. -->

## a231 — T5: trigonometric functions of tower arguments, the N side

### What was missing

The trigonometric deciders up to a211 read `sin u`, `cos u` through `t = exp(i u)` and then need
a decider of the read expression. The available ones take `u` a polynomial in `x`
(`tDecide`…), `u ∈ ℚ(x)[t₁]` with ONE generator (`tDecideAE`, shapes `expArgExp`/`expArgPrim` of
`Tower.decide3`), or produce only "elementary" (a211's exact derivatives). An argument in two or
more generators (`exp(x) + exp(x^2)`, `x log x + exp(x)`) had no decider at all, so every
non-elementary input of that kind was refused.

### The decider

*Complex coefficients without a new tower.* `MTower Fc ks Cc L` is coded over ℚ; `i` is a
constant of the field (`Cc = constants L` in `natTower_aux`, which makes no assumption on the
constants), but no code has the value `i`. `CField.cplx` (`Mixed/CplxModel231.lean`) makes a
computable model of the same field on pairs of codes, `(a, b) ↦ sem a + κ sem b`, valid as soon
as `sem a + κ sem b = 0 → sem a = 0 ∧ sem b = 0`; for a tower that is `MTower.pair_inj`
(`Mixed/TrigTopCore231.lean`): a relation `a + κ b = 0` with `b ≠ 0` would make `κ = −a/b` a
constant in the image of the codes, i.e. a rational number (`mrel_complete`/`hom_const`), and
`κ² = −1` has no rational solution (`no_rat_sqrt`).

*The Risch equation at the top level.* For `g = i n u′`, of degree `≥ 1` in the last generator
`θ` (so there is no cancellation: `deg(g y) > deg(y′)`), and `c = A/D` with coefficients in the
level below: `rdeTop` (`Mixed/TrigTopEq231.lean`) is `GPoly.rdeNC` — division from the top —
for `θ` a logarithm (`rdeP`), and the same after splitting the powers of `θ` for `θ` an
exponential (`rdeE`, `Mixed/TrigTopRde231.lean`). `MTower.rdeTop_iff`: a solution exists in
`F(k+1)` iff `rdeTop` returns one. (The generic statements `rdeP_sound/complete`,
`rdeE_sound/complete` are for any `CField` model.)

*The level `t = e^{iu}`.* `MTower.trigTop_sound` (`Mixed/TrigTopDecide231.lean`): for a tower of
height `k + 1`, `τ′ = κ u′ τ`, `L = F(k+1)(τ)`, and an answer `trigTopD … = some b`,
`HasElementaryIntegral (c₀ + Σ (Aⱼ/Dⱼ) τʲ) ↔ b = true`. Proof: `expGen_decides` (a generic
exponential level over any base, `Mixed/ExpGen.lean`) with the transcendence of `τ` and the
absence of new constants from `hom_const` applied to the certificate `indepOK`; the term without
`τ` by `elM` (`elM_decides_any`).

*Expressions.* `lau` (`Mixed/TrigTopLau231.lean`) normalises an expression of `Uni.UE` to a
Laurent polynomial in `τ = exp(κ b)` with coefficients `re + κ im` (`lau_val`); `trigTopU`
(`Mixed/TrigTop231.lean`) compiles `b`, the coefficients and the constant term in the natural
tower of the nodes (`toEEt`, `comp`), requires the denominator of `b` in the last generator to
be constant (`bPoly`) and the imaginary part of the constant term to be zero as a code
(`GPoly.isZero` on its numerator, proved), and calls `trigTopD`.
`trigTopU_ok : UOK (trigTopU b pre N)`. On `sin`, `cos`: `tDecideTop_spec`
(`Mixed/TrigTopSpec231.lean`, through `runTrigG_spec`).

*Tool.* `a231TrigTopText` (`CLI/Trig231.lean`): the input as a211 reads it (`exp(k b)` as
`exp(b)^k`; the reading and its germ-field line printed), each node of the argument tried as the
last generator (the other nodes first, by `pre`), `N = 12` for `elM`. One hunk of `Main.lean`
after a211's (and after a231b's), on lines "unsupported"/"outside the class"/"no answer", only
when the syntactic gate `a231GateS` passes, in its own thread for at most 2.5 s.

### What it decides, and what it does not

Decided (see `newvectors.txt`; all refused before in the four modes): `sin(exp(x)+exp(x^2))`,
`sin(x*log(x)+exp(x))`, `sin(log(x)*exp(x))`, `cos(x*exp(x)+log(x))/x`, `sin(exp(x)+log(x))^2`,
`sin(log(log(x))+exp(x))`, `sin(exp(exp(x))+log(x))`, `sin(exp(x)+log(x))/(exp(x)+1)` — N; and
three exact derivatives that a211's proposer does not find — E.

Of the targets of T5 (survey208:270–285): t018 and r4004 are decided by the two cheap readings
(a231b, below). None of g020, o034, o040, o049, w148, w157, w175, w177, o048, t081, w140, w176
is decided by this decider: they are radicals of trigonometric functions (o034, o040, o049, w148,
w157, w175, w177, o048: the radical is over the level `τ`, a curve over the tower — a220/a222's
side), a quotient in two different arguments (w140, w176), `tan` of `log(x²+1)/2` as one fraction
(t081: a denominator in `τ`), or `sin` of an argument with a square root (g020). The decider
covers the case stated in the task that had no decider — `u` in several generators — for
Laurent polynomials in one `τ`.

Not covered, in order of expected value:
1. **Denominators in `τ`** (`tan(u)`, `1/(cos u + 2)`): needs the Hermite/residue part at the
   level `τ` over the pair model (the generic `expGen` has it only for Laurent polynomials).
2. **Several trigonometric arguments** (`sin(exp(x)+exp(x^2)) + cos(x*log(x))`, w140): each
   `e^{iu_j}` a level over the previous ones; the pair model would have to be iterated (the
   coefficients of the second level are no longer in a real tower).
3. **`u` not a polynomial in the last generator, or `u′` of degree 0 in it**
   (`sin(log(x + log(x)))`, `cos(log(x^2+1))·exp(x)` with `θ = exp x`): the cancellation /
   non-polynomial cases of the Risch equation over the pair model. (`u = log v` alone is
   `τ = v^i`, decided before by `tDecideAE` for one generator.)
4. **Two slow non-answers** found while testing (derivatives with `1/(x²+1)` coefficients over
   `x log x + exp x`, and with `log(x)^3` over `exp(x) log x`; `work/cand2.txt` lines 5, 7): the
   route does not finish in its 2.5 s (it did not finish in 15 minutes interpreted); cause not
   identified (suspect: `elM` on the constant term or coefficient growth in `rdeNC` over
   fractions). They were not instant refusals before (2.5 s and 4.3 s) and now take about 2.5 s
   more.

### a231b: the two cheap readings

* t018, `tanh(log(x) + 1)*tanh(2*log(x) + 2)/x`: `exp(k log x + c) = e^c x^k`.
  `Uni.llDecide_spec` (`Mixed/LogLin231b.lean`): every node without `x` or `exp(k log x + c)`,
  `k` an integer ⇒ the value is in `K(x)` ⇒ elementary. No `Gen` hypothesis.
* r4004, `cos(3*x + 2)^3/sin(6*x + 4)^(11/2)`: the base `3x + 2` from `polyBase`, `sin(k b)`,
  `cos(k b)` written by `csT k` (`csT_val`), then `Uni.subTXG` (`subTXG_spec`). The
  identification of `sin(k u)` with the addition formula is not inside the theorem; it is stated
  on the answer line (as `PE.toTE` does for `k x`).

## Follow-up a241 (2026-12-24): several places above the exponential in the decision in `θ` (`y where y³ + y² = x² eˣ`); a219's exact part moved last

(Continues `notes/survey208.md`, after the a233 section: a233's "not done" item `y³ + y² = x² eˣ`,
and a219's note on `2log(x)/(x(3y²+1)) − 2log(x)/(x(3y²+1)(y−1)²) where y³+y=log(x)²`. Files:
`Mixed/ThetaStruct241.lean`, `Mixed/ThetaDec241.lean`, `Mixed/ThetaTower241.lean`,
`Mixed/ThetaRead241.lean`, `CLI/Th241.lean`, `Mixed/FrontNK241.lean`; hunks of `CLI/NK219.lean`,
`CLI/Where202.lean`, `Main.lean`. Built and measured on the Hyperstack VM in
`/ephemeral/src/rtb-a241`, sources of 05ba615; the VM had a load of 45–77 on 32 cores during the
whole session (the whole-library build ran beside), so the times are upper bounds.)

### The setting

a233: on a curve `A₀(y) + c₁ t = 0`, `t = exp(a)` the top generator of the tower, `c₁` free of
`y`, a root `θ` is transcendental over the field `K` below `t`, `t = P(θ)` with `P = −A₀/c₁`,
`θ′ = Gn(θ)/Gd(θ)`, and `Δ = Gd·D` is a derivation of `K[θ]`. The primes `q` of `K[θ]` with
`q ∣ Δq` (the special primes) are the factors of `P`: the places above `t = 0`. a233 decided the
case of one such prime. Here `P = p ∏_j (Y − a_j)^{μ_j}` with the `a_j ∈ K` distinct: `k`
rational places above `t = 0`.

### The Liouville form with a family of special primes (`Mixed/ThetaStruct241.lean`)

`Th241.liouville_theta_multi`, `Differential.theta_liouville_multi`: with a finite family `q_j`
of pairwise non-associated primes, `Δq_j = q_j Λ_j`, every prime dividing its `Δ` associated to
one of them, and `Gd`, `Gn` coprime, an elementary integral of `Fp(θ)` over `K(θ)` gives

  `Gd·Fp = ΔW + Gd·C(∑ cᵢ eᵢ′/eᵢ) + ∑_j C(γ_j) Λ_j`,  `W ∈ K[θ]`, `eᵢ ∈ K`, `γ_j′ = 0`.

The proof is a233's (normal primes carry neither pole nor residue; `regular_of_poly`,
`poly_special`), with the logarithmic derivative of a unit of `K[θ]` localized at the special
primes written `∑ n_j Λ_j/Gd + e′/e`. The Risch equations for the coefficients of `W` are those
of a233 with a remainder of degree `≤ ν` (`rde_of_formE`, `const_of_formE`).

### The decision (`Mixed/ThetaDec241.lean`, `Mixed/ThetaTower241.lean`)

* `thGateR`, `gateR_spec`. a233's gate asks `Gd = ∂_Y A₀` and `Gn` coprime; when `P` has a
  multiple root they share `∏ (Y − a_j)^{μ_j − 1}`. The gate divides both by a proposed common
  factor `g` (the Euclidean algorithm), checks `Gd₀ = g·Gd`, `Gn₀ = g·Gn` and the Bezout identity
  of the quotients. `θ′ Gd(θ) = Gn(θ)` follows since `g(θ) ≠ 0`. `ν = deg Gd = k − 1`.
* `mGate`, `mGate_spec`. Proposed: the roots with multiplicities, `Λ_j = Δ(Y − a_j)/(Y − a_j)`
  (a division, checked by multiplication), and for `r < k − 1` a linear form `ℓ_r` on the
  polynomials of degree `≤ ν` with `ℓ_r(Gd) = 0`, `ℓ_r(Λ_j) = δ_rj` for `j < k − 1` (Gauss–Jordan
  on the `k × k` matrix of `Gd, Λ_0, …, Λ_{k−2}`, checked entry by entry). Checked also:
  `P = pₙ ∏ (Y − a_j)^{μ_j}`, the `a_j` distinct, `μ_j ≥ 1`, and the relation
  `∑ μ_j Λ_j = Gd·(η − pₙ′/pₙ)`.
* `thFinM`. After a233's loop, `R = Gd·Fp − ΔW` has degree `≤ ν`. A Liouville form gives
  `R = Gd·ρ₀ + ∑_j γ_j Λ_j`; the relation removes `Λ_{k−1}`, so `γ_r − (μ_r/μ_{k−1}) γ_{k−1} =
  ℓ_r(R)` — a constant — and `R − ∑_{r<k−1} ℓ_r(R) Λ_r = Gd·ρ`. The function checks both
  (`finOK`) and returns `ρ`; `th_formM` shows that a Liouville form forces these checks and makes
  `ρ = b₀′ + ∑ cᵢ eᵢ′/eᵢ + g (η − p′/p)`, which has an elementary integral over `K`
  (`g a − g log p`). `th_EM`: conversely an answer is the identity
  `f = (W(θ))′ + ρ + ∑ γ_j (θ − a_j)′/(θ − a_j)`.
* Over the tower: `thTM`, `MTower.thTM_E`, `thTM_suff`, `thTM_form`, `thTM_nec`, `thTM_not`,
  `thTM_iff`, `thTM_decides` — a233's proofs with the new form; no irreducibility gate is needed
  (the factors are linear). Any level `m`, any base curve; the command line reads level 0.

### The command line (`Mixed/ThetaRead241.lean`, `CLI/Th241.lean`)

`frontThM` (`frontThM_sound`, `frontThMLine_sound`) takes the roots as expressions. `P241.roots`
(unverified) finds them over `ℚ(x)`: the equation made monic in `z = lc·y`, its squarefree part
specialized at an integer point where it stays squarefree, the rational roots there
(`CPoly.ratRootsQ`) lifted as power series to the degree bound and shifted back; kept when
`C(z) = 0` exactly, multiplicities by derivatives; `none` unless the multiplicities add up to the
degree. The hook is a233's (`RTB_MS233`), `a241ThetaText` after `a233ThetaText`.

An elementary answer prints `W(y) + ∑ γ_j log(y − a_j) + ∫ρ`. Its tag says "decision": `thTM_E`
states the existence of the constants, not that they are the printed ones (they are computed by
the same function, `gamC`; a statement naming them would make the tag "decision and
antiderivative" true — not done). The benchmark therefore counts these four vectors under
"elementary certified without its antiderivative".

### a219's exact part after a Hermite reduction (`Mixed/FrontNK241.lean`)

a219 reported `2log(x)/(x(3y²+1)) − 2log(x)/(x(3y²+1)(y−1)²) where y³+y=log(x)²` as a refusal
turned into a wait: after the Hermite step the remainder reaches a189's exact part, 8–15 s then.
At 05ba615 on the VM the input is answered "elementary" in 7.1 s by that route (default mode,
load 60), so the wait is no longer observed; the route still has no clock and runs before the
routes of a210. `frontNK241` is `frontNK219` with `nkHerm` called at `oη = none` (no a189 route
after a Hermite step; the trace test and the residue criterion stay), proved sound and valid by
a219's proofs (`nkHerm241_spec`, `frontNK241Line_sound`, `frontNK241Line_valid`). Under the time
limit `whereF` uses it; when the gate of a189's route holds on the remainder the refusal carries
the words `was left for last`, and if no later route answers, `Main` runs `a219NKText` whole in
its own thread for `RTB_MS241` (10000) ms. Measured (default mode, base → new): the input above
7.1 → 4.3 s (now by `a218DrvText`); `log(x)(2log(x)(y−1)² − 2)/(x(y−1)²(3y²+1)) + y/x where
y³+y=log(x)²`, which only the exact part decides, 7.3 → 9.7 s; refusals with a Hermite step
(`1/(x(y−1)²) where y³+y=log(x)²`) 3.4–3.9 s both. Dropping the last run would refuse the second
input in 2.8 s (measured on an intermediate build); it was kept so that no answer is lost.

### Not done

1. `y³ − y eˣ = x`: `t = (y³ − x)/y` is a rational function of `y`; the structure theorem has
   the hypotheses for it (`hsing`, `hpoly` are abstract) but the gate, the loop and the degree
   bounds of a233 assume `c₁` free of `y`.
2. Roots of `P` outside `K` (special primes of degree `> 1`): needs irreducibility certificates
   over `K` at every level (a233's `thIrr` covers one shape at level 0).
3. Integrands with `y` in the denominator; two nodes (w022); the ramified and infinite places of
   a219's list. Not started.
4. `P241.roots` has no completeness proof (a root that it misses is a refusal, not an error).

<!-- a240: continues notes/survey208.md (rows "trigonometric functions of these arguments") and
a231's section. Append to notes/survey208.md after a231's section. -->

## a240 — R11-6: products of sines and cosines of different arguments; the slow equations

### What was missing

a231 decides a polynomial in `sin u`, `cos u` of ONE argument `u` in several generators of a
tower. A product such as `sin(exp(x))*cos(exp(x^2))` or `sin(x*log(x) + exp(x))*cos(exp(x))`
has two arguments; the older multi-argument deciders (`tDecideN`, `tDecideXBC2`, `trigDep`, …)
take arguments polynomial in `x` and at most one exponential. Such products over a tower with
two or more generators in the arguments were refused. And two exact derivatives inside a231's
class needed 37 s and more than 100 s ("performance hole", cause not identified in a231's
report).

### Several independent exponentials (`Mixed/MultiExp240.lean`, no tower in it)

`F₁` a differential field inside `E`, constants `C`; a chain `l = [(τ_1, η_1), …, (τ_r, η_r)]`
with `τ_s ≠ 0`, `τ_s′ = η_s τ_s`, `η_s = b_s′`, `b_s ∈ F₁` (`Good`), independent: for every
integer vector `m ≠ 0` the equation `z′ = (m·η) z` has no solution `z ≠ 0` in `F₁` (`Indep`).
`chain F₁ l = F₁(τ_1, …, τ_r)`, `mon l m = Π τ_s^{m_s}`, `om l m = m·η`.

`RTB240.liouP`: if `Σ_{m ∈ S} a_m τ^m = Σ c_i u_i′/u_i + v′` with `a_m ∈ F₁`, `u_i`, `v` in the
chain and constants `c_i`, then for every `m ∈ S`, `m ≠ 0`, there is `y ∈ F₁` with
`y′ + (m·η) y = a_m`. Induction on `r`: over `K = F₁(τ_2, …, τ_r)` the first exponential `τ_1`
is transcendental with no new constant (from `Indep`, `chain_derivClosed`), the exponential
Liouville step (`Liouville/StepExponentialLaurent`) gives, for every power `τ_1^j`, an element
`w_j ∈ K` with `w_j′ + j η_1 w_j = (coefficient of τ_1^j)`, which is a sum of the same kind in
`r − 1` exponentials with the right-hand side `v′` replaced by a Risch equation — the induction
statement is therefore `rdeP` (an equation `y′ + g y = Σ a_m τ^m` with `g ∈ F₁` solved in the
chain ⇒ every `y′ + (g + m·η) y = a_m` solved in `F₁`), proved with the Laurent structure of the
solutions (`laurent_rde_structure`: a solution in `F(t)` of `y′ + g y = A(t)/tⁿ` is a Laurent
polynomial and the equation is the identity of the coefficients). The converse (solutions ⇒
elementary) is the explicit antiderivative `Σ y_m τ^m`.

### The tower decider (`Mixed/TrigMulti240.lean`, `TrigMultiDecide240.lean`)

`trigMultiD k bns c0 terms fast N`: `bns` the polynomials `u_s` in the last generator, `terms`
the `(m, A_m, D_m)`, coefficients pairs of codes (a231's `CField.cplx`). Checks: `indepM` (no
rational relation among the `u_s′` and the derivatives of the generators involves a `u_s′`, by
`mrel`: this gives `Indep` for every integer vector, not only for the monomials that occur),
`mtermsOK` (the `m` distinct, nonzero, `degOK` for `m·u`: `(m·u)′` of positive degree in the
last generator), the tower certificate. Answer: all `rdeTopB … (m·u) 1 A_m D_m` succeed, and
`elM` on `c₀`. `MTower.trigMulti_sound`: the answer is `HasElementaryIntegral` of
`c₀ + Σ (A_m/D_m) τ^m` in `F(k+1)(τ_1, …, τ_r)`. The unified-language layer
(`TrigMultiLau240.lean`: Laurent polynomials in several variables with `UE` coefficients and
their value; `TrigMultiU240.lean`: `trigMultiU_ok : UOK`) and `tDecideMulti_spec` (through
`Uni.runTrigN_spec`, the existing reading of the sines and cosines of the multiples of several
bases) follow a231's files line by line.

### The slow equations (`Mixed/NormOps240.lean`)

Cause of the hole: `rdeTop` runs `GPoly.rdeNC` with the operations of `(MO k).cplx`, whose
additions and multiplications of fractions never divide by a gcd (`COps.monomial`); with a
denominator such as `x² + 1` or a coefficient `log(x)³` the fractions double at every step of
the division. `MON`: the same operations followed by `GPoly.redFrac` at every level
(`COps.normalizeBy`); `rdeTopN`: `rdeTop` with them. No second correctness proof of the
operations is needed for the decision: `GPoly.rdeNC_isSome_congr` — two models of the same
field with the same semantics succeed on the same inputs, because `rdeNC` is sound and complete
in each — gives `rdeTopN_isSome` and `rdeTopN_iff'`. Measured in the tool (VM, load about 60):
one term 20.4 s → 0.34 s; the input of more than 100 s: about 1 s per term. But the reduced
loop is SLOWER on small data with many terms (a231's vector with `exp(x) + exp(x^2)` and
`log(x)`: 17 s against 2.8 s): the gcds cost more than they save. `rtb` therefore runs the two
solvers in two threads and takes the first answer (`a240Race`; `rdeTopB_iff'`: either flag is a
theorem). A thread left running is reported to `Main` (`late`), which then leaves by
`IO.Process.exit` — without that the `--ref` and `--nocert` modes waited for the slow thread.

### What is still refused (probes, all 0.3–0.7 s before and after)

* a monomial with `(m·u)′` of degree 0 in the last generator, for every choice of the last
  generator: `sin(exp(x) + log(x))*cos(exp(x))` (the monomial `exp(i log x) = x^i`, which is
  integrable: the equation lives in the field below and needs the Risch equation there, down
  to `ℚ(i)(x)`); `sin(exp(x) + log(x))*cos(2*exp(x))/x` (`indepM` asks independence of the
  bases themselves; `2(e^x + log x) − 2e^x` is low). The descent lemma for a logarithm on top
  (`prim_rde_low`: a solution in `F(t)` of `y′ + g y = c`, `g, c ∈ F`, gives one in `F`) is
  written but not compiled (`wip/MultiExp240-descent-wip.lean`, not in the diff); the missing
  part is the solver in the lower field and the base case.
* arguments with an integer relation that are not multiples of one another:
  `x*sin(x*log(x)) + sin(x*log(x) + exp(x))*cos(exp(x))` (bases `a`, `b`, `a − b`): the reading
  `UTN` takes each argument as a multiple of ONE base.
* `tan(exp(x) + log(x))`, `1/(cos(exp(x) + log(x)) + 2)` (denominators in `τ`),
  `sin(log(x + log(x)))`, nested sines other than the shapes of `tqChain`, more than three
  bases or four nodes (gate).
* The 12 survey ids that a231 left (g020, o034, o040, o049, w148, w157, w175, w177, o048, t081,
  w140, w176): still refused, unchanged — radicals of trigonometric functions, quotients with
  trigonometric denominators, `tan(log(x²+1)/2)`. None is a Laurent polynomial in independent
  `e^{iu}` over a real tower.
* Speed: three generators deep (`exp(exp(x))` with `log(x)` and a coefficient `x`), an exact
  derivative needs 22–35 s, beyond the 2.5 s budget (the N side of the same shape: 2.6 s).

## a243: the slow inputs of the radical routes grouped by cause; rational arithmetic and one more flag table

(This section continues `notes/survey208.md`, after the section of a225. It is written against
05ba615. All times are from the Hyperstack VM, 2.5–3 times slower than the Mac mini and loaded at
30–60 on 32 cores during the work: read them as ratios. Before/after times come from interleaved
runs — the two executables on the same input one after the other — so the load is shared.)

### The inputs and the method
200 inputs (`a243/work/slow_in.txt`): the 190 of the tables of a225 (survey194 and survey208
inputs that needed more than about 1 s in some mode) and ten from the reports of a220, a222, a229
(w466, w502, n233, o031, `sqrt(x+sqrt(x^3+1))` and two more nested radicals, two moving poles,
r1300). At 05ba615, 40 s cap: 55 of them need 5 s or more in the default mode (27 stop at the
16 s clock without a decision), 55 with `--ref` (32 need 15 s or more, 21 do not end in 40 s).

Each input over 5 s was profiled in the default mode and with `--ref` (`perf record -F 49
--call-graph dwarf`, 88 usable profiles), and the samples were attributed twice: to the entry of
`CLI/Parse.lean` that leads to them (the route), and to the project function nearest the leaf
with the library function under it (the cost). The second view is the useful one: the routes
differ, the costs are few.

### The causes (88 profiles; a profile counts for a cause at 15 % of its samples or more; the
### groups overlap)

| cause | profiles ≥ 15 % | ≥ 30 % | where | state |
|---|---|---|---|---|
| arithmetic of `ℚ` in the normal forms of radicals: `LD.pmul`, `LD.redP`, `LD.mred`, `LD.insH` (`Rat.mul`, `Rat.add`, `Rat.pow`: a gcd of big integers per operation) | 38 | 22 | under `TRX.rxDecideF`, `RTX`, `EP211.epDecideL`/`NZ222.epDecideG`, `rpGate`, `NE.idCheck*`, `AX.nf4` | fast paths, proved equal, `@[csimp]` |
| `CPoly.Kron.basisL`, `CPoly.PrimPolyExample.Iη`, `CPoly.add`/`mul` through the generic instances, `Curves.maxLenB`, `SqfFast.sqfQ` | 34 | 24 | the curve routes (`frontSqrtAutoShow`, `frontRootAutoShow`, `uSearchAns`, `kumCertsAll`, `supPtsFront*`) | not changed: 1100–1600 modules of `rtb` depend on these files |
| `gaussM`: Gauss–Jordan modulo a prime, in the proposers `towerAnti` / `towerProp` | 20 | 15 | default mode mostly; `--ref` through `a143Text` | rewritten (untrusted code) |
| the race thread `a222ExactText → NZ222.epDecideG` that does not end | 17 | 9 | refusals that wait for `RTB_MSX` | not changed (its cost is the first row) |
| `AXS.ratM` → `invM`: a modular inverse (31 squarings) of the denominator `1` of every integer constant, at every evaluation point | 15 | 3 | `AP.apRunS`, `AXS` nonzero tests | fast path, proved equal, `@[csimp]`; the same in `Parse.ratM` |
| `a143Text → AP.apRunS` | 9 | 5 | `--ref` | the two rows above |
| `NE.findSX` / `NE.idCheckA`: the flag tables of a context rebuilt at every look-up (the trap of a225, in the search with remainder that a225 did not cover) | 3 | 3 | w177 43–53 %, o048 18 % | tables as values, proved equal, `@[csimp]` |
| others, one to three profiles each: `dTrigN`, `tgChain`, `depDecide → curveRde218`, `rexDecideN`, `totalRNS`, `uDecideKumSR`, `MultiQuad.normK` (fractions not reduced, g025), `SPX.spxList` | — | — | | not changed |

No library function of `ℚ` reaches 15 % in the *leaf* view by itself in any one profile, which
is why it was not seen before: the time is spread over `Rat.mul`, `Rat.add`, `Rat.pow`,
`Nat.gcd`, `Int.ediv` and the GMP calls under them; summed under `LD.pmul`/`redP`/`mred`/`insH`
it is the largest cause.

### The changes

1. **`Mixed/UnifiedLogDeriv.lean`** (the normal forms of polynomials in the atoms; 381 modules
   of `rtb` are compiled after it). New definitions next to the old ones, each proved equal and
   installed with `@[csimp]`, so the compiled code of every caller changes and no theorem does:
   * `LD.qmul a b`: the product of integers when both denominators are `1`, `a` when `b = 1`,
     `b` when `a = 1`, else `a * b` (`LD.qmul_eq`); `LD.qadd` (`LD.qadd_eq`) the same for sums.
     Most coefficients in these normal forms are integers and most factors are `1`
     (`redP` multiplies every coefficient by the factor of the reduced monomial — 97 % of
     its samples were in `Rat.mul` — and that factor is `1` whenever no exponent reaches `n`).
   * `LD.pmulF`, `LD.pscaleF` (`pmul_eq_pmulF`, `pscale_eq_pscaleF`): products with `qmul`.
   * `LD.mredF` (`mredF_eq`, `mred_eq_mredF`): the reduction of a monomial by the relations
     `aⱼⁿ = c`; the old code computed `c ^ (k / n)` (a `Rat.pow`) and a product for every
     exponent, also when `k < n`, where the power is `c⁰ = 1`.
   * `LD.redPF` (`redP_eq_redPF`), `LD.insHF` (`insH_eq_insHF`): the same with `qmul`, `qadd`.
   * `LD.relAT`: the table of relations as an array with its default bound once (the proof
     `relA_eq_relAT` extended).
2. **`Mixed/UnifiedAsinEx.lean`** (251 modules after it): `AX.AXS.ratMF`
   (`ratM_eq_ratMF`, with `invM_one : invM 1 = 1` by kernel evaluation): no modular inverse for
   an integer.
3. **`Mixed/NestXShare243.lean`** (new; imported by `CLI/Parse.lean` only): the search of exact
   derivatives with remainder `NE.findSX` (`nestXCert`, `nestXCertN`) and a221's `nestQCert`
   (`NE.exFindQ`, `NE.idCheckQ`) with the atoms, the base flags and the relations of
   `f.nodes.eraseDups` computed once (a `Thunk`) and the three flag tables as values:
   `NE.findSXF_eq`, `nestXCertN_eq_nestXCertNF`, `nestXCert_eq_nestXCertF`,
   `NE.nestQCert_eq_nestQCertF`, on the pattern of a225's `NestFlagsShare225` (which covered
   `findSC` only).
4. **`CLI/Parse.lean`, untrusted code** (the proposers of `towerAnti`/`towerProp`; what they
   propose is checked by the proved checkers as before): `gaussM` eliminates below the pivot
   only and on the columns from the pivot on, then substitutes back — the same pivots and the
   same solution (free unknowns `0`) as the Gauss–Jordan elimination it replaces, about a third
   of the operations; `ratM` skips the inverse of `1`. Not proved (there is nothing to prove
   about a proposer); tested: the old and the new `gaussM` agree on 340 random systems modulo
   the prime (2–32 unknowns, every rank, 128 of the 300 of the second batch consistent).

### Effect (interleaved runs, 200 inputs, 40 s cap; seconds)

| | default, before | after | `--ref`, before | after |
|---|---|---|---|---|
| sum over the 200 inputs | 1049 | 963 | 1362 | 1265 |
| sum over the inputs decided by both | 476 (152) | 439 | 269 (147) | 217 |
| inputs at 5 s or more | 55 | 49 | 55 | 44 |
| inputs at 8 s or more | 47 | 35 | 42 | 36 |

No decision (`E`/`N`) is gained or lost in either mode, and none differs. Four non-answers of
the default mode print another refusal (`no answer within the time limit` → `unsupported:
several different radicals` and the like, at the 16 s clock): the refusal of a route now arrives
before the clock.

Largest changes (default / `--ref`):

| input | before | after |
|---|---|---|
| s208:o044 | no answer 16.2 / N 30.7 | unsupported 16.2 / N 13.9 |
| s208:w142 | unsupported 16.2 / E 23.5 | unsupported 16.2 / E 13.3 |
| s208:r5002 | E 10.2 / E 8.2 | E 5.2 / E 4.0 |
| s208:t091 | N 7.5 / N 8.3 | N 4.1 / N 4.0 |
| s208:w168 | N 11.4 / N 4.1 | N 7.8 / N 1.4 |
| s208:w040 | N 14.5 / N 8.6 | N 10.4 / N 8.2 |
| s208:w161 | E 12.0 / E 28.1 | E 8.8 / E 26.3 |
| w502 | unsupported 9.4 / outside 9.1 | unsupported 5.1 / outside 4.8 |
| w466 | unsupported 5.1 / outside 5.1 | unsupported 3.1 / outside 3.1 |
| r194:o042 | unsupported 12.9 / outside 6.5 | unsupported 7.2 / outside 4.3 |
| s208:r5003, r194:r5002 | unsupported 11.2, 9.6 / outside 8.6, 8.2 | unsupported 5.8, 5.0 / outside 4.5, 4.1 |
| s208:w177 | unsupported 4.4 / outside 3.8 | unsupported 1.0 / outside 0.8 |
| s208:w150, r194:w487 (default) | E 5.1, E 3.9 | E 2.7, E 2.2 |

The step with `gaussM` and `Parse.ratM` alone (the first executable built, same runs): sums
1173 → 1132 (default), 1391 → 1373 (`--ref`); the rest is the rational arithmetic and the flag
tables.

### What is still slow or unanswered, by cause (nothing below was changed)

* **The curve routes** (the second row of the table: 34 profiles). `CPoly.Kron.basisL`
  (`Computable/Kronecker.lean`), `PrimPolyExample.Iη`, the generic `CPoly.add`/`mul`,
  `Curves.maxLenB` (`List.length` of coefficient lists at every comparison),
  `SqfFast.sqfQ`. The same remedy applies (`qmul`/`qadd`-like fast paths with `@[csimp]`, the
  lengths kept as data), but the definitions sit under 1100–1600 modules of `rtb`
  (Kronecker 1618, `CurveRde` 1115, `SqfFast` 1137): a rebuild of most of the library, not done
  here. Inputs: w111, w125, w190, w192, w161, w038, w040, w168, g018, r4005, w366, f002.
* **The exact-derivative race thread** (`a222ExactText → NZ222.epDecideG`) that does not end on
  refusals (w466, w502, o042, o035, o041, o044, o045, o047, o048): the refusal still waits for
  `RTB_MSX`; its normal forms use the faster arithmetic, the search itself is unchanged.
* **Inputs without an answer in any mode** — no new reading was written for them:
  r1300, w190, w192, o031 and the nested radicals over a non-quick curve
  (`sqrt(x + sqrt(x^3+1))`: refused in under 5 s, as before); w038 and the moving poles
  of a220's report (w038 `--ref` outside at 19 s, default no answer at 16 s; w042 is `N` in
  the four modes at 05ba615 already, 1.1–4.2 s); w111, w125, w120,
  f002, r1302, o035, o045, o047, w140, w176, t081, r4005, r6004, w469 (no decision in 40 s with
  `--ref`; among the 49 default non-answers, `--no-limit` with a cap of 150 s gives an answer only for o034 E 23 s, w023 E 60 s, o041 E 41 s,
  o044 N 53 s, w142 E 38 s, n233 N 60 s, w171 N 120 s at 05ba615).
* **`MultiQuad.normK`** keeps fractions unreduced (g025: 8.6–13 s, load dependent, around the
  clock of its route); `dTrigN` (w140, w176), `tgChain` (t081), `depDecide → curveRde218`
  (w385, w396 with `--ref`: no end in 40 s; the default mode answers in under 2 s through
  another route).
