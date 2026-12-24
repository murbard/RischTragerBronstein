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
