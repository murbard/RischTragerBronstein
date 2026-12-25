# Survey a194 (eighth survey): what `rtb` decides on main at bbbcca3, after a175–a189 (2026-12-20)

Continues `notes/survey174.md` (a174's survey is its first section in the scratch copy
`/media/bigdisk/rtb-scratch/agents/a174/notes-survey174.md`; the a179–a189 sections of the repo file are
the follow-ups). Binary: the main copy `~/src/rtb/.lake/build/bin/rtb` on the Mac mini at bbbcca3
(a175–a189 merged; `tests/integrals.txt` 6696 lines), read-only; no Lean change, no clone, no build.
Everything is in `/media/bigdisk/rtb-scratch/agents/a194/`: generators `gen/`, inputs
`survey194_in.txt` (id | family | label | input), reasons `survey194_reasons.tsv`, raw runs `raw/*.jsonl`,
scripts `scripts/`, checks `chk/`, `newvectors.txt`, `newvectors-checks.tsv`.
25 s limit per run, nice 15, at most two `rtb` at a time. Five other agents built on the Mac during the
runs: load averages 4–23 during the main runs (median 9), 2–30 during the retries. **All times are
upper bounds.** This survey was run in two sittings (the first agent stopped at a rate limit after the
main runs; the retries, checks, probes and this note are from the second); nothing was run twice except
the retries below.

## Method

* **Reruns.** survey174's 455 inputs and survey161's 305 inputs × 4 modes (default, `--ref`, `--total`,
  `--nocert`) with `scripts/run194.py` (a174's runner, `--time` on every run), compared with a174's
  runs (`a174/raw/survey174.jsonl`, `a174/raw/rerun161.jsonl`) by `scripts/cmp.py`.
* **Retries.** Every run that failed only by time (process timeout 25 s, the 16 s limit of the default and
  `--total` modes, or "abandoned after 8 s") was run once more later (`scripts/mkretry.py`,
  `scripts/merge.py`): 163 runs of the new sample, 44 of the survey174 rerun, 13 of the survey161 rerun.
  **None of the 220 retries answered**, at loads 2–30: the time-limited non-answers below are stable,
  not load artefacts.
* **New sample (723 inputs, 2892 runs).** No input occurs, after removing whitespace and writing `**` as
  `^`, in `tests/integrals.txt` (bbbcca3), `tests/proposal-only.txt`, the inputs of surveys a120–a174,
  the Rubi draws of a153/a161/a174, or any `*_in.txt`/`newvectors*.txt` of the agents' scratch
  directories a12x–a19x (`gen/excl.py`).
  * 171 from the earlier generators at new seeds: 60 from a130's `gen.py 194` (ids `g…`), 24 from
    `gen2.py 1942` (`c…`), 40 from a152's `gen4.py 1944` (`f…`), 47 from a174's `gen7.py 1947` (`o…`:
    Chebyshev binomials, Pell units, third-kind torsion integrals, depth-4–5 derivatives and their
    perturbations; the labels of the Chebyshev binomials recomputed with exact fractions,
    `scripts/fixlabels.py`, because `gen7.py` tests `float.is_integer` on a bound method and labels every
    integer-exponent case `E`).
  * **552 from families no earlier survey sampled or that a175–a189 opened** (`gen/gen8.py 1948`, ids
    `w…`; Rubi `r…` by `gen/rbx194.py`, `gen/pick194.py`):
    * (a) 94 `where` curves: implicit derivatives `d/dx G(x, y)` on Kummer and non-Kummer curves with
      coefficients in `x`, `log x`, `eˣ` (`y³ + y = x`, `x y + y³ = x² + 1`, `y² + y eˣ = x`,
      `x y² + y³ = log x`, `y⁵ + y = eˣ`, …); curves `P(y) = log x` and `P(y) = eˣ`, on which
      `x = exp P(y)` or `log P(y)` turns the integrand into a transcendental one in `y` (label: sympy's
      `risch_integrate` in `y`); genus-0 curves `x = R(y)`; holomorphic differentials (always N); open
      inputs with denominators in `y`.
    * (b) 62 roots of order 2–6 of `x + eˣ`, `eˣ + log x`, `x + log x`, `log² x + x`, … in numerators and
      denominators, with pole factors of order 1–3 (`(x − 1)²`, `(log x − 1)³`, `(eˣ − 1)³`):
      derivatives, perturbations by a classical non-elementary term, hand-made inputs.
    * (c) 43 products and sums of radicals of different orders of polynomials with multiplicities
      (`((x − 2)(x³ − 2x − 1)²)^{1/3}`, `(x + 1)^{5/6} x^{1/4}`, Chebyshev's two-factor criterion), with
      rational parts.
    * (d) 51 genus 2–5 superelliptic integrands with one or two finite poles: torsion of order 5 and 7
      from `y² = A² + c (x − a)^N` (`d log((A + y)/(A − y))`), their N twins (plus a holomorphic
      differential), cube-root analogues of genus 3–6, the literature points `(0, ±c)` on `y² = x^p + c²`
      of order `p` (`y² = x⁵ + 1`, `J(ℚ) = ℤ/10`), and random genus 3–5 integrands with poles at rational
      points labelled N when the class is not torsion by Cantor arithmetic modulo two primes
      (`gen/cantor.py`).
    * (e) 67 stacked exponentials beside trig (`e^{e^{eˣ}} tan x`, `tan(e^{eˣ}) e^{eˣ} eˣ`,
      `eˣ e^{eˣ} sin(eˣ)`), fractional powers `sin^a cos^b`, `sinh^a cosh^b` (label: Chebyshev after
      `u = sin`, `sinh`: E iff `a` or `b` is an odd integer or `a + b` an even integer), derivatives and
      hand inputs (`(sin x + cos x)^{1/3}`, `√(cosh x − 1)`, `tan^{2/3} x`).
    * (f) 44 sums whose parts share nodes, in E/N pairs (`eˣ log x + eˣ/x` vs `2eˣ log x + eˣ/x`,
      `x tan x + x² tan² x`, …).
    * (g) 46 algebraic functions beside `log`/`exp`/`atan` of algebraic arguments (Bronstein's mixed
      case): derivatives of `asinh(x)√(x³+1)`, `e^{√x} ∛(x+1)`, …; `log(x + √(x²+1))/√(x³+1)`,
      `e^{√x} x^{1/3}`, `log x · ∛(x³+1)`, `e^{∛(x³+1)}`, `acosh x/√(x³ − 1)`.
    * (h) 105: 56 classical table entries not drawn before (Euler's pseudo-elliptic integrals,
      lemniscatic, Debye, Fresnel, `log(1 + x²)/(1 + x²)`, `asin² x/x²`, …) and 49 Rubi integrands
      (sections 1.1–1.3, 2–7, `--sample 300 --seed 194`, half by a shape score, half at random).
    * (i) 40: 26 derivatives of random depth-4–5 expressions mixing exp/log, radicals and trig/inverse
      functions, and 14 of them plus one classical non-elementary term.
* **Checks.** (1) Known label by construction or literature: 584 of 723 inputs. (2) sympy
  `risch_integrate`, else `integrate` with a numerical check, on the 623 inputs without `where`
  (`chk/hints.py`, one process, nice): 230 decisive. (3) Across the four modes. (4) Every antiderivative
  printed by the default and the `--total` mode differentiated numerically at 4 complex and up to 12
  real points (`chk/adcheck2.py`). (5) For the proposed vectors, `F` written from the construction and
  differentiated independently of `rtb` (`chk/vecs.py`; on `where` curves at every root `y` of the
  curve, by implicit differentiation).

## Results

**No wrong answer.** No answer of any mode, in the new sample or the two reruns, contradicts a known
label (584 + 364 + 235 inputs) or another mode. The antiderivatives check:

| run | E answers | checked at complex points | also on the real line | not parsed by the checker | mismatch |
|---|---:|---:|---:|---:|---:|
| new sample, default | 361 | 204 (+1 not evaluable) | 200 (4 without real points) | 157 | 0 |
| new sample, `--total` | 351 | 180 | 176 | 170 | 1 (checker) |
| survey174 rerun, default | 248 | 166 (+1) | 159 | 80 | 0 |
| survey161 rerun, default | 172 | 113 | 109 | 59 | 0 |

The one mismatch is the checker's: c006 `atan(x) + cos(log x)/x` in `--total` prints "elementary: every
term is", an antiderivative for the first term only (`x atan x − ½ log(1 + x²)`, correct) and none for
the second (`sin(log x)`); `adcheck2.py` compares the first term's antiderivative with the whole
integrand. The answer E is right in all four modes. The unparsed ones print the antiderivative after a
substitution, a reading or in a curve's coordinates (127), or print none (the certificate routes, 70).

sympy differs on 20 inputs, all with a known label that `rtb` matches: 19 known E where `integrate`
returns a hypergeometric or Γ form of an elementary integral (f011, f030 Euler radicals; w158, w178,
w179, w182–w184, w186, w188, w196, w223, w224, w226 roots with multiplicities; w326; w385, w396
`x^{1/3} log(√x + 1)`, `x² log x/(x³+1)^{2/3}`; w407, w460 Chebyshev), and w325 `√(log x) + 1/√(log x)`
(known N: `(x√(log x))′ + ½/√(log x)`, erfi; sympy's `integrate` returns an `erfc` form that `hints.py`
does not list as special, so the hint reads "E?"). Of the 139 inputs without a known label, the default
mode decides 111; 16 of these have a decisive sympy hint and all 16 agree.

### Rerun of survey174's 455 inputs

| mode | E | N | decided / 455 | a174 | outside (`O`) | no answer (`U`) | timeout 25 s (`T`) | median | 90th pct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| default | 248 | 170 | **418** | 391 | — | 35 | 2 | 0.14 s | 4.05 s |
| `--ref` | 240 | 170 | **410** | 382 | 32 | 4 | 9 | 0.07 s | 1.27 s |
| `--total` | 245 | 169 | **414** | 388 | 31 | 8 | 2 | 0.17 s | 4.05 s |
| `--nocert` | 240 | 170 | **410** | 382 | 32 | 0 | 13 | 0.07 s | 1.47 s |

By a174's families (default/`--ref`/`--total`/`--nocert`, a174 → now): gen.py 73/72/73/72 → 75/74/75/74;
gen2.py 24 → 25 in all modes; gen4.py 52 → 54; (a) algebraic over transcendental levels 30/28/29/28 →
38/36/37/36; (b) towers 68/67/67/67 → 69/68/68/68; (c) Rubi 35/33/35/33 → 41/39/41/39; (d) tables 89/87/88/87
→ 90/88/89/88; (e) depth 4–5 20/19/20/19 → 26/26/25/26.

32 inputs changed (`raw/cmp_rerun174.txt`): **28 from a non-answer to an answer in the default mode, one
answer lost, three changes between non-answers.** No answer changed between E and N.

| inputs | before (d/r/t/n) | now | |
|---|---|---|---|
| n002, n004, n013 (`x ∛(log x + eˣ)′`, …) | UUUU | EEEE, 0.0–0.2 s | the gate `xlRefuse` (a179) |
| n035, n036, n037, n042 (`where y³ − 3y = log x`, `y² + y = eˣ`, `y log x … y² = x³+1`) | UUUU | EEEE | `where` over transcendentals (a179, a183, a189) |
| n041 `y log x where y² = x³ + 1` | UUUU | NNNN | |
| g063 `√x log √(−3x−2)`, n121 `x^{7/3}/(1+3/x)^{1/6}`, r1208, n097 | UTOT/UOOO | EEEE/NNNN | cheap readings (a179) |
| f027 `acosh(x+2)/(2√(x²/4+1)) + …` | UOOO | EEEE 4–7 s | radicand normalization |
| c014 `√x sin(x/(x+1))`, f036 `cos x tan(e^{eˣ})`, g048, n215, n235, n241 | UOOO | NNNN/EEEE | trig over towers (a188 and earlier) |
| n232, n234, n243 (a decided E summand plus a decided N summand) | UOOO/UOUO | NNNN/NNON | sums sharing nodes (a183) |
| n233 | UOOO | UNON | `--ref`, `--nocert` answer N in 21 s |
| r4000, r4002, r4003, r6000, r6003 (Rubi 4, 6) | UOOO | NNNN/EEEE | fractional powers of trig (a184) |
| n020 (derivative of `(x + √(log x + x))/(eˣ+1)`) | UTUT | ETUT 16 s | default only |
| **n007** (derivative of `eˣ/(√(eˣ + log x) + 1)`) | **ETUT, E in 1.2 s** | **TTTT** | **lost: see below** |
| c020, f021 | UTUT/TTTT | UUUT/TUTT | `--ref` now stops at its budget |

**The lost answer.** n007 = `exp(x)/(sqrt(exp(x) + log(x)) + 1) - (exp(x)/2 + 1/(2*x))*exp(x)/((sqrt(exp(x) +
log(x)) + 1)**2*sqrt(exp(x) + log(x)))` (E by construction: the derivative of `eˣ/(√(eˣ + log x) + 1)`)
was answered E in 1.15 s by the default mode at eb9fae4 (`towerText`, `Lev.spec`, antiderivative
`1/D + √(eˣ + log x) − log x/D`, `D = √(eˣ + log x) + 1`). At bbbcca3 all four modes hit the 25 s process
timeout, twice (load 8 and 28) — the default and `--total` modes do not even reach their own 16 s limit,
so a stage that does not poll the clock now runs before `towerText`. With `--no-limit` and with the default mode, both under a 150 s process cap (load 20), it does not end
either (`raw/probes_n007.jsonl`): the default mode overruns its own 16 s limit by more than 130 s.
Command: `~/src/rtb/.lake/build/bin/rtb --time "<n007>"`. Not a wrong answer; a regression in time.

### Rerun of survey161's 305 inputs

| mode | E | N | decided / 305 | a174's rerun | a161 | outside | no answer | timeout | median | 90th pct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| default | 172 | 128 | **300** | 295 | 261 | — | 4 | 1 | 0.22 s | 1.26 s |
| `--ref` | 172 | 128 | **300** | 294 | 261 | 2 | 1 | 2 | 0.13 s | 0.70 s |
| `--total` | 171 | 128 | **299** | 294 | 260 | 3 | 2 | 1 | 0.20 s | 1.35 s |
| `--nocert` | 170 | 128 | **298** | 292 | 261 | 3 | 0 | 4 | 0.12 s | 0.60 s |

Six changed, five to an answer, none lost: c002 (cube root of a quartic, UUUT → NNNN, 1.2–1.6 s, was
16 s/25 s), g080 `(2x²+3x−1)^{1/5}(x³+x²+x+1)^{1/4}` (NNNN), g082 `√(2x+4) e^{√x} e^{√(2x+3)}` (NNNN,
15 s), the two generator artefacts f040, f059 (`y eˣ/y where …`, now EEEE), and g003 (UOOO → UEOE: `--ref`
and `--nocert` answer E in 21–22 s; default and `--total` stop at 16 s). The five remaining default
non-answers: f002 (`where y² = 3x⁴ + …`, 25 s everywhere), g003, g017 (cube root over a height-2 mixed
tower), g018, g040 (fourth roots, genus ≥ 2, 16 s).

### New sample (723 inputs)

| inputs | n | labelled | default E | default N | default | `--ref` | `--total` | `--nocert` | any mode |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| gen.py 194 (a130 classes) | 60 | 45 | 23 | 34 | 57 | 57 | 57 | 57 | 57 |
| gen2.py 1942 (clusters 2–10) | 24 | 21 | 19 | 5 | 24 | 24 | 24 | 24 | 24 |
| gen4.py 1944 (a152 families) | 40 | 23 | 25 | 13 | 38 | 38 | 38 | 38 | 38 |
| gen7.py 1947 (a174 families) | 47 | 47 | 25 | 14 | 39 | 35 | 36 | 35 | 39 |
| (a) `where` curves | 94 | 83 | 43 | 25 | 68 | 67 | 67 | 67 | 68 |
| (b) roots over exp/log towers with poles | 62 | 42 | 28 | 24 | 52 | 52 | 53 | 52 | 53 |
| (c) radicals of different orders, multiplicities | 43 | 37 | 27 | 12 | 39 | 39 | 39 | 38 | 39 |
| (d) genus 2–5 superelliptic, torsion | 51 | 48 | 20 | 26 | 46 | 46 | 46 | 46 | 46 |
| (e) stacked exp with trig, fractional powers | 67 | 55 | 37 | 21 | 58 | 54 | 57 | 54 | 58 |
| (f) sums whose parts share nodes | 44 | 41 | 21 | 23 | 44 | 44 | 44 | 44 | 44 |
| (g) algebraic beside log/exp/atan of algebraic | 46 | 28 | 25 | 16 | 41 | 25 | 32 | 26 | 41 |
| (h) Rubi and classical tables | 105 | 74 | 49 | 44 | 93 | 91 | 92 | 91 | 93 |
| (i) depth 4–5 derivatives, perturbations | 40 | 40 | 19 | 9 | 28 | 24 | 26 | 24 | 28 |
| **all** | 723 | 584 | 361 | 266 | **627** (86.7 %) | **596** | **611** | **596** | 628 |
| earlier generators | 171 | | | | 158 (92 %) | 154 | 155 | 154 | |
| new families (a)–(i) | 552 | | | | 469 (85 %) | 442 | 456 | 442 | |

| mode | E | N | decided | outside (`O`) | no answer (`U`) | timeout 25 s (`T`) | median | 90th pct | total time | on non-answers |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| default | 361 | 266 | 627 | — | 92 | 4 | 0.23 s | 4.04 s | 1129 s | 751 s |
| `--ref` | 336 | 260 | 596 | 53 | 28 | 46 | 0.12 s | 3.12 s | 1523 s | 1285 s |
| `--total` | 351 | 260 | 611 | 55 | 53 | 4 | 0.24 s | 4.09 s | 1332 s | 920 s |
| `--nocert` | 336 | 260 | 596 | 54 | 21 | 52 | 0.10 s | 3.36 s | 1656 s | 1396 s |

Per class (default decided / n): wa-genus0 10/10, wa-holo 8/8, wa-drv-kummer 7/7, wa-drv-nk 6/19,
wa-sub-log 20/25, wa-sub-exp 9/13, wa-open 8/12; wb-drv 21/25, wb-hand 25/28, wb-pert 6/9; wc-cheb2 15/15,
wc-drv 14/14, wc-hand 10/14; wd-tors 10/10, wd-tors-twin 9/9, wd-lit 12/12, wd-cube 4/4, wd-nontors 11/16;
we-frac 12/18, we-frac-drv 12/12, we-frac-hand 8/9, we-stack 13/14, we-stack-drv 13/14; wf-share 44/44;
wg-drv 17/18, wg-hand 24/28; wh-table 56/56; Rubi 37/49 (rubi4 2/6, rubi6 2/5, rubi13 2/5, rubi5 5/7);
wi-drv 19/26, wi-pert 9/14; o-families: nd-cheb 9/10, nd-pell 7/7, nd-third 6/6, ne-drv3 6/10, ne-pert 3/6.

What is decided completely in the sample: all genus-0 and holomorphic `where` curves, all Kummer
implicit derivatives (over `x`, `log x`, `eˣ`), every torsion integral of genus 2–6 with its N twin
(orders 5 and 7, cube roots of genus 3–6, the literature points), all two-factor Chebyshev products and
derivatives of products of radicals with multiplicities, all 44 sums sharing nodes, all 56 table
entries, all 13 Pell/third-kind inputs of the `o` set.

Slowest default answers: w404 `acosh x/√(x³ − 1)` 13.7 s, w276 `tan(e^{eˣ}) sin² x` 11.9 s, w383
`e^{√x} ∛(x+1)` 11.0 s, o034 6.0 s; 14 answers at 4.0–4.2 s are the default mode's 4 s stage.

**The modes differ on 31 inputs, never between E and N** (`raw/tables_survey194.txt`). The largest gap
is family (g): default 41, `--ref` 25. The default mode reads radicals of one radicand as powers of one
root (`√x = (x^{1/6})³`, `x^{1/3} = (x^{1/6})²`) and substitutes `u = x^{1/6}` before the total
integrator; `--ref` and `--total` do not and time out: w380 `e^{√x} x^{1/3}` N in 0.06 s (default) vs
16 s/25 s; w381, w385, w396, w400–w402 alike. Also default-only: o016, o032, o045, r1102, r2004, w288,
w294, w310, w314, w368, w399, w406, w482 (`--ref` outside its class).

## The 96 default-mode non-answers of the new sample, by cause, ranked

(`raw/causes_survey194.txt` groups them by the message printed; below by what is missing. Times
d/r/t/n in seconds. "label" is the known label where there is one.)

1. **`where` curves over a logarithm or an exponential that are not Kummer (26, family (a)).**
   *Inputs and messages:*
   * 11 over an exponential, refused at once (0.03–0.05 s, all modes): w001, w021 `… where y⁵ + y = eˣ`,
     w006, w056, w057, w058, w059, w085 `… where y³ − 3y = eˣ` (`y`, `y²`, `1/(y² − 1)` E; `x/y²` N),
     w015 `y³ + y² = x² eˣ`, w019 `y³ − y eˣ = x`, w004 `x y + y³ = x² + 1` with `eˣ` in the integrand:
     `unsupported: a curve of degree n in y over logarithms or exponentials that is not read as a radical
     or a quadratic; the non-Kummer front end (Curves.MT.Front.frontNKLogR …) does not apply: the top
     generator of the tower is an exponential: the non-Kummer deciders over an exponential
     (nk_decidesTEV, nk_decidesTRE) have no front end`.
   * 8 over a logarithm with poles at unramified places, refused after the residue test (0.6–6.6 s):
     w026 `1/(x y)`, w029 `1/(y+1)` (N), w030, w083 on `y³ + y = log x`; w034 (N), w035 on
     `y³ − 3y = log x`; w018; w091 `y²/(y³+2) where y⁴ + y = log x`: `… no residue-free certificate
     Bᵏ = U D modulo the curve was found (resCert, k ≤ 3): … a logarithm with a new argument is possible
     there, outside the proved class (nk_iffTVR)`. w026 is `∫ dt/y = 3y²/2 + log y` (E) after
     `t = log x`.
   * 2 refused by the shape test (5.3 s, 1.4 s): w023 (`x y + y³ = x² + 1` with `log x` in the integrand),
     w025: `the curve … has not the shape of a single place at infinity over the top logarithm t (nkShape …)`.
   * 4 by time: w000, w020 `… where y² + y eˣ = x` (a quadratic over an exponential, read as
     `y = (−eˣ ± √(e²ˣ + 4x))/2`; 16 s default, 25 s `--ref`), w008 `x y² + y³ = log x`, w013
     `y³ + y log x = x` (25 s in all four modes).
   * 1: w088 `1/(y + log x) where y² = x + log x`: `no answer at this bound` (0.3 s).
   *What it needs:* a front end for the exponential non-Kummer deciders that exist (`nk_decidesTEV`,
   `nk_decidesTRE`, `nk_decidesETInf…`) — 11 inputs; finite poles with non-zero residues for curves that
   are not constant (README "Not covered": the residue divisors over `Fₘ`, a `logCert` proposal
   `f − ∑ cⱼ uⱼ′/uⱼ` as in `nk_decidesInfVMRC`) — 8; the pole factor `log² x − x − log x` of w088, whose
   roots are algebraic over the logarithmic level and not over `ℚ(x)` (README: "pole factors whose roots
   are algebraic over a transcendental level but not over `F₀`").

2. **Trigonometric functions of non-polynomial arguments beside other nodes (16).**
   g020 `−sin(tan(2x+1) + tan(2x²−1))`, o036 (`sin(log(x^{2/3}+1)/(3 − x³ − 2x))`), o040, o046
   (`√(cos(log((x²+1)²+1)))`), r4005 `tan(3 log(5x⁷) + 2)⁵/x` (Rubi: E; `u = log x` gives `tan⁵`), w466,
   w502 (`sin ∛(x+1)` beside `√(x+1)`), w473, w494 (`sin √(atan(asinh(log x)))`), w474
   (`tan(√(x²+2)/((x+3)(log(x²+2)+2)))`): `unsupported: trigonometric functions of these arguments: …`;
   o031 (`sin(x)^{1/3}` in a denominator), w262 (`cos x · atan(e^{eˣ})′`), w277 `e^{e^{eˣ}} tan x`, w497
   (`x tan x` beside nested radicals): `unsupported: trigonometric functions inside exp, log or radicals,
   or with logarithms and exponentials together …`; o035 (`tanh(exp(1/√(sin(x²+3)+2)))`, 16 s); g042
   `tanh(cosh(x/3)) asin(x/2)` (`arctangents together with more than one other transcendental`).
   `--ref`: `outside the class of uDecide … trigonometric functions of the arguments …` in 0.1–3 s, 25 s
   for r4005, w466, w502.
   *What it needs:* the exponential monomial `e^{iu}` over `ℚ(i)(x, θ₁, …)` with `u` a logarithm
   (r4005, o036, w473), a rational function or an algebraic function of `x` (w466, w474), or a
   hyperexponential of height 2 (w277: a188's three stacked exponentials take `sin`/`cos`, not `tan`
   beside `e^{e^{eˣ}}`); with a radical over it (o031, o040, o046, o035, w473): the algebraic case over
   that tower.

3. **Fractional powers of trigonometric and hyperbolic functions with two exponents (13, family (e),
   Rubi 4 and 6).**
   w279 `sinh(2x)^{1/4} cosh(2x)^{−4/3}`, w280, w282, w284 (N by Chebyshev), w289
   `sinh(x/2)^{−3/4} cosh(x/2)^{−5/4}` (E: `a + b = −2`), r6000 `sinh(3x+2)^{5/3}/cosh(3x+2)^{5/3}` (E),
   r6001 (`^{5/2}`, E): `unsupported: several different radicals` (0.7–5.5 s); w281
   `sinh(x/2)² cosh(x/2)^{3/5}` (N, 16 s/25 s); w312 `(sin x + cos x)^{1/3}` (N, 16 s); r6002
   `(tanh(15x+10)²)^{3/2} e^{15x+10}` (`no answer at this bound`); r4000
   `1/(√(3 tan(7x+5) + 2) tan(7x+5)^{1/3})`, r4001, r4002 (two radicals of `tan`, `sin`).
   *Probes* (`raw/probes_norm.jsonl`): typed as one power, r6000 `tanh(3x+2)^{5/3}` is E in 2.4 s
   (default; `--ref` outside), w289 `tanh(x/2)^{−3/4}/cosh(x/2)²` E in 0.6 s (0.25 s `--ref`), r6002
   `tanh(15x+10)³ e^{15x+10}` E in 0.5 s; r6001 `tanh(3x+2)^{5/2}` is still `no answer at this bound`
   (it is E: `w² = tanh` gives `∫ 2w⁶/(1 − w⁴) dw`); w279 typed `tanh^{1/4} cosh^{−13/12}` still has two
   radicals.
   *What it needs:* the merge `sinh^a cosh^b = tanh^a cosh^{a+b}` (and `sin^a cos^b = tan^a cos^{a+b}`)
   when `a + b` is an integer — w289, r6000, r6001; for two genuinely different exponents the reading
   `u = sinh` (`u^a (1 + u²)^{(b−1)/2}`, two radicals of `u`, Chebyshev) that a184 did for `sin`/`cos`; for
   r6002 the reading `√(f²) = ±f`.

4. **Roots over exp/log towers with poles, beyond the proved shapes or too slow (14, families (b), (i)).**
   By time: w097 (`√(x + eˣ)` with `(√(x+eˣ) + 1)²` below), w101 `(1+1/x)/(3(x+log x)^{2/3}(∛(x+log x) − 2))`,
   w111, w125 (`(√(x + log² x) − x)³` below), w116 (`(eˣ + log x)^{−7/3}` with `x²`, `x³` below; 25 s in all
   four modes), w120, w469 (`(log(2x + log tanh x) + 2)^{3/2}`), w465 (`∛(x tanh(x+2))`): 16 s / 25 s;
   `no answer at this bound` (0.3–3.9 s): w127, w138 `1/((log x − 1)² ∛(x + log x))`, w139
   `(eˣ + x)^{2/3}/(eˣ − 1)³`, w142 `(x + log x)^{1/5}/(x log x)`, w470, w496
   (`√(exp(x(x²+2)))`; typed `exp(x(x²+2)/2)` it is E in 0.16 s, 0.12 s `--ref`).
   *What it needs:* the radicands mix `x` with the top monomial (`x + log x`, `x + eˣ`, `eˣ + log x`): a
   root over `ℚ(x, t)` whose pole factors (`∛(x + log x) − 2`, i.e. `x + log x − 8`; `log x − 1`) are in
   `t` with coefficients in `x` — a182/a187's `kumRde` front end takes one root over a tower and decides
   n002–n013-like inputs and 21 of 25 derivatives here; the time goes into the Risch equation over the
   two transcendentals (a182's note: "does not end in a reasonable time"). w470 is a normalization
   (`√(e^u) = e^{u/2}`).

5. **One radical on a curve of genus ≥ 1 whose torsion search does not end (11).**
   w235, w236, w239, w245, w249: `1/((x − a)√f)`, `(x+2)/((x−2)√f)` with `deg f` = 9 or 11 (genus 4, 5;
   N: the class is not torsion modulo two primes): 16 s default; `--ref`: `no answer: search budget
   exhausted at step 60 (rtb --ref): the front end supPts over a number field of degree 1, with an order
   search of bound 80` in 4.5–7 s; g018 (`(x²+…)^{1/4}` of a quintic, degree-8 field), o015
   `x^{1/3}/(1 − 3x^{3/2})^{1/6}` (N, Chebyshev; 16 s/25 s), f002 `1/(y + x) where y² = −2x⁴ − x² − x − 1`
   (25 s everywhere), r1300 (Rubi: E), r1301, r1302 (`√(±3x³ − 2)`, `√(x³+1)` with poles at
   `x = 2^{1/3}(1 ± √3)/3^{1/3}`, `−2^{2/3}`: `unsupported: several different radicals` — the constant
   roots count as radicals — or 16 s). The genus-2/3 non-torsion inputs of the same family with
   `deg f = 7` are decided (w238, w240, w247, w248: N in 0.2–0.7 s).
   *Where the time goes:* the order search of `Sup.torsSearch`/`supPtsFront` up to 80 over the curve:
   for genus 4–5 the Cantor multiplications at each step are the cost (`--ref` reaches step 60 in
   4.5–7 s and stops); the Pell/Manin non-torsion certificates (README "Mordell–Weil relations") are for
   a radical over an exponential level, not over `ℚ(x)`. *What it needs:* a non-torsion certificate for
   curves over `ℚ` (two good reductions with coprime orders, as the generator does with `cantor.py`) in
   place of the order search — the README's "torsion oracle whose cost does not grow".

6. **Algebraic functions beside logarithms and exponentials of algebraic arguments, genus ≥ 1 (7,
   family (g)).** w379 `log(x + √(x²+1))/√(x³+1)`, w395 `log x · ∛(x³+1)`, w397
   `log(x³+1)/∛(x³+1)`, w398 `e^{∛(x³+1)}`: 16 s / 25 s in all modes (`--no-limit`: w395, w398 do not end in 120 s);
   w375 (derivative of `asin(√x) ∛(1−x)`: `sines, cosines or arctangents together with the radical
   y⁶ = 1 − u² (a curve that is not a conic)`), r5000 `e^{5 atan 2x}/(12x²+3)^{1/3}` (`… the radical
   y³ = 3 + 12x²`), r5002 `1/((3−12x²)^{5/2} asin(2x)^{5/2})` (several radicals).
   *What it needs:* these are a curve over `ℚ` at the base (`y³ = x³ + 1`, the compositum of `√(x²+1)` and
   `√(x³+1)`) with one logarithm or exponential on top — the class of `elM_decides_any`; the routes that
   reach it time out. w375, r5000, r5002 need the arctangent/arcsine as a logarithm over `ℚ(i)` on a
   curve that is not a conic.

7. **Products of radicals of different radicands (5, family (c)).** w190 `√(x+1) ∛(x−1)/(x²+1)`, w191
   `(x³(x−1)²)^{1/5}/(x+1)`, w192 `√(x²+1) ∛(x³+x+1)/x`: 16 s/25 s; w197 `√x ∛(x+1) ⁶√(x+2)/(x(x+1))`, f028
   `√(x + √(3x³ + x² + x + 3))`: `several different radicals`. Probes: w191 typed `x^{3/5}(x−1)^{2/5}/(x+1)`
   still 16 s/25 s; w190 typed as one sixth root `((x+1)³(x−1)²)^{1/6}/(x²+1)` is still 16 s (`--ref`: outside, 1.6 s).
   *What it needs:* `√(x+1) ∛(x−1) = ((x+1)³(x−1)²)^{1/6}` is one radical of order 6 over `ℚ(x)` (the
   uDecide class), but on a curve of genus ≥ 1 with poles at `±i`: the torsion search of cause 5. f028 is
   a degree-4 extension that is not a radical (Trager's general algebraic case; `decideTotal` decides it
   in principle, no practical route).

8. **Depth-4–5 expressions with several radicals and inverse functions (4, family (i)).** o041, o042
   (ne-pert: `√((−9 log x^{1/3} asin(x+1) + 17)/…)`, `asinh(2x − log(x+2)^{1/3} + 3)`), w467, w501
   (`asin((x²+2)(x²+3)/3)` beside `√(x²+2)`, `(x²+3)^{3/2}`): `several different radicals`, 4.9–16 s.
   *What it needs:* radicals over a tower containing an arcsine (an algebraic extension of a
   logarithmic level over `ℚ(i)`): Bronstein's mixed algebraic case.

### `--no-limit` (120 s cap, two at a time, load 10–30)

None of the six ends within 120 s with `--no-limit` (`raw/probes_nolimit.jsonl`): w235 (genus 5,
non-torsion, N), w395 `log x ∛(x³+1)`, w398 `e^{∛(x³+1)}`, w190 `√(x+1)∛(x−1)/(x²+1)`, w000
(`where y² + y eˣ = x`, E), w101 (`(x + log x)^{−2/3}/(∛(x+log x) − 2)` derivative, E). So for these the
16 s limit is not what stops them. The normalization probes (`raw/probes_norm*.jsonl`):

| typed | default | normalized | default / `--ref` |
|---|---|---|---|
| `sinh(3x+2)^(5/3)/cosh(3x+2)^(5/3)` | several radicals | `tanh(3x+2)^(5/3)` | E 2.4 s / outside |
| `sinh(x/2)^(-3/4) cosh(x/2)^(-5/4)` | several radicals | `tanh(x/2)^(-3/4)/cosh(x/2)^2` | E 0.6 s / E 0.25 s |
| `(tanh(15x+10)^2)^(3/2) exp(15x+10)` | no answer at this bound | `tanh(15x+10)^3 exp(15x+10)` | E 0.5 s / E 0.3 s |
| `sqrt(exp(x(x^2+2)))…` (w470) | no answer at this bound | `exp(x(x^2+2)/2)…` | E 0.16 s / E 0.12 s |
| `sinh(3x+2)^(5/2)/cosh(3x+2)^(5/2)` | several radicals | `tanh(3x+2)^(5/2)` | no answer at this bound / outside |
| `(x^3 (x-1)^2)^(1/5)/(x+1)` | 16 s | `x^(3/5) (x-1)^(2/5)/(x+1)` | 16 s / 25 s |
| `sqrt(x+1) (x-1)^(1/3)/(x^2+1)` | 16 s | `((x+1)^3 (x-1)^2)^(1/6)/(x^2+1)` | 16 s / outside |

## What the full Risch–Trager–Bronstein algorithm would decide here that `rtb` does not

(Over the 96 default non-answers of the new sample, the 37 of the survey174 rerun and the 5 of the
survey161 rerun.)

**(i) Inside the class of a proved decider; time, a budget, a gate, a missing front end or a missing
normalization stops it (50 of the new sample).**
* One radical over `ℚ(x)`, genus ≥ 1 (`uDecideS`, `radDecideD_spec`, the superelliptic fronts): w235,
  w236, w239, w245, w249, g018, o015, f002, r1300–r1302, w190–w192, w197 (after merging the radicals);
  rerun: c016, c020, g040, g062, f021, r1301, r1302 (174), g018, g040, f002 (161). Bronstein: Trager's
  algebraic case; the open step is the test that a divisor is torsion, over a number field.
* Non-Kummer curves over an exponential for which deciders exist (`nk_decidesTEV`, `nk_decidesTRE`) but
  no front end: w001, w004, w006, w015, w019, w021, w056–w059, w085.
* A curve over `ℚ` at the base with one logarithm or exponential on top (`elM_decides_any`): w379,
  w395, w397, w398.
* Kummer roots over one logarithmic or exponential level with poles (kv/ky/kr deciders, a182/a187):
  w097, w101, w111, w116, w120, w125, w127, w138, w139, w142, w465, w469 (the radicand has `x` beside the
  monomial; the Risch equation does not end), w000, w020 (a square root over an exponential once the
  quadratic is solved); rerun: n007 (answered at eb9fae4), n020, g003.
* Normalizations: r6000, r6001, r6002, w289 (`tanh^a cosh^{a+b}`, `√(f²) = ±f`), w470, w496
  (`√(e^u) = e^{u/2}`).

**(ii) Outside every implemented class (46 of the new sample), by the case of the algorithm:**
* *Algebraic extension of a transcendental tower that is not a radical of one monomial — Bronstein's
  mixed algebraic case (Trager's Hermite reduction and residues over `K(θ₁, …, θₙ)(x)`):* the
  non-Kummer `where` curves over a logarithm with poles of non-zero residue (w018, w026, w029, w030, w034,
  w035, w083, w091), w023, w025, w008, w013, w088 (pole factor algebraic over the level only), o041,
  o042, w467, w501, f028 (a quartic extension of `ℚ(x)`, proved decidable by `decideTotal`, impractical);
  rerun 174: n021, n025, n031, n033, g061, n203–n205, n207, n220, n221, n228, n233, n238, n239; rerun 161:
  g017.
* *Hyperexponential `e^{iu}` over a tower in which `u` is not a polynomial in `x` — the transcendental
  exponential case over `ℚ(i)(x, θ₁, …)`:* g020, g042, o036, r4005, w262, w277, w466, w474, w502; with a
  radical over it: o031, o035, o040, o046, w473, w494, w497; rerun: n211, n213, n214, n223, n224, n227,
  n237, n240, n244.
* *Kummer extensions of `ℚ(i)(e^{ix})` with two radicals (fractional powers with two exponents, `a + b`
  not an integer):* w280, w281, w282, w284, w312, r4000–r4002 — purely algebraic after `u = sinh`, `cos`,
  …, Chebyshev's case.
* *Primitive monomials over a curve that is not a conic (the logarithmic case of the mixed algorithm over
  ℚ(i)):* w375, r5000, r5002; rerun: g021, g026, g064, f006, r2002.

**(iii) Outside elementary integration as posed: none in the new sample.** r6002 depends on reading
`(tanh²)^{3/2}` as `±tanh³` (a reducible curve), which is what the differential-field semantics says;
typed so it is decided E.

## Assessment: which parts of the README's "Not done" the last rounds closed, with the sample's evidence

* **Closed in the sample (every input of the family decided, four modes, no error):** torsion
  integrals in genus 2–6 with one or two finite poles, elementary side and N twins (a185's chain
  certificates: wd-tors 10/10, twins 9/9, cube roots 4/4, literature 12/12, genus-3 non-torsion with
  `deg f = 7` 4/4); sums whose parts share nodes (a183: 44/44); two-factor Chebyshev products and
  derivatives of radicals with multiplicities (a181's eigenfunction decision on `yⁿ = G` with multiplicities: wc-cheb2 15/15, wc-drv 14/14); genus-0 and
  holomorphic `where` curves, Kummer implicit derivatives over `x`, `log x`, `eˣ` (a183, a189);
  `sin^a cos^b` (a184: the `sin`/`cos` half of we-frac); stacked exponentials with `sin`/`cos`
  (a188: we-stack 13/14, drv 13/14); the classical tables (56/56). In the reruns 33 old non-answers became
  answers and one was lost (n007).
* **Narrowed, not closed:**
  * *Algebraic extensions over transcendental levels.* Roots over one tower level in denominators
    (a182, a187): wb-drv 21/25, wb-hand 25/28; the remaining 14 have radicands mixing `x` with the
    monomial and time out (cause 4). Non-Kummer curves (a183, a189): over a logarithm decided when
    residue-free (wa-sub-log 20/25); **over an exponential no input of a non-Kummer curve of degree ≥ 3 is
    decided (0 of 11)**: the README lists exponential non-Kummer deciders, but the CLI has no front end
    for them. Non-zero residues on non-constant curves (8 inputs) and pole factors algebraic over the
    level only (w088) are exactly the README's "Not covered" items, unchanged.
  * *General algebraic integrands, practical side.* Genus ≥ 4 with poles (`deg f` 9–11): 0 of 5 N inputs
    decided; the order search to 80 is still the method. Products of radicals of different radicands on
    curves of positive genus: 0 of 4. Constants in `ℚ(2^{1/3}, 3^{1/3}, √3)` (Rubi 1.3): 2 of 5. This
    README item is as open as before for curves over `ℚ` beyond genus 3.
  * *Mordell–Weil relations.* Not exercised by the sample in the exponential setting the README
    describes; the non-torsion inputs over `ℚ(x)` time out (cause 5), the ones of genus 3 are decided.
* **Not touched by the last rounds and still the largest single cause:** trigonometric functions of
  non-polynomial arguments beside other nodes (16 + 9 of the rerun) and fractional powers with two
  different exponents of hyperbolic functions (13). Neither is in the README's "Not done" list as an
  item of its own; both are the transcendental exponential case over `ℚ(i)` and its Kummer extensions.

## Proposed vectors

`newvectors.txt` (40 inputs under a `# a194` header; `newvectors-checks.tsv` gives the independent
check and the four times). All are decided alike by the four modes, under 1.5 s each on the loaded
machine (37 under 0.6 s), none in `tests/integrals.txt` at bbbcca3: 10 `where` curves (Kummer and
non-Kummer implicit derivatives over `x`, `log x`, `eˣ`, a genus-0 curve, two holomorphic differentials,
`x = log P(y)` substitutions E and N); 5 roots over towers (`u = eˣ`, `u = log x` rational in the root,
Chebyshev N in `log x`, a derivative with a pole of order 2 and its erfi perturbation); 5 radicals with
multiplicities (two-factor Chebyshev N, a derivative, `(x²+1)^{5/6}/x`, `√x/√(x³+1)`); 6 torsion
integrals (genus 3 order 7 and its N twin, `y² = x⁵+1`, `y² = x⁷+4`, genus-3 non-torsion N, a genus-3
cube root); 7 trig/hyperbolic (fractional powers E/N, stacked exponentials E/N); 2 sums sharing nodes;
3 mixed algebraic/transcendental; 2 table entries N. E labels: `F` differentiated independently of
`rtb` (21, `chk/vecs.py`) or `rtb`'s printed antiderivative differentiated numerically with the stated
substitution (4); N labels: Chebyshev, holomorphic differentials, reduction modulo two primes, a
classical non-elementary summand, sympy's `risch_integrate`.

## Not done

* The `--no-limit` probes were capped at 120 s under load 10–30; "does not end in 120 s" is not "does
  not end".
* 157 of the 361 E answers of the default mode print an antiderivative the checker does not parse (after
  a substitution, a reading, on a `where` curve) or none (70: certificate routes); they agree with the
  known labels and across the modes.
* sympy: 230 of 723 decisive (the `where` inputs are not given to it).
* No profile (`sample`) was taken: the Mac was shared with five building agents. "Where the time goes"
  is read from the messages and the `--ref` budget lines, not measured.
* The cause of n007's regression is not located (which stage now runs before `towerText` without
  polling the clock); it needs a bisection over a175–a189, which is a build, not a survey.
* Rubi sections 5.4–5.6, 7.4–7.6 and 8 are still filtered out by the extractor.

## a196 (2026-12-21): the n007 regression; `root(exp u, n) = exp(u/n)`; two radicals of one order merged

Continues `notes/survey194.md` (the lost answer n007; causes 3 and 4, the normalizations r6000,
r6002, w289, w470, w496). Files: `Mixed/Read196.lean`, `CLI/Read196.lean` (new), `CLI/Parse.lean`
(`a196Factors`, `a196KumOK`, `a196TwText`, `a196TwStr`; one guard line in each of `PE.a182Kum?`,
`PE.a187Kum?`; one line in `refTextE`'s `xlS`), `Main.lean` (`withLimitA`, `RTB_MSK`, the clocked
block of a182/a187/a196, `a196Pre`), `RischTragerBronstein.lean` (two imports). Standard axioms.

**The cause of n007.** `rtb`'s default and strict modes call `a182KumText` and `a187KumText`
synchronously in `Main.answer`, before the computations that have a clock (`withThree`,
`withTwo`). On n007 = `eˣ/(θ + 1) − (eˣ/2 + 1/(2x)) eˣ/((θ + 1)² θ)`, `θ = √(eˣ + log x)`,
`PE.a182Kum?` passes its gate (`Uni.kumGate`: one root in a denominator over two transcendentals)
and runs `Uni.uDecideKumX 3`, whose `frontRootSumNeg` checks the component `e₀` (without `θ`)
first, by `elM` (`frontRoot0Neg`); `sample` on the running process: `a182Kum? → uDecideKumX →
frontRootSumNeg → frontRoot0Neg → elM → hermiteLoop → solveBezout → egcdAux → GPoly.mul` (and
`residueCheck` with algebraic extensions on `1/((θ + 1) θ)`), the coefficients growing without
end. Here `e₀ = −eˣ/(A − 1) + A′ eˣ/(A − 1)²` (`A = eˣ + log x`) is an exact derivative, so the
route could never answer (it answers only "not elementary"). Every suite input that a182 or a187
decides (31 of the 484 inputs that pass their gates) has at most one distinct factor of the
denominators containing the root (`θᵏ`, `θ + 1`, `θ + 2`); the inputs that hang have two
(`(θ + 1)² θ`, `(θ + 1) θ`, `(x + θ)² θ`). Measured with the main binary (bbbcca3), 25 s cap: the
derivatives of `x/(θ+1)`, `1/(θ+2)`, `log x/(θ−1)`, `eˣ/(x+θ)`, `θ/(θ+1)`, `eˣ/(θ+1)²`,
`(eˣ+1)/(∛A+1)`, `1/((θ+1)θ)` all time out in the default mode.

**The fix.** (i) `a196KumOK` (untrusted gate, in `PE.a182Kum?` and `PE.a187Kum?`): at most one
distinct factor of the denominators (`invArgs`, through products) contains a root. (ii) In
`Main.answer` the three routes (a182, a187, and (iii)) run in their own thread for at most
`RTB_MSK` = 3000 ms (`withLimitA`); when they overrun, the refusal `xlRefuseText` is skipped, the
time spent is taken from the 16 s of `withThree`/`withTwo`, and the thread is left running (as the
other abandoned computations). (iii) `a196TwText`: the inputs the gate turns away (`kumGate` or
`xlRefuse`, not `a196KumOK`) get the candidate of `towerProp` (untrusted) checked on the parsed
expression by `Uni.RTX.rtDecidePR` (elementary only), in `refTextE`'s `xlS` after a187 (not with
`--nocert`) and in the clocked block of `Main.answer` (in the default mode then `towerText`'s antiderivative,
in its own thread for at most `RTB_MSK` ms: without that bound the suite vector
`-x((x + 1)e⁻ˣ − …)/√(…)`, which a196TwText now decides first, went from 4.1 s to 7.1 s; with it
3.6–4.6 s, with an antiderivative). n007: default E 0.9–2.5 s (antiderivative `1/D + √(eˣ + log x) − log x/D`), `--total`
E 0.5 s, `--ref` E 1.7 s; `--nocert` still no answer (`uDecideS → towerSearch → frontSqrtSum →
elM`, the same `elM`; as at eb9fae4). So n007 and four siblings (the derivatives of `eˣ/(x+θ)`, `θ/(θ+1)`,
`(eˣ+1)/(∛A+1)`, `x eˣ/(θ+1) + log x`) went to `tests/proposal-only.txt`; two more (`eˣ/(√(e²ˣ+log x)+1)`,
`eˣ/(√(eˣ+x log x)+1)`, decided in all four modes, the second in 0.2–0.9 s where it took 13–16 s or
timed out) and 9 vectors of the readings went to `tests/integrals.txt`.
Still no answer (16 s default/strict, timeout `--ref`/`--nocert`): the derivatives of `x/(θ+1)`,
`1/(θ+2)`, `log x/(θ−1)`, `eˣ/(θ+1)²`, `1/((θ+1)θ)` — `towerProp` has no candidate for them and
the chain reaches the same `elM`; the default mode now stops at 16.4–16.7 s instead of running on.

**`root(exp u, n) = exp(u/n)`** (`Uni.GE.rootExp_fv`): near `z₀` with `u` continuous and
`Im u(z₀) = 0` (`log(exp w) = w` for `|Im w| < π`); `realChk t u` (the interval checker `gk` of
a159 gives a real enclosure, `realChk_spec`). `hei_rootExp`: the subterm replaced
(`hei_replU`). Applied only when every root of the expression is of this form: on the suite
vector `2x eˣ/(√(eˣ + 2) √(eˣ)) + acosh(eˣ + 1)` (N) the first version of the step removed
`√(eˣ)` and with it the product reading under `ProdBranch` that decides it (N became "several
different radicals"); found by comparing the printed outputs, fixed before the benchmarks. w470 E, w496 N in all four modes (0.1–0.3 s; before: no answer at this bound).

**Two radicals of one order merged** (`Uni.GE.mrg`, `mrg_fv`, `hei_mrg`): `fl e` lists the
factors of a product with integer exponents (`fv_fl`: the function is `lprod (fl e)`); with
`p`, `q` the exponents of `root(A, n)`, `root(B, n)` and `n | p + q`, the reading is the other
factors times `root(A/B, n)^p B^((p+q)/n)` (`mkProd`), the same function near a point where `A`,
`B` are positive reals (a183's `rootProd_fv`, `rootPow_fv`). **The root of a product of `n`-th
powers** (`rootProdRad`, `rootProdRad_fv`, `hei_rootProdRad`; `grp` groups the factors,
`lprodC_grp`): `root(∏ aᵢ^{n jᵢ}, n) = ∏ aᵢ^{jᵢ}` near a point where the `aᵢ` are positive reals
(`(tanh² u)^{3/2} = tanh³ u`). `a196Pre` (every mode, after a179's readings): the three steps where
they apply (radicands with exponentials only, for the first and third: `sinh`, `cosh`, `tanh`),
at one rational point where all the checks pass; the read expression printed, parsed back and
compared at sample points (`peGuard`, as `a179Pre`: the printed `1/2` parses to another tree, so
the round trip cannot be checked syntactically). w289 E, r6002 E in all four modes; r6000 E in
the default (2.9 s) and strict modes, `--ref`/`--nocert` outside the class (the merged radical
`root(tanh, 3)^5` is outside `uClass`, as the typed `tanh(3x+2)^(5/3)` is); r6001 (`^(5/2)`) no
answer at this bound (as typed in `tanh`). The 9 other inputs of survey194's cause 3 have
exponents with a non-integer sum (w279, w280, w282, w284, w281: two radicals remain), trigonometric
functions (w312, r4000–r4002: `PE.toUE` has no sine; the trigonometric analogue
`sin^a cos^b = tan^a cos^(a+b)` is not done).

Suite inputs touched by `a196Pre`: 10 in its first version (7 with `√(eˣ)`, 3 of `sinh^a/cosh^b`), 5 in the final one (`x√(eˣ)`, `√(eˣ)/x`, the 3 of `sinh^a/cosh^b`; all 5 answered as before, faster); by the gate and the
clock: the 484 that pass the gates of a182/a187. Their printed outputs, old and new binary, in
the four modes: see the final report.

## a197 (2026-12-21): curves `P(y) = c eˣ` read in the variable `u = y`

Files: `Mixed/ExpCurve197.lean` (`Uni.EC197.ecOK`, `ecSpec`, `deriv_aeval_chain`, `deriv_P_chain`,
`P_mem_adjoin`, `P_eq_of_isZero_sub`), `CLI/EC197.lean` (`a197ExpCurvePre`); hook in `Main.answer`
next to `a179WherePre` (tried only when it declines), so every mode sees the reading.

**The task as given and why it was changed.** The task asked for a proposer of the candidate data
`(Tc, Ti, r, dg, C, Ci, dg0)` of `exactTEV`/`exactTRE` and a front end `frontNKExpW` for
`nk_decidesTEV`/`nk_decidesTRE`, starting with `P(y) = c eˣ`. Both theorems assume `nkShape` (one
place above `t = ∞`) **and `nkShape0`** (one place above `t = 0`: `ord₀ a₀ = d₀`,
`gcd(n, d₀) = 1`, `n ord₀ aᵢ > d₀ (n − i)` for the nonzero `aᵢ`). For `P(y) = c eˣ`,
`a₀ = P(0) − c t` and `aᵢ = pᵢ ∈ ℚ` for `i ≥ 1`: `nkShape0` needs `P(0) = 0` (`d₀ = 1`) and then
`n · 0 > n − i` for every nonzero `pᵢ`, i.e. **no `pᵢ ≠ 0` with `0 < i < n`: only the Kummer curves
`yⁿ = c eˣ`**, which `a179WherePre` already reads as radicals. `y⁵ + y = eˣ` has five places above
`t = 0` (`y(y⁴ + 1) = 0`), `y³ − 3y = eˣ` three, `y³ + y² = x²eˣ` two; `y³ − y eˣ = x` has
`deg_t a₀ = 0` (`nkShape` fails: three places above `∞`); `x y + y³ = x² + 1` is constant in `t`
(`d = 0`). So **none of the 11 inputs of cause 1 is in the class of the two deciders**; a proposer
for them would decide nothing there. In the class: e.g. `θ³ + tθ = t + t²` (a193), `θ² = x t`
(`NKDecidesTEVExamples`).

**What decides them instead.** On the curve `pc(y) = eˣ` (`pc = P/c`), `y′ = eˣ/pc′(y)`, and the
field `C(x, eˣ, y)` equals `C(y, x)` with `x` a logarithm of `pc(y)` for the derivation
`φ d/dx`, `φ = pc′(y)/pc(y) = 1/y′`, under which `y′ = 1`. Elementary integrability is invariant
under rescaling (`hasElementaryIntegral_rescale_iff`), so `∫ f dx` is the integral of
`f · pc′(u)/pc(u)` over the log tower `C(u, log pc(u))`, which the existing deciders handle
(`uDecideS`, `integrateTF`, `exDecideN`). `ecSpec` states this for any `UOK` decider: the tree of
the reading is checked (`ecOK`: `e = g · (d/p)`, `d`, `p` polynomial expressions of `m pc′`,
`m pc`, the only node `log(a)` with `a` of value `m pc`, not a constant; `zOK` to put the node back
with `zsum_spec` when `g` has none, e.g. `y where y³ − 3y = eˣ` whose reading is rational); the
realization is `u ↦ y`, `log(a) ↦ x`; the field generated over the constants by `x, t, y` is the
one generated by `y` and `x` (`t = pc(y)`, `P_mem_adjoin`). `m` (the lcm of the denominators of
`pc`) is needed because `polyOf` rejects `1/3`: the node is `log(m pc)`, whose derivative is the
same. Nothing is proposed by unverified code except the printed reading, parsed back and checked.

**Results (Mac mini, load 7–9; seconds, the four modes default / `--total` / `--ref` / `--nocert`).**
Before (main binary): all 11 refused at once (0.04–0.11 s). After: w001, w021 (`y⁵ + y = eˣ`), w006,
w056, w057, w059 E with antiderivatives in the default and `--total` modes; w058 `x/y²`, w085
`x/(y − 1)` (label `?` in survey194) N; all 0.04–0.10 s (w001 2.7 s once, a cold start; 0.03 s on
repeat). w004, w015, w019 unchanged (refused, 0.04–0.05 s). 16 vectors (12 E checked by sympy
differentiation with `y′ = c eˣ/P′(y)`, 4 N by the residue argument in `u`: Liouville in the
primitive case forces `A = 2 q₂ L′ + q₁′` for `∫ A L`, and the residues of `A − 2q₂L′` cannot all
vanish; for `∫ du/L` the Rothstein–Trager residue `1/L′` is not constant).

**Not done.** (1) The `exactTEV`/`exactTRE` proposer and `frontNKExpW`: not written (no input of
the survey is in their class; the data are the limits of the rescaled derivation matrix at
`t = ∞` and `t = 0`, see a193's report). (2) w015 (`c = x²` not constant: `x` is not a function of
`y` alone), w019 (`eˣ` in the coefficient of `y`), w004 (an exponential over the curve
`x y + y³ = x² + 1`: `Curves.integrateExpCurve_decides` exists, `Mixed/ExpCurveMain.lean`, with no
CLI hook). (3) Other functions of `x` in the integrand (`log x ↦ log(log(m pc(u)) + const)` needs
the constant, `sin x` …) and `exp(q x)` with `q` not an integer.

## a199 (2026-12-21): fractional powers of hyperbolic functions and of `α sin θ + β cos θ`

Continues `notes/survey194.md` (cause 3 and the a196 section above: r6000 in `--ref`/`--nocert`,
r6001, w279–w284, w312, r4000–r4002). Files: `Mixed/FracPowGen.lean` (new), `CLI/Parse.lean`
(import; routes `a199…` after `a184Late`; `a199FracPowEarly` after `a188FracPowEarly` in `refText`'s
first tries, `a199Late` around `a183Late`), `RischTragerBronstein.lean` (one import). Standard axioms.

**The theorem.** a184's graded reading in `u = sin`/`cos` used the relations of the pair only
through `r^(2q) = 1 − u²`, `U′ = ±a V` and `a x = atan(±U/V)`. `Uni.fracPowGG_spec` takes any pair
`S′ = a C`, `C′ = −μ a S`, `μ S² + C² = c` (`μ = ±1`, `c ≠ 0`); with `U = S` (`σ = a`, `c_b = c`) or
`U = C` (`σ = −μ a`, `c_b = μ c`): `V² = c_b − μ U²`, `V′ = −μ σ U`, the radicand `W = c_b − μ u²` is
a parameter of the reading (`gradG W`, a184's proofs with `oneMinusSqU` replaced by `W` and its
`nodes = []`), and `σ x` is an arctangent of `U/V` (`μ = 1`: `δ(U/V) = c_b/V³`, `1 + U²/V² = c_b/V²`)
or a logarithm of `U + V` (`μ = −1`: `δ(U + V) = (U + V)/V`, `U + V ≠ 0` because
`(V + U)(V − U) = c_b`), `δ = (σ V)⁻¹ d/dx`. `Uni.fracPowGen` = that reading then a184's `fracPowUD`.

**Why not the tangent reading for r6000/r6001.** The merged radical of a196, `tanh^{p/q}`, is not a
graded expression in `u = sinh` (`S/C` has degree `q` in `r`), and a reading `v = tanh^{1/q}`
(`v′ = u′(1 − v^{2q})/(q v^{q−1})`) does not fit the pair (`T′ = a/C²`). Splitting the root of the
monomial instead, `root(n, S/C) = root(n, S)/root(n, C)` (the same function where `S`, `C > 0`; the
field of the reading an algebraic extension of the input's), puts `tanh^{p/q}` in the graded shape
with `q = n`: `tanh(3x+2)^(5/2)` is `u^{5/2}(1 + u²)^{−7/4}/3` in `u = sinh(3x+2)`, E by Chebyshev's
third case, decided by `linRadMobDecide`. The same split reads `tan^{4/3}`, `tan^{3/2}` (r4001,
r4002), after the roots of one atom are brought to one order (`√sin · ∛sin⁴ = ⁶√sin¹¹`: two roots
of `u` defeat the deciders in `u`; one does not).

**r4001, r4002 are N, not E.** `3√2 ∛3 √(sin(7x+5)) tan(7x+5)^{4/3}` is a constant times
`sin^{11/6} cos^{−4/3}`; in `u = sin` the binomial `u^{11/6}(1 − u²)^{−7/6}` has `p = −7/6`,
`(m + 1)/2 = 17/12`, `(m + 1)/2 + p = 1/4`: none an integer, N. r4002: `sin^{11/6} cos^{−3/2}`,
`p = −5/4`, `17/12`, `1/6`: N. Survey194 carried Rubi's label E (Rubi answers with hypergeometric
functions). r4000, `1/(√(3 tan(7x+5) + 2) tan(7x+5)^{1/3})`, has the radicand `3 tan + 2`, not a
monomial: not read (in `u = tan`, `w³ = u`: the integrand `3w dw/((1 + w⁶)√(3w³ + 2))` on an
elliptic curve; not decided, its label not checked).

**CLI.** `a199HypRead`: exponentials of integer multiples of one linear `θ`, one under a radical, no
trigonometric function, logarithm or arctangent; `exp(kθ) ± exp(−kθ)` (the parser's writing of
`sinh`, `cosh`, `tanh`, `coth`, `sech`, `csch`) read as `2 sinh(kθ)`, `2 cosh(kθ)` in the atoms
(addition formulas), another `exp(kθ)` as `(C + S)^k`. `a199ScRead`: sines and cosines of one linear
`θ`, a radicand `α sin θ + β cos θ` with `α β ≠ 0` (else the pair `sin`, `cos` itself), every linear
combination `α′ sin θ + β′ cos θ` written in `S`, `C`. Both: roots of monomials split
(`a199RootSplit`), orders unified (`a199UnifyTE`), the reading written back and compared with the
input at the candidate points where `S` and `C` are positive reals, at least three of them
(`a199Guard`; `peGuard` alone failed on `tan(7x+5)^{3/2}`, where the unified `⁶√sin` has no real
value at the points with `sin < 0` that the input's `∛sin` has). Then `(b, q)`: `u = S` first, `q = 1`
and the orders of the roots of the complementary atom. The early route (hyperbolic reading, a
radical of order ≥ 3 of an exponential radicand) exists for w281, on which the chain spent 16 s
(default, strict) and more than 25 s (`--ref`, `--nocert`) before the late routes.

**Results** (Mac mini, `--ref`, before = main binary 6b35301 → after): see the final report's
tables (`work/before-table.txt`, `work/after-table.txt`, `work/cbefore_*`, `work/cafter_*`):
w279, w280, w281, w282, w284 O/T → N (0.1–0.6 s); w312 O → N (0.3 s); r6000 O → E (0.5–1.9 s); r6001
O → E (2.1–2.3 s); r4001, r4002 O → N (0.3–0.4 s); r4000 O → O. Default mode: w281, w312 and
`tanh(x)^{1/3} cosh x` went from no answer at 16 s to N in 0.2–0.4 s.

**Benchmarks** (clone with the 25 vectors, Mac mini at load 10–26): default, `--total`, `--ref`: ok 6014,
wrong 0, timeout(20s) 0; `--nocert` 60: ok 6014, wrong 0, timeout 0. Against `tests/baseline*.txt` and the
a190–a196 merge run: changed 0, missing 0, new 25 in each mode. The slowest new vector is
`sinh(3x+2)^{5/2}/cosh(3x+2)^{5/2}` (3.7 s default, 3.2 s `--total`, 2.9 s `--ref`, 2.5 s `--nocert`). Totals
are 1.4–1.9 times the merge run, row for row (no row faster), which is the machine's load: run one after the other at the same load,
the main and the new binary take the same time on the slowest rows (5.6/5.9, 4.1/4.2, 6.2/6.5, 7.0/7.0 s).
`tests/proposal-only.txt` (default, `--ref`): ok 17, unchanged against its baseline and a196's runs.

## a202 (2026-12-21): `log x = Q(y)` read in `y`; `y³ where y⁶ = x²(x + 1)³`; budgets on the curve front end and on the reference function

Continues `notes/survey194.md` after the a196 section (cause 1, the eight logarithmic inputs with
poles: w026, w029, w030, w083, w034, w035, w018, w091; a193's report items 1, 2, 7; a196's five
n007 siblings). Files: `Mixed/Where202.lean`, `CLI/Where202.lean` (new); `Main.lean` (one import,
`a202Bud`, `RTB_MSR`, the `where` routes in `whereF` under a clock, two lines in the `--nocert`
and `--ref` branches); `RischTragerBronstein.lean` (two imports). Standard axioms.

**The hang of `y³ where y⁶ = x²(x + 1)³`.** `sample` on the default mode at 25 s:
`answer → algText → algTotal → frontIntegrate → elMW → decideTotal → decideCurveQ → stageNF →
autoGlobal → autoIntBasis → ibLoopAt → ibStepAt → bivEval` with `CPoly.mul`/`hermiteLoop` over
`NFC` (an integral basis of the curve over number fields). `Main.answer` calls the curve front
end `algTextR` synchronously in every mode, before `withThree`/`withTwo`; on this curve
`radCurveText` reads `y = root(G, 6)` but `refTextE` has no decider for `root(G, 6)³` (a193's
eigen route is in `Main`, after `CLI/Parse.lean`), so the input falls through to `algText`.
Fix: `a202RadEigText` (before `algTextR`, every mode) — the reading `Uni.radRead` and the value of
`Uni.radDecideD Uni.uDecideEigRed` (else `uDecideEigMix 6`), correct on the curve by
`radDecideD_spec` (the two deciders are `UCorrect`: `Uni.uDecideEigRed_correct`,
`Uni.uDecideEigMix_correct`, from a193's `UOK` theorems), gated as `a193EigRedText` (radicand not
squarefree, `uDecideEigSum` silent). The suite has no `where` vector with such a radicand. And the
`where` routes (`a202NKText`, `a193EigRedText`, `a202RadEigText`, `algTextR`, in the old order)
now run in `whereF`, in their own thread for at most 16 s in the default and strict modes (on a
`where` input) and for at most `RTB_MSR` with `--ref`/`--nocert` when `a202RadWhereGate` (a
radical curve, radicand not squarefree) holds. Siblings: `y²`, `y⁴`, `y³ + y²` (E), `x y³`
(E) and `y³` (N) on `y⁶ = x²(x³ + 1)³`: decided in 0.1 s in all modes; `y`, `y³/(x + 2)` on
`y⁶ = x²(x + 1)³` and `y³ where y⁶ = x²(x + 1)³(x + 2)`: refused at 16.1 s (default, strict) and
15.1 s (`--ref`, `--nocert`), before: over 25 s in all four modes.

**n007's siblings.** `sample` with `--nocert` and `--ref`: `refText → … → refTextE → uDecideS →
towerSearch → (run of the proposal sqrtTower) → frontSqrtSum → elM → hermiteLoop →
solveBezout → egcdAux` over `COps.algExt`: the component without `θ` is integrated over the
tower `x, log x, eˣ`; its denominator (`(eˣ + log x − 1)²` and the like) makes the Bezout
coefficients grow without end. `uDecide` alone answers `none` at once on n007 (`uClass` false):
the whole time is in the search. `elM`, `towerSearch`, `uDecideS` are untouched (all upstream);
the call is wrapped instead: `a202Bud` runs the reference function in its own thread for at most
`RTB_MSR` = 15 s when the input is one root over a tower of at least two exponentials and
logarithms (`a202TowerGate`), then refuses. Of 211 suite vectors with a root, an exponential and
a logarithm, the slowest takes 6.7 s with `--ref`/`--nocert` (`exp(x)*sqrt(exp(4x) − exp(2x) +
log(x)²)/(log(x)(exp(2x) − 1))`, N). n007 `--nocert` and the five siblings `--ref`/`--nocert`:
15.1 s refusals (before: over 25 s). Not decided: the candidate of `towerProp` (a196) does not
exist for them, and no step budget can be put inside `elM` without editing it.

**`log x = Q(y)` read in `y`** (`Uni.LS202`). `evL x y t e`: the integrand with `log x ↦ t`;
`rd Q`: `x ↦ exp(Q(u))`, `y ↦ u`, `log x ↦ Q(u)`; `lsRead Q e = rd Q e · exp(Q(u)) Q′(u)`;
`rd_nodes`: the only node is `exp(Q(u))`; `rd_val`: the value at `u = y`, `exp(Q(u)) ↦ x` is
`evL x y (Q(y)) e`. `lsDecideD_spec`: with `x′ = 1`, `x t′ = 1`, `Q(y) = t`, `E` generated over
`Kc` by `x, y, t`: `φ = x Q′(y)` has `φ y′ = 1` (`aeval_deriv_rat`), the derivation
`rescale dE φ` has the same constants, gives `y` the derivative `1` and `x` the derivative
`Q′(y) x = (Q(y))^δ x`, so `fun _ ↦ x` realizes the reading in the variable `y`, the field is
generated by `y` and `x` (`t = Q(y)`, `P_mem`), and the value is `φ · evL x y t e`; a `UCorrect`
decider's answer is then the decision for `evL x y t e` (`hasElementaryIntegral_rescale_iff`).
The CLI (`a202LogSwapText`) reads the equation as `F(y) + c log x` (`PE.a202LinLog`, `c ≠ 0`,
`deg Q ≥ 2`), the integrand in `x, y, log x` (`PE.a202EE`), and hands `ueToPE (lsRead Q e)` (its
`toUE` checked to be the reading) to `refTextE` with the mode's search flags. `a202NKText`: a193's
answer when it decides, else this reading when it decides, else a193's refusal. Targets (main
→ clone, seconds, default/strict/ref/nocert): w035 `1/(x(y² − 1)²)`, `y³ − 3y = log x`: refused
1.8–1.9 → E 2.2–2.4; w018: refused 7.8–8.1 → E 9.3–9.7 (a193's refusal first; not a vector);
`1/(x(y² − 2))`: refused 1.9 → E 2.5–3.2; `1/(x log x (y − 1))`: refused 3.3–3.5 → E 3.6–4.8;
`1/(x y (y + 3))` on `y⁴ + y = log x`: E 8.5–10.2 (not a vector); w026 (E), w029 (N), w030 (E),
w083 (N), w034 (N), w091 (N): already decided on main (a193's routes), unchanged.

**A trap of the benchmark script.** a193's refusal ends with "… the trace test (nk_trace_nec)
does not prove that the integral is not elementary": `scripts/bench.py` (and any script that
looks for `not elementary` in the answer lines) reads that refusal as **N**. On main, w035,
w018, `1/(x(y² − 2))`, `1/(x log x (y − 1))` (all E) would be counted WRONG and every refused
N input of that route counted ok. The four are decided now; the refusal text is unchanged
(a193's file), so an N vector refused by a193 and not read by a202 would still pass the
benchmark silently. Proposed: reword the refusal ("… does not decide …").

## Cause 6: a curve over ℚ with one logarithm or exponential on top (a201)

Continues `notes/survey194.md` (cause 6 of the 96 default-mode non-answers).

**Where the time went.** `sample` on the main binary (6b35301), `--ref` and default mode: every one
of w379, w395, w397, w398 reaches `Uni.runRadTower` (w379 after Euler's substitution
`w = x + √(x²+1)`, on `y² = 8x⁷ − 24x⁵ + 64x⁴ + 24x³ − 8x`), i.e. `integrateKum` / `elM` over the
curve, the class of `elM_decides_any`. 100 % of the samples were in the parametric Risch solver on
the curve: for w395/w397 in the tower certificate `certC` (`paramLimC 0 = curveRde` on `z′ = β·(1/x)`),
for w398 in `elMW → rdeSolM → curveRdeL → curveRdeG`. Inside: 70 % `scaledWs` (the columns cleared
by the *product* of their denominators; on `y³ = x³ + 1` with `rdeE = 19` the product has degree in
the hundreds) and 30 % `nullBasis`. Interpreted, the `certC` call alone: 33.7 s with `curveRde`,
1.2 s with `curveRdeFast` (the lcm version of `Mixed/CurveRdeFast.lean`, written by an earlier agent
and never wired in).

**What was done.** No new route: `elM` is already the complete decider of the class (both answers,
`elM_decides_any`), so the task's "direct route" (Risch equation on the function field, polynomial
part by degree bounds, residues by a192's `TorsNeg`) was not needed for these inputs.
`Mixed/CurveRdeCs.lean` proves the product- and the lcm-scaled solvers equal as functions and
installs the lcm one with `@[csimp]` for `curveRdeG`, `curveRdeL`, `curveRde`
(`CPoly.nullBasis_congr`: `nullBasis` keeps the first independent columns and records, for each
dependent one, its unique coefficients on them, so it depends only on the linear relations of the
columns; `Curves.flat_rel`: the Kronecker flattening is injective on blocks of the bound;
`Curves.sameRel_cols`: the two column lists differ by the factor `prodQs/lcm ≠ 0`, through
`scaledWsLcm_cross`). Imported by `Mixed/MTAlg.lean` (the csimp acts on code compiled after it:
`certC`, `elM`, `elMW` and everything above; `LogCurveDecide`, `LTExact`, `ExpCurve*` below MTAlg
keep the product version).

**After** (load 15, s, default / `--total` / `--ref` / `--nocert`): w379 N 3.9 / 5.8 / 3.6 / 4.5,
w395 N 6.3 / 5.0 / 5.2 / 5.0, w397 N 7.9 / 8.2 / 8.0 / 8.0, w398 N 2.6 / 2.2 / 2.2 / 2.9 (all four
before: no answer at 16 s, 25 s alarms in `--ref`/`--nocert`).

**What is left in the time.** `nullBasis` (`linSolve` re-eliminates all the independent columns for
every new column: O(N k² m)); an incremental echelon form with the transformation tracked
(`work/t2.lean`) took 0.15 s against 1.5 s on the `certC` system (61 columns, 69 rows,
interpreted). It would be another `@[csimp]` (`nullBasis = nullBasisInc`, by the same uniqueness
argument as `nullBasis_congr`). The elementary `x² e^{∛(x³+1)}/(x³+1)^{2/3}` is still without
answer in `--total`, `--ref`, `--nocert` (the default mode answers it by `towerText`): `elMW`
(`rdeSolM`, `nullBasis`) and `decideTotal` on the curve (`decideLoop → NFC.extStep → irredQF →
BigPrime.bigData`, factoring).

**w375, r5000, r5002 (arcsine/arctangent on a curve that is not a conic).** The curve front end
reads only `x`, `y`, `exp`, `log` (`toEEy`), and the refusal at `CLI/Parse.lean` "sines, cosines or
arctangents together with the radical … (a curve that is not a conic)" guards it. In `elM` a
primitive level `.prim η` must be a logarithm: `certC` checks `η = v′/v` and `prdePrimC` puts
`(·, v)` into the logarithmic potential of the Risch equation one level down (`logPoly`,
`logBoundC`, `curveRdeL`). `atan u` has `η = u′/(1 + u²) = (1/2i)(log((1 + iu)/(1 − iu)))′` and
`asin u` has `η = u′/√(1 − u²)`, logarithmic derivatives only over `ℚ(i)`. So they need either
(a) `MTower` with curve codes over `ℚ(i)` (`BPoly`/`GFrac` over a number field instead of `ℚ`; the
CLI reading `atan u = (1/2i) log((1 + iu)/(1 − iu))`, `asin u = −i log(iu + √(1 − u²))`), or
(b) a primitive level whose `v` is replaced by `(c, v)` with `η = c v′/v`, `c ∉ ℚ`, carried through
`prdePrimC`'s potential and `certC`.
* w375 (`(asin(√x) ∛(1 − x))′`, E): after `u = √x`, `y⁶ = 1 − u²` (genus 2), `asin u` with
  `√(1 − u²) = y³` in the field: one primitive level over the curve: (a) or (b) plus the reading.
* r5000 (`e^{5 atan 2x}/(12x² + 3)^{1/3}`): on `y³ = 3 + 12x²` (genus 1), `θ = e^{5 atan 2x}` is
  hyperexponential over `ℚ(x)` (`θ′/θ = 10/(1 + 4x²)`), i.e. an exponential level over the
  primitive level `atan 2x`, or directly `θ = ((1 + 2ix)/(1 − 2ix))^{−5i/2}` over `ℚ(i)`. The
  decision is the Risch equation `q′ + (10/(1 + 4x²)) q = 1/y` in the curve field.
* r5002 (`1/((3 − 12x²)^{5/2} asin(2x)^{5/2})`): the base is the conic `w² = 3 − 12x²`, `t = asin 2x`
  a primitive with `t′ = 2√3/w` (needs `√3`), and `√t` a root *of the primitive*: a Kummer
  extension over the tower, the class of a182/a187/a190 (`uDecideKumX/K/SX`), with their tower
  extended by (a) or (b); the second radical is why the tool says "several different radicals".

## a198 (2026-12-21): trigonometric functions of non-polynomial arguments beside other nodes (cause 2)

**A logarithm as the variable** (`Uni.tDecideLX`, `Mixed/TrigLogVar.lean`). `lxTr L e` reads an
expression as `ẽ(u)·xⁿ` (`x ↦ x¹`, the logarithm `L = log(c xᵏ)` ↦ `k u`, constants and the other
nodes of `ẽ` unchanged; sums need equal `n`), `lxTrT` the same on `UT` (sines and cosines of
multiples of `b`, `n = 0`). `tDecideLX T b e`: the shadow nodes are all `L` (`lxLog`),
`b = b̃(u)` with `n = 0`, `e = ẽ(u, S, C)·x⁻¹`; then `T b̃ ẽ`. Proof (`tDecideLX_spec`, for any
`T` with `tDecide_spec`'s shape, `TSpec`): `u := ρ(L)/k` has `u′ = 1/x` (the log clause of
`Realizes`, `lxTr_none_deriv` for the constant `c`); with `D = x d/dx` (`rescale`) `D u = 1`,
`D x = x`, `D S = (D b̃) C`, and `HEI(f) ↔ HEI_D(x f)` (`hasElementaryIntegral_rescale_iff`);
`x f = ẽ(u, S, C)`; `lx_core`: `T`'s answer is the decision in `N = Kc(u, S, C)` (images of the
abstract model by `lx_val_map`, `lx_valT_map`), carried to `E = N(x)` by `hei_iff_steps` with
the exponential step `x`, `D x/x = 1 ∈ N`. Gates in the CLI (`a198LogTrigText`): some argument
not a polynomial in `x`; every argument a polynomial of degree ≥ 1 in `u` (their base by
`polyBase`, multiples read by `PE.toUTrig`); one logarithm `log(c xᵏ)`, `k ≥ 1`. In every mode,
before the other routes, in a thread for at most 4 s (`withLimitA`).

**A fourth exponential with a real part** (`Uni.lx2DecideR`, `Mixed/LaurentExp2R.lean`): a188's
`lx2Try` with the gate `T = exp(q_T + i s_T)`, `q_T` of degree ≥ 1 in `v₂` (instead of
`q_T = 0`); `T`'s transcendence by `hom_exp2Base_gen` with the group `{m q_T + κ s}`, the
leading-coefficient code `xe2LC` for `η_T`; `θ = exp(i s_θ)` stays transcendental over
`ℚ(i)(x, v₁, v₂, T)` (a relation would give `m q_T′ = 0`: `kappa_zero_SQ3`). The residue test is
a188's (`lauCheckWithη_sound`); "not elementary" only. CLI `a198LauExp2RText`: on an answer that
starts "unsupported", "outside the class" or "no answer", in every mode.

**The 16 inputs of cause 2** (main binary → clone, 30 s cap; `--ref` / default):

| id | want | before `--ref` | before default | after `--ref` | after default |
|---|---|---|---|---|---|
| r4005 | E | timeout | unsupported 16.1 s | **E 0.31 s** | **E 0.30 s** |
| w277 | ? → N | outside 0.23 | unsupported 0.33 | **N 0.37 s** | **N 0.77 s** |
| g020 | ? | outside | unsupported | outside | unsupported |
| o036, o040 | E | outside | outside | same | same |
| o046 | N | outside | outside | same | same |
| w466 | E | timeout | no answer 16 s | same | same |
| w502 | N | timeout | no answer 16 s | same | same |
| w473 | E | outside | unsupported | same | same |
| w474 | E | outside | outside | same | same |
| w494 | N | outside | unsupported | same | same |
| o031 | E | outside | outside | same | same |
| w262 | E | outside | unsupported | same | same |
| w497 | N | outside 8.8 s | outside 10.5 s | same | same |
| o035 | E | timeout | no answer | same | same |
| g042 | ? | outside | unsupported | same | same |

w277 `exp(exp(exp x)) tan x` is not elementary: the residue of `T tan x` at `θ² = −1` is a
constant times `T`, `T′ ≠ 0`. Not done, and why: g020 (tangent inside a sine, two different
tangent arguments), o036/o040/o046 (the logarithm of a non-monomial `x^{2/3} + 1`,
`(x²+1)² + 1` with radicals of `cos` of it: `lxTr` needs `log(c xᵏ)`; a general `u = log g`
would need `x` algebraic over `Kc(u, …)`), w466/w502 (sine of a cube root under a radical of
`2 + cos(…)/(…)`: trigonometric functions inside radicals), w473/w494 (`sin(√(atan(asinh(log x))))`:
nested inverse functions inside the argument; the change of variable `u = log x` leaves
`asinh u`, `atan` and a square root, outside `tDecide`), w474 (tangent of an algebraic-logarithmic
quotient), o031 (`sin(x)^{1/3}` beside `asin`), w262 (an arctangent of `exp(exp x)` beside
`cos x`: E needs the antiderivative `sin x atan(exp(exp x))`, a certificate route), w497
(`x tan x` beside a nested radical), o035 (`tanh(exp(1/√(sin(x²+3)+2)))`), g042 (`tanh(cosh(x/3))
asin(x/2)`, no trigonometric function of the kind of this cause).

17 new vectors (`# a198`): 8 E of `tDecideLX` checked by differentiating with sympy, 4 N of
`tDecideLX` (`u tan u`, `cos(u²+1)`, `tan(u)/u`, `sin(u)/u` by residues / Liouville's criterion),
5 N of `lx2DecideR` by residues at `θ² = −1` or `θ = −i` after Hermite reduction.

Benchmarks on the clone with the 17 vectors appended (6006 vectors): default ok 6006, total ok 6006,
`--ref` ok 6006 (all at 20 s), `--nocert` ok 6006 (60 s); wrong 0, timeout 0, no status changed
from `tests/baseline*.txt`, slowest 10.2 s (default, an older vector), new vectors at most 1.5 s.
Of the 169 E suite vectors with a logarithm and a sine, cosine or tangent, 4 now take
`a198LogTrigText` in the default mode; none of them lost an antiderivative (each compared with the main binary's output).


## a203 (2026-12-21): the benchmark's answer classification, audited

**The trap.** Before a203, `scripts/bench.py` classified an answer by searching every line not in
brackets. It took the first match in this order: "outside the class", then "not elementary", then
"elementary", then "no answer". Any refusal, reading note or sub-answer that contained those words
could therefore decide the class. a202 found one case: a193's non-Kummer refusal ended with "does
not prove that the integral is not elementary" and was read as N. a202 reworded it to "does not
settle the question either".

**The strict reading.** `rtb` prints `∫ <input> dx`, then the answer lines, each indented by two
spaces (`Main.lean`, `answer`: `pre ++ lines`). The readings and the integrand come first
(`read as …`, `integrand = …`, `substitution: …`). Then one line starts with a fixed word:
`elementary`, `not elementary`, `outside the class`, `no answer`, `unsupported` or `parse error`.
The antiderivative, the tags and the notes follow. Sub-answers are indented by four spaces: the
terms of a long sum (`CLI/LongSum.lean`) and the other branch of a radical's sign (`Main.lean`,
`lsB`). `bench.py`'s `verdict` takes the first two-space line that starts with a fixed word,
followed by a non-letter or the end of the line. No other text counts, and a line that has none of
these words gives REJECT. The old classifier (`old_verdict`) is still computed. Each vector whose
class differs is printed (`changed  <want> old X -> Y <input> | <answer line>`), with a count line
placed before the three summary lines, so `tail -3` still gives the summary. In the default mode
the *outside the class* count is now printed whenever it is non-zero; before, it was counted but
not shown. `RTB_BIN` selects another executable.

**Audit of the CLI texts** (`tools/scan_strings.py` in a203's scratch dir). The script groups
string literals joined by `++` and skips comments. In `CLI/*.lean` and `Main.lean` it found 728
chains that contain "elementary": 575 verdict lines or their continuations, 110 bracketed tags and
43 other chains. Each of the 43 was read by hand. Most are continuations of tags (`…]`), or reading
notes printed only together with a decision (`a173ExpAddText`, `a169ExpNegText`,
`a169RootExpText`, `a179ReadText`, `a162ExpConstText`, `a163TanText`, `a160SinhText`: all gated by
`a155Decided` or built around a decision). Others are long-sum and branch lines indented below the
verdict. The library outside `CLI/` has two such chains (`Torsion/Emit.lean`: Lean source emitted
to a file; `Mixed/FrontIntegrate.lean`: a line of an elementary answer). Three texts could be
misread:

| text | where | old harness | after a203 |
|---|---|---|---|
| "… have an elementary integral together …" (the `log(root(a, n)) = log(a)/n` reading, printed before any answer) | `CLI/Parse.lean`, `a179Pre` | E when the answer is `no answer`/`unsupported` | "HasElementaryIntegral holds for the input and the reading together" |
| the same (the `root(exp u, n) = exp(u/n)`, `root(A^(nj), n)`, merge reading) | `CLI/Read196.lean`, `a196Pre` | E, likewise | the same rewording |
| "unsupported: the integrand is outside the class of the curve front end" (twice) | `CLI/Parse.lean`, the `where` curve front end | OUTSIDE (not REJECT); in the default mode not even printed in the summary | "… beyond the class …" |

Shown on a real input: `log(sqrt(x^2+1))*root(x^5+x+1,3)/sqrt(x)` gets the a179 note followed by
`no answer within the time limit (16 s)`. The main binary under the old classifier counts it as
**E** (`changed E old E -> NOANS`). With the reworded text, the old and the strict classifier
agree (NOANS). Synthetic outputs (a193's old refusal, the note followed by no answer, the curve
front end's refusal, a long sum with an N verdict and E sub-answers, an E with a branch, a word
like `elementaryish`) are classified as intended (`checks/verdict-unit.out`).

The CLI also reads its own answers loosely in two places (behaviour, not text, so left
unchanged). `hasAntiLines` (`CLI/RadSign.lean`) looks for "not elementary" in any unbracketed
line. `Parse.lean` (`integrateText`, about line 8358) tests `(l.splitOn "elementary").length > 1`
on the core's lines.

**Result on the whole suite** (6082 vectors, main binary, strict harness, four modes): the
classification changed for **0** vectors in every mode. No suite vector was counted correct
through a misread, and none was counted wrong or outside the class through one. The four modes with the reworded binary and a203's 4 vectors appended (6086 vectors, load 12–17,
two modes at a time): default ok 6086 (3952 s, slowest 10.5 s), `--total` ok 6086 (4125 s, slowest
12.6 s), `--ref` ok 6086 (2060 s, slowest 7.9 s), `--nocert` ok 6086 (1966 s, slowest 7.8 s); wrong 0,
timeout 0, 0 classification changes, no status changed from `tests/baseline*.txt`; the new vectors
take 0.04–0.35 s.

4 new vectors (`# a203`) whose answers carry the reworded reading notes:
`log(root(x,3))*sqrt(x)` (E), `root(exp(2*x),4)*x^2` (E), `log(sqrt(x+1))*sqrt(x^3+x+1)` (N),
`root(exp(x),2)/x` (N). The checks are in `newvectors-checks.tsv`.

**Not done:** `scripts/bench.sh` and `scripts/bench-total.sh` still use the loose reading
(`grep "not elementary"` over all lines, bracketed ones included). They need GNU `timeout`, and
`bench.py` replaces them on the Mac.

## a204 (2026-12-21): the curve Risch solvers by an incremental `nullBasis` and a low lcm `@[csimp]`

Continues `notes/survey194.md` (after the a201 section "Cause 6: a curve over ℚ with one logarithm or
exponential on top").

**What a201 left.** After `curveRdeG = curveRdeFastG` (lcm scaling), w395/w397 still spent about 70 % of
their time in `CPoly.nullBasis`: `nsStep` calls `linSolve` on all independent columns found so far for every
new column, so the elimination is redone from scratch for each column (cubic in the number of columns,
times the column length). The curve solvers compiled before `Mixed/MTAlg.lean` (`LogCurveDecide`,
`LTExact`, `ExpCurveDecide`, the curve lifts) still ran `curveRde` with product scaling.

**What is new (two files, one import line in `Mixed/CurveRdeComplete.lean`).**

* `Mixed/NullBasisInc.lean` (imports only `Computable/NullSpace.lean`). `CPoly.nullBasisInc` keeps,
  next to the `nsStep` state, an echelon form of the independent columns: rows `(r, d, κ)` with
  `r[d] ≠ 0`, later rows vanishing at `d`, and `κ` the combination of the independent columns giving `r`.
  A new column is reduced once by the rows (`Inc.incRed`). If the rest is zero, the accumulated
  combination, padded to the number of independent columns, is the solution, and the relation
  `sub x.2 (lcombL a ρ)` is recorded exactly as `nsStep` records it. Otherwise the rest becomes a new row.
  * Proof (`Inc.incStep_spec`): the invariant `IncInv` says the rows are the stated combinations, are
    in echelon form, and **a combination of the independent columns that vanishes at every pivot
    position is zero**.
  * With it, a zero rest gives a solution. `linSolve` then returns some solution
    (`linSolve_complete_map`), and it is the same one because the columns are independent
    (`NsInv.1`, the argument of `nullBasis_congr`).
  * A non-zero rest means there is no solution, since a solution would make the rest a combination
    vanishing at all pivots.
  * The invariant survives a new row: split the new coefficient off, the old part vanishes at the old
    pivots, then the new coefficient times `rest[d]` is zero.
  * So `incStep` performs `nsStep` exactly (`Inc.incFold_spec`), **`CPoly.nullBasis_eq_inc`**, and
    `@[csimp] CPoly.nullBasis_eq_nullBasisInc : @nullBasis = @nullBasisInc`.
* `Mixed/CurveRdeLow.lean` (imports `Mixed/CurveRdeSound.lean` and `NullBasisInc`). It repeats a201's
  lcm argument directly on `curveRde`, under the new namespaces `CPoly.Low` / `Curves.Low` so that it
  does not clash with `Mixed/CurveRdeCs.lean`, which is imported beside it from `MTAlg` on.
  * It contains `scaledWsLcm` with its exact divisibility check, `nullBasis_congr`, `flat_rel` and
    `sameRel_rdeCols`.
  * It proves **`Curves.Low.curveRde_eq_lcm : curveRde Fc h ws = curveRdeLcm Fc h ws`** and
    `@[csimp] curveRde_eq_curveRdeLcm`.
* `Mixed/CurveRdeComplete.lean` imports `CurveRdeLow`. It is the lowest common ancestor of
  `CurveRdeG`, `CurveRdeFast`, `LogCurveDecide`, `LTExact`, `ExpCurveDecide` and the curve lifts. So
  every one of them is compiled with the incremental `nullBasis`, and the callers of `curveRde` among them
  run the lcm solver.
  * `MTAlg` and above see two `@[csimp]` targets for `curveRde`, a201's `curveRdeF` and `curveRdeLcm`;
    both are proved equal to it and both are fast.
  * Rebuild: 1022 of the 2221 `rtb` modules, 52 min on the Mac (one build).

**Times** (answer and seconds, default / `--total` / `--ref` / `--nocert`, main binary → a204 binary, Mac load
12–16, `work/before.out`, `work/after.out`, `work/cands_old.out`, `work/cands_new.out`):

| input | before | after |
|---|---|---|
| w395 `log(x)*(x**3 + 1)**(1/3)` | N 3.6 / 3.6 / 3.6 / 3.8 | N 1.0 / 0.7 / 0.8 / 0.6 |
| w397 `log(x**3 + 1)/(x**3 + 1)**(1/3)` | N 6.5 / 6.6 / 6.4 / 6.4 | N 1.5 / 1.4 / 1.1 / 1.3 |
| w398 `exp((x**3 + 1)**(1/3))` | N 2.0 / 1.9 / 1.9 / 1.9 | N 0.4 / 0.4 / 0.3 / 0.3 |
| `log(x)/(x**3 + 1)**(1/3)` | N 4.9 / 4.6 / 4.7 / 4.5 | N 1.2 / 0.8 / 0.8 / 0.8 |
| `log(x)*(x**3 + 1)**(2/3)` | N 4.7 / 4.9 / 4.7 / 4.6 | N 0.8 / 0.8 / 0.8 / 0.7 |
| `exp((x**3 + 1)**(1/3))/x` | N 2.2 / 2.2 / 2.0 / 2.2 | N 0.3 / 0.3 / 0.3 / 0.3 |
| `log(x)/(x**3 + 1)**(2/3)` | N 5.0 / 4.5 / 5.1 / 4.7 | N 0.7 / 0.8 / 0.8 / 0.7 |
| `log(x**2 + 1)*(x**3 + 1)**(1/3)` | N 7.0 / 7.0 / 7.1 / 6.7 | N 1.8 / 1.7 / 1.7 / 1.6 |
| `log(x)*(x**3 + 2)**(1/3)` | N 4.9 / 5.3 / 4.8 / 5.5 | N 0.7 / 0.7 / 0.7 / 0.7 |
| `log(x)*(x**3 - x)**(1/3)` | N 5.2 / 5.0 / 4.5 / 4.7 | N 0.6 / 0.6 / 0.7 / 0.6 |
| `exp((x**3 + 2)**(1/3))`, `exp((x**3 - x)**(1/3))` | N 2.1–3.0 | N 0.3 |
| w379 `log(x + sqrt(x**2 + 1))/sqrt(x**3 + 1)` | N 3.3–4.7 (three alternating runs) | N 2.3–3.6 |
| `x**2*exp((x**3 + 1)**(1/3))/(x**3 + 1)**(2/3)` (E) | E 1.1 / – 16 / – 30 / – 30 | unchanged |

w379 is now dominated by building the columns, not by solving them. Sampled (`--ref`), 75 % of the time is in
`mchainW → curveRdeF → rdeColsFastG → rdeOpF`, that is, the derivation of the basis codes in `GPoly`
rational-function arithmetic (`COps.algExt`, `redFrac`, `egcd`). The next speed-up there would cache
`rdeOpF` on the basis `bcodes`, which is the same for every call with the same denominator and bound.

**Where the elementary `x² e^{∛(x³+1)}/(x³+1)^{2/3}` (`= (e^{∛(x³+1)})′`) spends its time.** This is not the
curve Risch solver. Sampled on the new binary (`--ref`), 100 % of the time is in the same place:

* the call chain is `runRadTower → frontIntegrate → elMW → decideTotal → decideCurveQ → decideLoop →
  stageNF → autoGlobal → certAtAuto`;
* the work there is `puiseuxAt` / `npRec` (Puiseux expansions at the places) and `NFC.rootsInZ`;
* in other words, the algebraic integration of a coefficient on the curve over a number field.

It still has no answer in `--total` (16 s), `--ref` and `--nocert` (30 s). The default mode answers it in
1 s through `towerText`. The same holds for `x² e^{∛(x³+2)}/(x³+2)^{2/3}`. The next step would be to read
`e^{y}` with `y′ = x²/y²` as the tower `ℚ(x, y, θ)` and recognise `x²/y² · θ = θ′` directly, or to speed up
`certAtAuto`'s Puiseux expansions. Neither is a `@[csimp]` replacement of a solver.

**Not done.** Other `nullBasis` callers compiled below `CurveRdeComplete` (the hyperelliptic and torsion
deciders, `Algebraic/Ell*`, `Torsion/*`, `Computable/Nest*`) keep the old elimination. Moving the import
into `Computable/NullSpace.lean`'s first dependents would rebuild 1607 `rtb` modules, and no measured
target needed it. Specialised copies (`nullBasis___at___…`) compiled in those modules still appear in
profiles of other inputs.

## a205 (2026-12-21): an arctangent as the primitive level on top of a curve (w375, r5000, r5002)

Continues `notes/survey194.md`, the paragraph "w375, r5000, r5002" of a201's cause-6 section.

**Which of (a)/(b).** Neither in full: (b) — a primitive level `η = c v′/v` with `c ∉ ℚ` carried
through `certC` and `prdePrimC` — changes `MixHyp.log`, which is used by `mix_structure`, the balanced
case of `prdePrimC`, `MTStepP`'s `hE` and `MTElemTower`; every one of the many users of `mspecs`
would have to be re-proved, inside low files. Instead the arctangent is admitted only as the **top**
level of the tower (nothing above it), in new files, and `elM`'s step at that level is re-proved
without `MixHyp.log`:

* `atanLevel` (codes): `η (1 + b²) = b′` (`b` the code of the argument), `1 + b² ≠ 0`, and every
  solution of `paramLimC [η]` has a zero first coefficient (no `z` with `z′ = η`). `certAtan = certC ∧
  atanLevel`.
* `MTower.atan_tr_nd`: with `certAtan`, the level is transcendental (`T.Tr (n+1)`) and `η` has no
  antiderivative in `F n` — the two facts the step uses from `MixHyp.tr`/`nd` (the transcendence of a
  primitive whose derivative has no antiderivative below: `Tr` of a primitive level, as in
  `MTElemTower`).
* `MTower.isElementary_atan`: `L` is elementary over `F n` once the constants contain `ι`, `ι² = −1`:
  `w = (1 + ιB)/(1 − ιB)`, `(2ι t)′ = w′/w` (`isElementaryExtension_log'`; the identity is
  `linear_combination (2j) hη − (2j E B²) hj²`). This replaces the `hE` of `elM_step_prim`, which
  came from `MixHyp.log`.
* `MTower.elM_step_atan`: `elM_step_prim`'s proof with that `hE` (constants algebraically closed:
  `IsAlgClosed.exists_root (X² + 1)`), the lower levels by `elM_decides` (the old theorem: they
  are the curve, level 0); `elMA_decides_any` lifts to `AlgebraicClosure` as `MTFinal` does;
  `elMA_sound` is the statement the front end uses (both answers, any constants).

Front end (`Mixed/AtanKum.lean`): one root `ⁿ√p(x)` (`kumC`, `kumOK`, `curveShape`, as
`UnifiedTrigSub`'s Kummer readers), one arctangent `atan u`, `u` without `atan u`; `toEEa` maps
`ⁿ√p ↦ y`, `atan u ↦` a placeholder log node of level 0 (`akPH = log(−7919)`, only a name: `comp`
maps it to `t₀`), everything else rational; `toEEa_val`; `ks = akKs η` with `η = b′/(1 + b²)` on
codes; `atanKumRun_ok : UOK` by `exists_kumBase`, a one-level `MTower` whose `ts 0 = ρ(atan u)`, its
derivative from the atan clause of `Realizes`, and `elMA_sound`. `atanKumA`: also after
`w = root(x, k)` (`uDecideRtG_spec`), so `atan(√x)` over `√(x³+1)` becomes `atan w` over `y² = w⁶ + 1`.

**Time.** `sample` on `atan(x)/∛(x³+1)` (`--ref`, 6.7 s, user 6.1 s): all of it in the curve Risch
solver `curveRdeF → curveRdeFastG → nullBasis/linSolve` (a201's "what is left"): `atanLevel`'s
`paramLimC [η]` (20 %) and `mchain`'s two calls (80 %; the first, `j = 2`, has right-hand side 0 and
is wasted, inside `elM`). On `y³ = x³ + c` (three places at infinity) these are 6–9 s at load 15; on
`y³ = x³ − x + 1`, `y³ = x⁴ + 1`, `y² = w⁶ + 1` 0.5–3 s. One input with a large curve ran past
40 s (`atan(√x)/∛(x³+1)`: `y³ = w⁶ + 1`), another (`atan(x)/(x³+1)^{4/3}`) reaches `decideTotal` on
the curve (`irredQF`, factoring) and does not end: hence the gate `a205Gate` (`n ≤ 3`, `deg p ≤ 4`;
with roots of `x` only `n = 2`, `deg p ≤ 3`, roots `√x`, `∛x`) and the route's own thread in
`Main.lean` (12 s, `RTB_MSA`), entered only on a refusal ("unsupported" / "outside the class").

**After** (clone, load 13–17, s, default / `--total` / `--ref` / `--nocert`; before: main binary
refused in every mode — "unsupported: sines, cosines or arctangents together with the radical …
(a curve that is not a conic)" in the default mode, "outside the class …" in the others, 0.1–2.5 s):

| input | after |
|---|---|
| `atan(√x)·√(x³+1)` | N 2.1 / 2.9 / 1.6 / 1.2 |
| `atan(√x)/√(x³+1)` | N 2.2 / 2.6 / 1.7 / 1.0 |
| `atan(√x)/√(x³+2)` | N 2.0 / 3.2 / 1.9 / 1.6 |
| `atan(√x)(x²+1)/√(x³+x+1)` | N 3.0 / 3.9 / 2.9 / 2.2 |
| `atan(x)/∛(x³+1)` (task's first target) | N 7.2 / 7.2 / 6.5 / 6.7 |
| `atan(x+1)/∛(x³+1)` | N 7.2 / 8.0 / 7.4 / 6.8 |
| `atan(x)·(x³+1)^{2/3}` | N 6.6 / 6.7 / 7.3 / 6.1 |
| `atan(x)/∛(x³+3)` | N 7.4 / 7.5 / 6.6 / 6.7 |
| `atan(x)²/∛(x³−x+1)` | N 7.4 / 7.7 / 7.6 / 7.0 |
| `atan(3x)/∛(x³−2)` | N 7.7 / 7.8 / 6.8 / 6.5 |
| `(atan x + 1)/∛(x³+1)`, `(atan x + x)/∛(x³+1)` | N 7–9 (measured with a first 8 s limit) |
| `atan(x²)/∛(x³+2)`, `atan(x²+1)/∛(x³+1)` | N in 10–12 s (`--ref`, before the route had its thread); refused at the limit under load 15 |
| w375, r5000, r5002, `e^{atan x}/√(x³+1)`, `asin(x)/∛(x³+1)` | unchanged: refused (see below) |

(The last four measurements are at load 12, with the final 12 s limit; the 4-mode run of the
whole list is `after_all.txt`/`after_targets.txt` in the agent's directory.)

`atan(x)·√(x³+1)`, `atan(x)·∛(x³+1)`, `atan(x)/∛(x³−x+1)` and the elementary derivatives
(`(atan(x) ∛(x³+1))′`, `(atan(x)² √(x³+1))′`, `(atan(√x) √(x³+1))′`, …) were already decided by
`primTopMix` (a177) and the certificate routes; their answers are unchanged (the route runs only on
a refusal).

**Not done, and why.**
* w375 (`(asin(√x) ∛(1 − x))′`): after `asin u = atan(u/√(1 − u²))` the expression has three roots
  of `1 − x` (orders 2, 3, 6) and `√x`; `atanKumRun` takes one root. Needed: the roots merged into
  one `⁶√(1 − x)` (a196's `a196Pre` merges equal orders only; orders 2/3/6 need the branch choice
  `√(1 − x) = (⁶√(1 − x))³`, as `uDecideSg` does for `√a`, `⁴√a`), then `w = √x` and `y⁶ = 1 − w²`
  (genus 2): inside the gate's sizes only after raising `n ≤ 3` to 6, with unknown time.
* r5000 (`e^{5 atan 2x}/∛(12x²+3)`) and `e^{atan x}/√(x³+1)`: an exponential **over** the arctangent
  level. The step at the exponential level needs the Risch equation over the arctangent level
  (`rdeOKM` at level 1 → `prdePrimC` with the arctangent as the primitive below), whose balanced case
  uses the logarithmic potential `(qH1, v)` with `η = v′/v` — exactly (b) inside `prdePrimC` and
  `mix_structure`. Alternatively the direct reading `θ = e^{5 atan 2x}` as a hyperexponential over the
  curve (`θ′/θ = 10/(1+4x²)` in `ℚ(x)`): an `.exp`-like level whose `a` is not a derivative in the
  field — again a change of `MixHyp` (`.exp a` asks `a = u′`).
* `asin(x)/∛(x³+1)`: `asin x = atan(x/√(1 − x²))` brings a second radical `√(1 − x²)`; one curve
  for both (`y³ = x³+1` and `z² = 1 − x²` together) is a non-Kummer curve, outside `atanKumRun`.
* r5002 (`1/((3−12x²)^{5/2} asin(2x)^{5/2})`): a root of the arcsine itself (Kummer over the tower),
  over `√3`; the arctangent is only admitted on top here.
* Speed on `y³ = x³ + c`: an incremental `nullBasis` (a201's `work/t2.lean`, 10× on its system) as a
  `@[csimp]`, and skipping `mchain`'s zero right-hand side, would bring these under 5 s; not done
  (both in files below `MTAlg`).

New vectors (`# a205`, 4 N): the four `atan(√x)` inputs above, N by the residue at `w = ±i` (forces
the coefficient of `t′` to vanish) and then a non-exact differential on an elliptic curve
(Chebyshev), `newvectors-checks.tsv`.

## a209 (2026-12-23): the residue criterion at a finite place of a curve over a logarithm

Continues `notes/survey194.md` after the a202 section (a193's report: the refusals after
`nk_trace_nec`, "the trace test is silent and no logarithmic part was found"; a193 "Not done 3",
the speed of `1/(x(y − 1)²)`). Files: `Mixed/NKResFin209.lean`, `Mixed/NKResFinBr209.lean`,
`Mixed/NKResFinTower209.lean`, `Mixed/NKResProp209.lean`, `Mixed/FrontNKRes209.lean` (new);
`CLI/NK193.lean` (one import, the refusal branch of `a193NKText`); `Mixed/FrontNKP193.lean`
(`divOut`, `nkCanc`, `nkCanc_spec`, two lines of `nkTry` and of each of its two proofs).

### What is proved

1. `Curves.CurveData.residue_fin` (`NKResFin209`). `S : CurveData C L`, `x′ = ω(x)`, a branch
   `x = a + Tᴺ`, `y = Y(T)` over a differential extension `K` of `C` with `a′ ≠ ω(a)`. If
   `f = v′ + ∑ cᵢ uᵢ′/uᵢ` (`cᵢ` constants of `C`, `uᵢ, v ∈ C(x, y)`) and the expansion of `f` has
   no coefficient below `T^{−N}`, then `N f₋ₙ = ρ (ω(a) − a′)` with `ρ′ = 0`. Proof: the local
   derivation of a141 (`sumOrd_eq_resW'`, `sBranch_order` of `Mixed/KWClass.lean`), where the
   derivative of `T` has order `1 − N`; `v′` contributes nothing at `T^{−N}` and `uᵢ′/uᵢ`
   contributes `ord(uᵢ)` times the leading coefficient of `T′/T`.
2. `LaurentSeries.quot_coeff`, `residue_quot_log`: the coefficient of `A/B` from the order `k` of
   `B` and the coefficient of `A` at `k − N`; no division of series.
3. `NKResFinBr209`: at an unramified place a truncation `Θ̃` with `F(a + T, Θ̃) ≡ 0 mod Tᴹ`,
   `F_y(a, Θ̃(0)) ≠ 0` determines a branch (Hensel) and the two coefficients are read on `Θ̃`
   (`residue_trunc_log`, `k < M`; `residue_trunc_logD` for a denominator in `t` alone, `k ≤ M` —
   with `M = 1` the truncation is the point `θ₀` itself, which is what the tower check uses).
4. `Differential.not_const_of_bezout`, `deriv_root_eq_zero`: a number-field place without any
   irreducibility test. `μ ∈ C[X]` with constant coefficients and `U₁ μ′ + V₁ μ = 1`: every root
   `α` is a constant. `A(α)/(η D(α))` is not a constant when `U G + V μ = 1`,
   `G = A^δ η D − A (η′ D + η D^δ)`: its derivative is `G(α)/(η D(α))² ≠ 0`.
5. `MTower.nk_not_elem_finRes` (`NKResFinTower209`): the tower statement, in the setting of
   `nk_trace_nec` (lift to an elementary extension, `TE.nkCurve`, the reduced operations `MOr`).
   `FR.finResChk Fc ks m η Pp fp D cp = true` ⇒ `∑ⱼ (fpⱼ/D) θʲ` has no elementary integral. The
   certificate `FinPl` is `(μ, u1, v1, pa, pb, qD, qF, uF, vF, uD, vD, uG, vG)`; the checks:
   `μ^δ = 0`, `μ′ ≠ 0`, `u1 μ′ + v1 μ = 1`, `pa^δ = 0`, `D ≠ 0`, `D(pa) = μ qD`,
   `F(pa, pb) = μ qF`, Bezout with `μ` for `F_θ(pa, pb)`, `D′(pa)` and `G`.
6. `Front.nkFinRes_sound`, `frontNKLogF_sound`, `frontNKLineF_sound` (`FrontNKRes209`): the
   front end on expressions, same hypotheses and conclusion as a193's `frontNKLineP_sound`
   (`¬ HasElementaryIntegral (num(θ)/den(θ))` for every root `θ` generating the field).

All depend on `propext`, `Classical.choice`, `Quot.sound` only (`axioms.txt`).

### The proposal (unverified, `P209.finResFind`)

`D` made monic over `ℚ`; for each irreducible factor `μ_D` (`ZFB.factorZB`) and `c ∈ {0, 1, 2}`:
`R(γ) = Res_t(μ_D(t), F(t, γ − c t))` by evaluation at integers and Lagrange interpolation; for
each irreducible factor `ν` of `R`, in `ℚ[X]/ν`, `g = gcd(μ_D(t), F(t, X − c t))`; when `g` is
linear its root is `t₀ = pa`, and `θ₀ = X − c t₀`; the Bezout data by the extended Euclid of
`GPoly` over the reduced operations. The first proposal that `finResChk` accepts is used.
`Kron.factorQ` (first version) took over 60 s on the degree-12 resultant of
`1/(y² − 2) − 7/(log⁴x − 18)`; with `ZFB.factorZB` the whole input takes 5.8 s.

### Wiring

`a193NKText`, last branch (the trace test passed, `nkTry` proposed nothing that closes):
`frontNKLogF` is tried; on `true` the answer is `not elementary` with the tag naming
`frontNKLineF_sound`; otherwise a193's refusal, text unchanged. a202's `a202NKText` calls
`a193NKText` first, so its reading of `c log x = F(y)` in `y` still runs after a refusal.

### Item 3 (speed)

`nkSubC` subtracts the logarithmic and polar parts with a common denominator and never cancels:
for `1/(x(y − 1)²)` the difference has the denominator `x(y − 1)⁵`. `nkCanc` divides numerator
and denominator by the proposed factors while both are divisible (`divOut`, at most 8 times each)
and accepts the result only after three exact checks modulo the curve (`Nu ≡ g Nu′`,
`De ≡ g De′`, `g w ≡ 1`), so the value is unchanged (`nkCanc_spec`). `1/(x(y − 1)²)`:
14.4 s → 8.5 s; `1/(x(y − 1)(y − 2))`: 10.0 s → 7.5 s; `1/(x(y − 1))`: 5.8 s → 5.5 s; outputs
identical. The rest of the time is `invModU` on the curve and `nkRedR` (not touched).

### Not covered

* a pole of order above 1, or a simple pole with a constant residue and no logarithmic part
  found by a193 (`1/(x(y − 1)) where y³ + y = log²x`: still refused);
* places ramified over `t`, places over a non-constant root of `D`, places at infinity;
* curves or reduced denominators with non-rational coefficients (the check allows them, the
  proposal does not search them);
* exponential top levels (the residue criterion at `t = 0` and `∞` is a different statement);
* `… where y³ + y = log(log x)²`: decided N with `--ref`/`--nocert` in 22 s on the VM (main:
  refused after 13.7 s), cut by the 16 s clock in the default and strict modes; `frontNKLogF`
  recomputes the reduction that `a193NKText` already did.
* The four-mode benchmark on the VM is not clean: five inputs unrelated to the change miss the
  tool's 15–16 s clock there, with the unmodified binary as well (`b_rerun.out`); to rerun on
  the baseline machine.

<!-- a211: continues notes/survey194.md; insert after the section "## a198 (2026-12-21): trigonometric
functions of non-polynomial arguments beside other nodes (cause 2)" (before "## a203"). -->

## a211 (2026-12-23): cause 2 after a198 — exact derivatives of a product of factors of the integrand

**What the nine inputs are.** a198 left o036, o040, o046, w466, w502, w474, o031, w262, w497. Seven
of them are an exact derivative `F′` (+ logarithmic terms), alone or plus one term without an
elementary integral, and in each `F` is a *product of factors that occur in the integrand*:

| id | `F` (or `L`) | the factors |
|---|---|---|
| w262 | `sin x · atan(e^{eˣ})` | `e^{ix} − e^{−ix}`, the arctangent node |
| o040 (o046 = o040 + `eˣ log x`) | `(x² + 2) √(cos(log((x²+1)²+1)))/(eˣ + 3)` | `x² + 2`, the radical node, `eˣ + 3` |
| o036 | `√(x²+3) sin(log(x^{2/3}+1)/(3 − x³ − 2x))/(2√(x²+3) + 1)` | `√(x²+3)`, `τ − 1/τ`, `2√(x²+3) + 1` |
| w466 (w502 = w466 + N term) | `1/√(2 + cos(∛(x+1))/(2 + 1/√(x+1)))` | the radical node |
| w474 | `tan(A) + log(asinh(x)² + 1)`, `A = √(x²+2)/((x+3)(log(x²+2)+2))` | `τ − 1/τ`, `τ + 1/τ`; the sum `asinh² + 1` |
| o031 | `log(1 + w²)`, `w = asin((x²+1)/3)/(∛(sin x) + 3)` | the sum `1 + w²` |

So neither a general reading `u = log g` (item 1 of the task) nor a new tower is needed for the
*elementary* ones, and a reading `u = log g` would not be sound in general anyway (`x` is algebraic
over `Kc(u)` only for special `g`; a198's argument). The existing checkers of exact derivatives
(`RTX.rtCheckE`, `RTX.rtDecidePR`: `e − L − R = q F′` in normal forms modulo the relations of the
radicals) are indifferent to what the arguments of the exponentials `τ = exp(i a)` are; they were
never given these `F`: the candidates of `AXS.cands`, `RTS.cands`, `TRX.rxCands` are monomials in
the nodes and `u t/u′`.

**The search** (`Uni.EP211.cands`, `Mixed/ExactProp211.lean`, untrusted). Atoms: `x`, the nodes, and
the sums that are factors of a term (`atomsA`; at most 48). Three points of the variety of the
nodes modulo `AXS.ell` (`AXS.points`), values and derivatives of every atom by dual numbers
(`AXS.evD`, `mkAt`). `dfs`: all products `∏ aᵢ^{±1}` of at most `K` atoms (`K = 4` up to 20 atoms,
else 3), each with its value `V` and derivative `V ∑ ±aᵢ′/aᵢ` at the three points for a few modular
multiplications. `targets`: the whole sum, the sums of at most three terms and their complements
(terms by `EXS.terms`, at most 48), keyed by the ratios of their values at the points; a product
whose derivative has the ratios of a target (hash table) gives `c G` with `c` by rational
reconstruction (`cstUE`: a rational with numerator and denominator at most 4096, or that times a
constant root node, `i`). The logarithmic terms the same way with `a′/a`. `cover` chooses disjoint
targets; the proposals, the ones with the fewest factors first, are `(F, R, Ls)`. 40–260 ms in the
interpreter on the nine inputs. It finds the right proposal for w262, o040, o036, w466, w474 (after
raising the term limit to 48), o031; none for w497.

**The decision.** `epDecideL cs e`: one of the first eight proposals accepted by `rtDecidePR`
(`R = 0`) or `rtCheckE`; `epDecideL_ok : ∀ cs, UOK (epDecideL cs)`; `epDecide`, `epDecide_ok`,
`epDecide_spec` (axioms `propext`, `Classical.choice`, `Quot.sound`). Nothing new is proved about
the check itself: the theorem is the composition of `rtDecidePR_ok` and `rtCheckE_hei`.

**CLI** (`CLI/Exact211.lean`; `Main.lean`: after a205's hook, on an answer that starts
"unsupported", "outside the class" or "no answer", in every mode, in a thread for at most 10 s,
`RTB_MSX`). `a211Read`: `a178ReadQ`, then `exp(k b) ↦ exp(b)^k` for the arguments `b` of the other
exponentials (`PE.a211ExpPow`; w262 has `exp(2eˣ)` beside `exp(eˣ)`, dependent nodes on which
`rtCheckE` fails; the reading is printed with `a183GermLine`, the germ theorem
`Uni.GE.hei_germ_eq`). `a211ExactText`: `epDecideL` on the read expression, gate 12 distinct nodes
and size 1500. `a211Text`: that; else `termwiseRef` (parts without common nodes); else
`a183SplitText` (one term removed), the parts decided by `a211ExactText`, else by the reference
function — o046 is decided N this way. `--nocert` runs the route too (a proposal of unverified
code through a proved checker).

**The nine inputs**, main binary (fdda48d) → clone, on the Hyperstack VM at load 12–22 (about 2.5×
slower than the Mac mini), caps 20/20/20/60 s before and 30/30/30/70 s after; seconds:

| id | want | before: default / `--total` / `--ref` / `--nocert` | after: default / `--total` / `--ref` / `--nocert` |
|---|---|---|---|
| o036 | E | unsupported 7.5 / outside 7.0 / outside 7.0 / outside 7.1 | **E** 14.2 / **E** 14.3 / **E** 14.0 / **E** 14.7 |
| o040 | E | unsupported 0.8 / outside 0.8 / outside 0.8 / outside 0.8 | **E** 6.4 / **E** 6.3 / **E** 6.2 / **E** 6.6 |
| o046 | N | unsupported 2.2 / outside 2.2 / outside 1.9 / outside 2.0 | **N** 8.8 / **N** 8.2 / **N** 8.2 / **N** 8.8 |
| w262 | E | unsupported 3.7 / outside 5.2 / outside 1.3 / outside 1.3 | **E** 3.8 / **E** 5.0 / **E** 1.3 / **E** 1.3 |
| o031 | E | unsupported 5.5 / outside 11.7 / outside 5.4 / outside 5.4 | unsupported 15.4 / outside 21.7 / outside 15.3 / outside 15.3 |
| w466 | E | unsupported 16.2 / outside 16.1 / timeout (20 s) / timeout (60 s) | unsupported 26.1 / outside 26.1 / timeout (30 s) / timeout (70 s) |
| w474 | E | unsupported 8.6 / outside 8.3 / outside 8.4 / outside 9.3 | unsupported 18.2 / outside 18.1 / outside 18.4 / outside 18.3 |
| w497 | N | unsupported 16.1 / outside 16.1 / timeout (20 s) / outside 25.4 | unsupported 17.3 / outside 17.3 / outside 24.3 / outside 25.5 |
| w502 | N | unsupported 16.1 / outside 16.1 / timeout (20 s) / timeout (60 s) | unsupported 26.2 / outside 26.1 / timeout (30 s) / timeout (70 s) |

Four of the nine are decided (o036, o040, w262 E; o046 N), in the four modes. The route costs 0.1 s
on w262 (the time there is the chain before it), 5.5 s on o040, 7 s on o036 (the VM
runs the main binary about 2.5× slower than the Mac mini: w262 `--ref` 1.3 s against 0.5 s). On an input that it does not decide, the route can use its whole
10 s (o031, w466, w474, w502: +10 s before the same non-answer).

**Not done, and why (measured, not guessed).**
* **w474** (E). The search proposes `F = −2i τ/(τ + 1/τ)`-type (`tan A`) and
  `L = log(asinh(x)² + 1)`: right. The check fails in `dnf F`: the numerator `τ² + 1` of
  `τ + 1/τ` (`cos A ≠ 0`) is not proved nonzero — `RTX.nzE` false, `RTX.nzD` false at depths 1, 2, 3.
  `nzD` calls `AX.nzT` at level 1 only, whose eliminant `K P′ + L P = −2i A′` is put in normal form
  with the base test `nzB`, and `A′` has the denominators `(x+3)²(log(x²+2)+2)² √(x²+2)`. Tried and
  removed: a proved variant with the inner test `nzE || nzD 2` for the normal form of the eliminant
  and for its numerator (`nzW`, with `rtCheckK`, `rtDecideKN` and their correctness, 200 lines) —
  `dnf F` still fails (220 s in the interpreter), so the obstruction is not the depth alone;
  the numerator of `A′` (`x(x+3)(ℓ+2) − 2x(x+3) − (x²+2)(ℓ+2)` times radicals) is not proved nonzero
  either.
* **w466** (E; w502 = w466 + a term, N). The search proposes `F = 1/Y`,
  `Y = √(2 + cos(∛(x+1))/(2 + 1/√(x+1)))`: right. `RTX.fListD` does not prove the radical `Y`
  nonzero (its radicand's numerator, a polynomial in `τ = exp(i ∛(x+1))`, `∛(x+1)`, `√(x+1)`, is
  not proved nonzero), so `1/Y` has no normal form: `dnf F` and `nf4 e` both fail. Besides, the chain
  before the route already takes 16–20 s on this input.
* **o031** (E). The search proposes `F = 0`, `L = log(1 + w²)`: right. `dnf` passes, every atom is
  known nonzero, every inverse in `e − L′` is established except one: `1 + w²` (numerator of 4
  monomials, `nzE` false). `AX.kls` proposes `(B, −2B′)` for subterms of the shape `B·B + c`; here
  the square is `a·a·D⁻¹·D⁻¹` (`a` the arctangent node, `D = ∛(sin x) + 3`), not of that shape.
* **What would settle the three**: a nonzero test that does not go through elimination. In the
  function semantics (`RealizesF`, the germ fields of `Uni.GE`) an expression is nonzero in the
  field as soon as its value at one good point is nonzero, which interval arithmetic or a modular
  evaluation with a proved bound could certify; `rtCheckE` is stated for every abstract `Realizes`
  model, where no such argument exists. A check `rtCheckF` in the function semantics with a
  pointwise nonzero test is the next step for w466, w474, o031; it is a new proof, not a parameter.
* **w497** (N: `(asinh(1/(2 |x − 2| √(√(3x+2) + 2))))′ + x tan x`): the search finds no proposal —
  the antiderivative `asinh(…)` is a logarithm whose argument is not a factor of the integrand (its
  derivative shows only the radicals) — and the chain takes 16–25 s before the route. Not attempted.
* **Powers of a factor** (`(sin(x)² atan(e^{eˣ}))′`, tried as a vector: not decided): `dfs` uses
  the exponents `±1` only. Exponents `±2` would multiply the search by `2^K`; not done.
* **The antiderivative is not printed as a certified output**: the certificate line names the
  proposal `F` in the node notation (`exp(root(-1, 2)*x)` for `e^{ix}`); the answer is
  "elementary" only (`UOK`), as for `rtDecidePR` elsewhere.
* **Item 1 of the task as stated** (a general `u = log g` reading; a tower with `θ = e^{iu}` and
  the radical on top): not built. For the E inputs the route above replaces it. For N inputs whose
  non-elementary part itself contains the trigonometric function of `log g` (none among the nine:
  o046 and w502 have it in the exact part only) nothing is gained by a211.

9 new vectors (`# a211`, 6 E and 3 N): radicals of `cos`/`sin` of `log(x² + c)` beside `eˣ` or
another radical, `cos x · atan(e^{eˣ})`, `log(atan(e^{eˣ})² + 1)`, and three of them plus
`eˣ log x`, `log(log x)`, `e^{x²}`; all undecided before in the four modes. E: `F′ − input`
simplifies to 0 in sympy and vanishes at four points with 40 digits; N: the same for
`input − B − F′` and `B` classical (`newvectors-checks.tsv`).

Benchmarks on the VM clone with the 9 vectors appended (6161 lines, 6152 distinct), load 7–24:

| mode | ok | wrong | timeout | no answer / outside | slowest | new vectors |
|---|---|---|---|---|---|---|
| default (20 s) | 6157 | 0 | 0 | 4 | 19.9 s | 1.4–3.8 s |
| `--total` (20 s) | 6157 | 0 | 0 | 2 + 2 outside | 19.3 s | 1.9–5.1 s |
| `--ref` (20 s) | 6158 | 0 | 0 | 3 | 19.4 s | 0.9–4.2 s |
| `--nocert` (60 s) | 6159 | 0 | 0 | 2 | 18.4 s | 0.3–4.0 s |

The non-answers are five older vectors that reach the tool's own 15–16 s limits on this machine
(`root(2x^6+1, 6)`, 7 s on the workstation, 16–19 s here; three `√(e^{…} …)/(…)` inputs; one
cubic `where`-curve): the unmodified binary of fdda48d, run on the same VM right after, gives the
same non-answers on them, flipping either way at the limit (`runs/na_*.tsv`). No other status
differs from `tests/baseline*.txt` (`bench-vs-baseline.txt`). The benchmark has to be repeated on
the workstation or the Mac mini for a clean 6161/6161; it was not, by instruction (VM only).

## a212 (2026-12-23): eigen-terms on `yⁿ = G`, the cases a193 and a202 left open

Continues `notes/survey194.md` after the a202 section (a193's report, Not done 6–7; a202's
report, Not done 3). Files: `Mixed/KRed212.lean`, `CLI/KRed212.lean` (new); `Main.lean` (one
import; `a212AlgTextR` in place of `algTextR` in `whereF`; the clocked route `a212E` after
`whereR`, taken in the chain after it; `a212RatAnti` on the final lines);
`RischTragerBronstein.lean` (two imports). Standard axioms. 23 vectors.

**Why `y where y⁶ = x²(x + 1)³` hung while `root(x²(x + 1)³, 6)` answers in 3 ms.** The root form
is a189's case (`uDecideEigSum`: the character of `y` is faithful, `HJ` holds, the remainder
`−6/55` is not zero: N). On the `where` form, `whereF` tries a193 (`a193EigRedText`, which only
parses a root form), then a202's `a202RadEigText`, which reads `y = root(G, 6)` but steps aside
when `uDecideEigSum` answers (`if (Uni.uDecideEigSum ue).isSome then none`, written for the root
form, where a189's chain route follows), then the curve front end `algTextR`: its quick routes
(`linCurveText`, `radCurveText`, `swapCurveText`, `monicCurveText`) give nothing, and the general
integrator `algText` computes an integral basis over number fields without end.
`a212AlgTextR` is `algTextR` with `a212WhereText` between the quick routes and `algText`, on
`a202RadWhereGate` only (a radical curve whose radicand is not squarefree) and not with `--anti`.
It must come after the quick routes: put first it took `1/y where y³ = x²(x + 1)` and
`y/(x + 2) where y³ = x(x − 1)²` from `radCurveText`, which prints their antiderivatives.

**`y³/(x + 2)` and `root(x²(x + 1)³, 6)³/(x + 2)`.** a193's reading `v = y³/(x(x + 1))`,
`v² = x + 1` is right, but a189's theorem on the reduced curve needs every pole at a zero of
`G₁` (`HJ`). The reading is now an expression (`kredRead`: `x(x + 1) v/(x + 2)`, `v = root(2, x + 1)`)
decided by any `UOK` decider; the transfer is `subG_spec` with `θ = y`, `θᵈ = ρ v` in the field of
the reading. Same for `n′ ∣ deg G₁` (`v² = (x + 1)(x + 2)`: `uDecideKA`/Euler), and for a rational
radicand after `radPolyNorm`.

**Mixed sums.** `uDecideKMix` is a193's `uDecideEigMix` with `uDecideKR D` for each class; the
class `gcd(j, n) = 1` that needs no reduction goes to `D` itself (a189). A sum with two
non-elementary classes is still not decided (it needs "elementary ⇒ each class elementary").

**The gate of the root form, and why.** Taken whenever the radicand is not squarefree and a189
refuses, the route answered at least 36 vectors of the suite that other routes decide with an
antiderivative in the default mode (`sqrt(x**2*(x**2+1))`: `Lev.spec`), printing a decision
only. `a212RootGate` asks in addition for a summand `root(n, G)^j` with `n ∤ j`, `gcd(j, n) > 1`
(`Uni.KR212.powGate`, counting the exponent structurally: `MF.fl` does not read a root of a
rational radicand): the inputs written as a power of a radical of higher order, where the general
routes work on the curve `yⁿ = G` and do not end. With it the only vectors of the suite that
pass the gate are a193's 10 (decided by a193 before, in `whereF`), and on the probes tried no
answer with an antiderivative was lost. `root(x⁴(x + 1), 6)²/(x + 2)` (N, `uDecideInv` before,
0.4 s) is now decided here (same answer, 0.7 s).

**No certificate search in the route.** With `uSearchU true`,
`root(x²(x + 1)³, 6)³/(x + 2) + root(x²(x + 1)³, 6)²/(x + 3) + 1/(x + 4)` ran for more than 20 s:
`exactSplitL` tries each part, and the search has no clock on a part that is not elementary.
Every example found is decided without it (`uDecideRQM` added to `krInner` for
`(x + 1) ∛(x²)/(x + 3)`, which `mobInnerD` leaves without a certificate), so `a212Body` passes
`uSearchU false`: 0.15 s, and the same answers in the four modes. The route can still be slow
without a decision (`root(x²(x + 1)³(x⁵ + x + 1)³, 6)³/(x² + 3)`, genus 2 with poles: 10 s), so
`Main` runs it in its own thread for at most 4 s (`RTB_MS212`); then the other routes follow
(that input: "no answer" after 20 s instead of 16 s; `--ref`: outside the class after 17 s
instead of 12.5 s).

**Rational parts.** a189's and a193's E texts with a rational part printed "the integral is the
integral of the rational function R plus A" without an antiderivative; `a212RatAnti` reads `R`
back, integrates it by `ratInt` (`CPoly.integrateRational`, proved by
`integrateRational_correct`) and prints `antiderivative = ∫R + A`. The logarithmic part is
printed as the sum over the roots of the denominator even when it is linear
(`sum over the roots a of 1 + a of (1)/(1) * log(x - a)` for `log(x + 1)`).

**Not done.** No antiderivative for the E answers of `uDecideKRT` (the deciders behind it are
decision-only on these readings); `v` a constant after the reduction (`root(x³(x + 1)³, 6)²/(x + 2)`:
`G₁ = 1`; the default mode answers with an antiderivative, `--ref` is outside the class, as before);
two non-elementary classes in one sum; several different radicals in one input
(`root(G, 6)³ + sqrt(x + 3)`: two nodes, the reading needs one).

<!-- continues notes/survey194.md (after the a197 section "where-curves over an exponential read in u = y") -->

## a210 (2026-12-23): exponentials over algebraic curves, the remaining hooks

Inputs: survey194 w004, w015, w019 and a193 "Not done 4" (no proposer for `exactTEV`). All four
were refused at once in every mode (0.10–0.13 s). Files: `Mixed/NKFast210.lean`,
`Mixed/NKCandE210.lean`, `Mixed/FrontNKE210.lean`, `Mixed/DrvRead210.lean`, `Mixed/MTWitZ210.lean`,
`CLI/EC210.lean`; `Main.lean` (`whereF`, `whereMs`).

**1. Proposer for `exactTEV`** (`candsE`, `searchTEVQ`, `frontNKExp`). `exactTEV` is correct for
every parameter; nothing computed the parameters. `candsE` repeats the computation of
`exactWREV`/`exactWE` up to the two matrices the checker inspects: at `t = 0` the value
`M₀ = A₀(0)/q(0)`, made upper triangular by a permutation gauge; at `t = ∞` the limit `lamCE` of
the rescaled system; each diagonal entry is read as `p a′ + q c′/c` (`c` among `1`, the leading
and the trailing coefficient of `a₀`; `q ∈ (1/n)ℤ`, `|q| ≤ 2`; `p` by `ratValC`) and confirmed by
the zero test on the code the checker uses. Bases: the basis normal at infinity (`nkTc`) first —
with it the shifts `r = 0` are accepted on every example — then the powers of `θ`; shifts in
`{0} × {−1,0,1,2}^{n−1}`. Class reached from the command line: `nkShape && nkShape0`, curve and
integrand polynomial in `t`. `y^3 = exp(x)*(y+1)` is not in it (two places at infinity), nor is
`y^3 + exp(2*x)*y = …` as typed (`exp(2x)` is a second node; write `exp(x)^2`).

Speed. The first version took 57 s on `y where y^3 + exp(x)*y = exp(x) + exp(x)^2`. Three
causes, all the "function recomputed at each access" pattern: (a) `exactTG` takes the rows
`(θⁱ)′ mod P` from a closure (N⁴ recomputations; a189 had fixed the same in `exactTLSW`):
`exactTGF` with `mwFast`, `exactTGF_eq`; (b) the candidate thunks recomputed the data common to
all shifts: a `Thunk`; (c) the rows were computed three times (trace check, proposer, checker):
`nkRows` once, `traceCR`/`tgW` take them as data (`traceCR_eq`, `exactTGF_eq_tgW`), and the
proposer works on the output of `tgW` that the checker uses. Now 2.5 s. What is left is the
arithmetic of unreduced fractions in `F_m(t)` (`dThetaC` 1 s, rows 1.9 s, `mwFast` 3.4 s on
`y^3 + x*exp(x)*y = …`, 14 s in all): a version of `exactTG` on reduced rows needs its
correctness proof redone (the result is not syntactically the same), not done.

**2. w015, w019: the derivative reading** (`drvFind`, `drvChk`, `drv_elem`, `frontDrv`). Neither
curve is in a decider's class (w015: two places above `t = 0`; w019: `eˣ` in the coefficient of
`y`, two places at infinity), and neither is a curve over `ℚ(x)`. Both integrands are `R(y) y′`:
`R = −Nu P_Y/(De P^δ)` reduced over the field of codes must have rational coefficients; the check
is `Nu s(y) ≡ r(y) y′ De` modulo the curve (`zeroModR`, `y′` from `dThetaC`) and `s ≠ 0`. Then
`∫ = ∫ R(u) du` at `u = y` (rescaling by `1/y′`, `hasElementaryIntegral_rational_in`). `s(y) ≠ 0`
needs no squarefreeness: a root of a non-zero rational polynomial is algebraic over `ℚ`, so its
derivative is `0` (`deriv_eq_zero_of_ratRoot`, via the minimal polynomial), against `y′ ≠ 0`.
The theorem keeps the hypothesis `y′ ≠ 0` (a constant root of the curve is not excluded by a
check; the certificate line says so). Only "elementary" answers. 1–2 s.

**3. w004: the tower over a curve** (`a210CurveTowerText`). `integrateTc` already was the
integrator of this class; it had no hook for integrands with nodes. Hooked as written it answered
"not elementary" fast (0.5 s on `y*exp(x) where y^3 + y = x`) but took 83 s on the elementary
`exp(x)*(3*y^4/4 + y^2/2 + y)` on the same curve: after the exponential level leaves the
remainder `0`, `elMW` still runs `decideTotal` on it (27 s: the field of the branch points, of
degree 8, is built first) and `ADW.render` searches its antiderivative again (55 s). `elMWz`
returns at the base when the codes handed to `decideTotal` are those of the zero code;
`elMWz_elMW`: its answer at bound `N` is `elMW`'s at bound `max N N₀`, where `decideTotal`
answers `true` on zero at `N₀` (`decideTotal_zero`, from `elM_decides_any` on a base realization);
so `frontIntegrateZ_valid`/`_none` follow from the theorems of `frontIntegrate`. Now 1–2 s on
`y³ ± y = x` (also one logarithm: `log(x)/(3*y^2+1) + y/x`). w004 itself: elementary, `y·eˣ`, in
104 s with `--no-limit`; `perf` shows only rational arithmetic (`gmpn_hgcd2` 23 %, i.e.
normalising huge rationals) under `GPoly.add/mul`: coefficient growth in the Risch equation on
the genus-1 curve with the denominator `F_y`, not a recomputation. Not fixed.

Budget: these routes have no clock, so in `--ref`/`--nocert` `whereF` runs under `msR` when
`a210Gate` reads the input (in the other modes it already ran under 16 s). An input of these
shapes that is not decided is now answered "no answer within the time limit" after 15–16 s
instead of "unsupported" at once (w004; `y*log(x) where y^3 + y = x`; quartic and quintic curves).

<!-- continues notes/survey194.md (after the a210 section "exponentials over algebraic curves, the remaining hooks") -->

## a218 (2026-12-24): finishing a210 — the condition `y′ ≠ 0`, w004, the indicial bound, the antiderivative over an exponential

Inputs: a210 "Not done" 6 (the condition `y′ ≠ 0` of the derivative reading), 1 (w004 in 104 s on
the VM), 3 (`frontNKExp`: `x` in a coefficient, degree 4–5) and "print the antiderivative where
the certificate has it". Files: `Mixed/DrvRead218.lean`, `Mixed/CurveRde218.lean`,
`Computable/VandFast218.lean`, `Mixed/FrontNKEW218.lean`, `CLI/EC218.lean`; one import line in
`Mixed/MTAlg.lean` and in `Mixed/SysIndM.lean`; `Main.lean` (`whereF`: `a218NKExpText`,
`a218DrvText` in place of the two a210 texts). Times are on the Mac mini.

**1. The derivative reading for every root** (`drvNZ`, `drvNZ_sound`, `drv_elemU`,
`frontDrvU`, `frontDrvB`). `drv_elem` needs `θ′ ≠ 0` (the change of derivation `(1/θ′) d/dx`, and `s(θ) ≠ 0`
through "a root of a rational polynomial has derivative 0"). If `θ′ = 0` then
`0 = (P(θ))′ = P^δ(θ) + P_Y(θ) θ′ = P^δ(θ)` (`deriv_evθ`), `P^δ` the curve with its coefficients
differentiated. So `θ′ ≠ 0` at every root as soon as `P` and `P^δ` have no common root. `drvNZ`
tries, in order: `P^δ` is a non-zero constant (w015: `P^δ = −(x² + 2x) eˣ`); the remainder of `P`
modulo `P^δ` is a non-zero constant (always a constant when `P^δ` is linear in `Y`; w019:
`P^δ = −eˣ Y − 1`; uses `evθ_remP` with `P^δ` as the modulus); `P^δ W ≡ 1 (mod P)` with `W` from
`invModU`, checked by `zeroModR`. The check fails exactly when a factor of the curve over the
field of the tower has constant coefficients (an irreducible `Q | P` divides `P^δ` only if
`Q^δ = 0`); then `a210DrvText` still gives the conditional answer.
The first version inverted `θ′ = dθ(θ)` (`dThetaC`) modulo `P`: the same condition, but the
Euclidean algorithm on the dense `dθ` with coefficients in `F_m(t)` took 2.3 s on w019 and more
than 15 s on `y³ − log(x) y = x` (an a210 vector, 1.7 s, would have been lost). Lesson: put the sparse polynomial in the
Euclidean algorithm. Cost now: 0–0.05 s on the eight a210 vectors of this route.
`frontDrvB` returns `(r, s, drvNZ)` from one computation (`frontDrvB_U`, `frontDrvB_frontDrv`
tie it to `frontDrvU` and to a210's `frontDrv`): trying `frontDrvU` and then falling back to
`a210DrvText` doubled the time of every refusal of this route (0.66 → 1.34 s on a quartic).
On `exp(x)*(y - 2)/(3*y^2 - 4*y - exp(x)) where y^3 - 2*y^2 - exp(x)*y + 2*exp(x) = 0`
(`(y − 2)(y² − eˣ)`, the root `2` is a constant) the check fails and the line keeps the
condition.
The line `antiderivative = …` is `∫ R(u) du` by `integrateText` (the base line of the total
integrator of rational functions), `x` renamed `u`: a text, the certified statement is the
decision.

**2. w004: the columns of the curve Risch solver** (`rdeFr218`, `col218`, `curveRdeG218`).
Profile (`sample` on the binary): 30.0 s in `rdeSolM → curveRdeFastL → curveRdeFastG`, 27.4 s of
them in `rdeColsFastG` (`rdeOpF` 21.4 s): 103 columns, one generic `z ↦ z′ + f z` each, on
`xᵉ yⁱ/den` with `deg den = 24`. The operator is a derivation plus a multiplication:
`(c yⁱ)′ + f c yⁱ = c′ yⁱ + c ((yⁱ)′ + f yⁱ)` for `c = xᵉ/den ∈ ℚ(x)`, so `n = 3` generic
images suffice; a column is the fraction `(cn dd Wᵢ + Qᵢ cd dn yⁱ)/(Qᵢ cd dd)`. New columns 2.0 s,
then `nullBasis` 1.5 s as before.
Proof that nothing changes: the new and the old column are not the same code (the old one is
reduced by gcds), but they are the same element: `frRel_col` (cross-multiplied, congruent modulo
the curve and of degree `< n`), proved in a model `RatFunc ℚ` of the codes of `ℚ(x)`
(`exists_xModel218`); the only hypothesis is that the curve is monic in `y` (`gate218`: the last
coefficient is `[1]`, degree ≥ 1; otherwise the old columns). Columns scaled by the lcm of the
denominators of cross-equal fractions have the same `ℚ`-linear relations (`sameRel_colsOf`),
and `nullBasis` depends only on the relations (`CPoly.nullBasis_congr`):
`curveRdeFastG_eq_218`, six `@[csimp]` lemmas (`curveRdeG`, `curveRdeL`, `curveRde` and their
`Fast` forms). The import in `Mixed/MTAlg.lean` is what makes the compiled callers use it.
The new columns are larger (1.2 MB of text against 0.28 MB): not reduced; `nullBasis` did not
get slower on the examples.

**3. The indicial bound** (`vandCheck_eq_true218`, `indValC218`, `indCoeffsC218`). Profile of
`y where y^4 + exp(x)*y = exp(x) + exp(x)^3`: 5.5 s of the first 10 s in `vandCheck (d n)`
(the identity `∑ₖ (ℓₖ)ⱼ kˡ = δⱼₗ` of the Lagrange basis, `O(N⁴)`), which `VandTrue.lean` proves
for every `N`: the compiled function is now the constant `true`. Then, on the degree-5 example,
2 × 10 s in `indCoeffsC` (once in the proposer `candsE`, once in the checker): `ℓₖ` recomputed
for every `(j, k)`, and `indValC` = `detF` (Laplace) of the multiplication matrix modulo `q` of
`pdetC` (Laplace) of `A₀ − k q′ I`, both matrices *functions*: every access recomputed a
cofactor `cofC` (for `A₀`) or a product and a division (for the multiplication matrix). This is
the "function recomputed at each access" pattern again (a189, a210). `indValC218` takes `A₀` as
a table and computes each column of the multiplication matrix once; `indValC218_eq`,
`indCoeffsC_eq_218` (`@[csimp]`, imported by `Mixed/SysIndM.lean`). 10 s → 1.1 s per call.
Effect: degree 5 `30 s → 7.3 s`; degree 4 with `e³ˣ` `> 240 s → 10 s`;
`y³ + e²ˣ y = eˣ + e⁴ˣ` `> 100 s → 3.8 s`; `y³ + eˣ y = eˣ + e⁵ˣ` 79 s (still over the budget).
What is left on the degree-5 example (6.5 s sampled): `gauge0E` 1.2 s (120 permutations, on the
closure `A₀`: the same pattern in the proposer), `indBound2` 2 × 1.1 s (the proposer and the
checker each compute it), `tgW` 0.8 s, `nkRows` 0.8 s. On the cubic with `x` in a coefficient
(4.6 s, was 5.1 s): `tgW`/`mwFast` 1.3 s, `nkRows` 0.9 s, `candsE` 1.0 s, `exactWREVLSW` 0.8 s,
`traceCF` 0.5 s — no single cause; it is the arithmetic of unreduced fractions in `ℚ(x)(t)`.

**4. The antiderivative over an exponential** (`searchTEVQW`, `frontNKExpW`). `exactWREVLSW` /
`exactTLEVSW` (`Mixed/NKExactWitE.lean`) are the exact test with its solution; `searchTEVQW` is `searchTEVQ` with
`exactWREVLSW` on the same data `tgW`: same decision (`searchTEVQW_isSome`, through
`exactWREV_eq` and `exactWREVLSW_isSome`) and a witness of `exactTLEVSW`
(`exactTLEVSW_eq_tgW`: `exactTLEVSW` without parameters is the test on `tgW` of `nkRows`).
`frontNKExpW` returns the Boolean of `frontNKExp` (`frontNKExpW_dec`, an equality, so
`frontNKExpLine_sound` applies) and, when it is `true`, the witness with the antiderivative of
the trace part by `elMWFR`. `frontNKExpW_valid`: `∑ eⱼ θʲ = τ + (∑ Yₖ θᵏ)′` and `ValidW τ wτ`
(from `exactTLEVSW_valid`, `nk_explicit_core` with no units, `elMWFR_validE`).
A first version ran the witness after the decision, through `exactTLEVSW` itself: 0.9 s → 3.8 s
on the a210 vectors (its matrix `M_w` is the slow `mwSlow`). The unified function costs nothing
measurable (0.92 → 0.85 s with the fast indicial bound).

**Not done.** (a) A proposer for `exactTRE` (`searchTREP` takes candidates `PreTRE`; none are
generated and no front end compiles a command-line input to the class of `nk_decidesTREP`,
constant curves over an exponential with residues): not started. (b) `x` in a coefficient:
4.6 s, see 3. (c) The proposer's `gauge0E` on a table of `A₀` and the bound shared between
proposer and checker (degree 5 would drop to about 4 s). (d) w004-like integrands with a
logarithm (`log(x)*(2*x - y)/(x + 3*y^2) + y/x` on the same curve: 5.5 s, no answer before).
(e) The antiderivative of the derivative reading as a certified statement (it is printed from
the rational integrator's text).

<!-- continues notes/survey194.md (append after the a210 section) -->

## a221 (2026-12-24): a212 finished — antiderivatives on the radical of lower order, several non-elementary classes; the decision-only answers counted by route, the largest class given its antiderivative

Built and measured on the Hyperstack VM (2.5–3x slower per core than the Mac). Files:
`Mixed/KRed221.lean`, `Mixed/KProj221.lean`, `Mixed/KMix221.lean`, `Mixed/NestAnti221.lean`,
`CLI/KRed221.lean`; edits in `Main.lean` (three places) and `CLI/Parse.lean` (the route `nestQ`).

### 1. The antiderivative of an elementary answer of `uDecideKRT`

* **`Uni.KR221.kredRead_real`**: `kredRead e = some e′` ⟹ in every model `(x, ρ)` of `e` there is
  `v` with `Realizes x (· ↦ v) e′` and `val x (· ↦ v) e′ = val x ρ e` (the first half of a212's
  `kredD_ok`, stated apart: `v = y^d/ρ(x)`).
* The tool (`a221Anti`, `CLI/KRed221.lean`) recomputes the readings that the decision uses
  (`Uni.KR221.kmixLeaves`: per class of exponents the normalized expression, the reading, the leaf;
  untrusted, since each leaf is then answered as an input of its own), answers each leaf by
  `a221LeafAnti` — a189's eigen text with a212's rational part, `paramAnti`, `a221PowRad` (the
  radicand made squarefree by `powRadDecide`, the relation `y = root^a/(q)^b` printed), then
  `integrateText`; rational summands first by `integrateRational` (`a221RatSplit`) — and prints
  the blocks under `elementary; antiderivative, on the radical of lower order:`, each headed by
  "the (part … of the) integrand, read as …; its radical root(G₁, n′) is root(G, n)^d/(ρ)".
  The tag is `[certified antiderivative: of the readings … (Uni.KR221.kredRead_real;
  Uni.rnSig_val …; ES.splitM_val …) … (a221Anti)]`. A leaf whose sign of the radical is not the
  principal one for the printed answer (`radSignBranch`) is refused: decision only, as before.
* What is a theorem and what is not: each block is certified by the theorem of its integrator;
  `kredRead_real` says the reading has the value of its part of the input. The composition
  ("the sum of the blocks is an antiderivative of the input") is NOT one Lean theorem: it is the
  argument printed in the tag. Checked independently on all 19 answers of the kind
  (`checks/check_anti.py`: blocks summed with `y` the principal root of each block's own curve,
  derivative against the input at 4 points, 40 digits).
* Budget: its own thread, `RTB_MS221` = 3000 ms (the decision is printed without it when the
  clock ends). Cost on the VM: +0.05 s (one reading, quick leaf) to +0.8 s (two classes).

### 2. Sums with several non-elementary classes

* **`Uni.KR221.proj_elem`** (`Mixed/KProj221.lean`): `EigCurve.Hyp n G P Θ fs`, `d ∣ n`,
  `∑_{t ∈ ts} t.2(x) y^{t.1}` with an elementary integral ⟹ the part with `d ∣ t.1` has one.
  Proof: `liouville_strong` gives `f = v′ + ∑ cᵢ uᵢ′/uᵢ` in `L = C(x, y)`; with
  `M = C(x, y^d)`, `Differential.trace_deriv`/`trace_logDeriv` give
  `Tr_{L/M} f = (Tr v)′ + ∑ cᵢ (N uᵢ)′/N uᵢ`; `Tr_{L/M}(R yʲ) = d R yʲ` if `d ∣ j`, else `0`,
  because `y^d ∈ M`, `1, …, y^{d−1}` is a basis of `L/M` (`pow_not_mem` from `Hyp`: no power
  `yʲ`, `0 < j < n`, lies in a proper subfield generated by a power, for every field of
  constants). Helpers `trace_form`, `aeval_mem`, `pow_not_mem`, `core`.
* `projRead d e`, **`projN_ok : UOK D → UOK (projN D d)`**, `uDecideKN D k` (a212's
  `uDecideKMix D 6`, else the parts for the divisors of `n`; **`uDecideKN_ok`**), `krInner2`
  (a189's `eigD`, then `uDecideORX`, then a212's `krInner`; **`krInner2_ok`**),
  **`uDecideKRN_ok`**, **`uDecideKRN_correct : UCorrect.{0}`**.
* Wiring: `a221RootText` in place of `a212RootText` (same gate `a212RootGate`, same thread and
  clock `RTB_MS212`), `a221AlgTextR`/`a221WhereText` in place of a212's on a `where` curve (same
  gate `a202RadWhereGate`). No new gate: inputs outside the gates are not touched.
* Limits: `hypOK` must hold for the radicand (it fails when `n ∣ deg G`, or when no prime gives
  the data): then as before. A "not elementary" comes from ONE part decided N; when every part
  is undecided the route has no answer.

### 3. The N input at the clock

`root(x²(x+1)³(x⁵+x+1)³, 6)³/(x²+3)`: a212's inner decider went through the Möbius/Kummer front
end (45 s with the clock off). `uDecideORX` first: 0.8 s. `RTB_MS212` is now 8000 (4000):
`root(x²(x+1)³(x²+x+1), 6)³/(x³+2)` needs 6.1 s on the VM (its reading alone 5.1 s; expected
about 2.5 s on the Mac) and was "no answer" after 20 s. It is not in `newvectors.txt` (over 5 s
on the VM).

### 4. "Elementary certified without its antiderivative", by route

`checks/routes-base.jsonl` (the binary of faf1f18, default mode, VM): N 3279, complete 1758,
decision only 1218 (1196 on the Mac: the VM's clocks move some), other 41. By the first
certificate tag, 164 distinct routes (`checks/eonly-by-route.tsv`); the first ones:

| vectors | route |
|---|---|
| 170 (172 with parts of sums) | `nestXDecideN 1` (exact derivatives `f = q F′`, nested sin/cos/tan) |
| 96 | `uDecideRelTX` |
| 64 | `uDecideRelXEWK` / `uDecideKapRel` |
| 42 | `akcDecideA` |
| 41 | `uDecideS` (the tool's certificate) |
| 36 | `tDecideT4` |
| 25 | `uDecideEulerK` |
| 22 | `uRun` |
| 20 | `ExpHom`/`LogQ` |
| 18, 18, 17 | `trigSinCosTan`, `sfDecide`, `uDecideKA` |
| 15 | `Uni.KR212.uDecideKRT` (item 1) |

**The largest class, `nestXDecideN 1`, now prints its antiderivative** (`Mixed/NestAnti221.lean`):

* the theorems behind the check stated `∃ q : ℚ`; `prop3_valQ`, `propRA_valQ` are their proofs
  with `q` explicit (the ratio of two leading coefficients, `LD.ratio`), `idQ L f F` and
  **`idCheckA_valQ`**: `idCheckA L f F = true → val f = idQ L f F · val F`;
* `exQ`, **`exROK_anti`**, **`nestX_anti`**: `exROK (push f) F 0 = true → val f = (exQ (push f) F · val F)′`;
* `idCheckQ`, `exROKQ` (the checks returning their ratio, one evaluation of the normal forms:
  `idCheckQ_spec`, `exROKQ_spec`), `exFindQ`, `nestQCert`, and **`nestQ_spec`**:
  `nestQCert f = some (F, q)` ⟹ `HasElementaryIntegral (val f)` ∧ `val f = (q · val F)′`.
* The route `nestQ` of `CLI/Parse.lean` calls `nestQCert` in place of `nestXCertN 1` (the same
  search: at depth 1 only candidates without remainder can be certificates; those with a
  remainder were checked and dropped, and are now skipped) and prints `antiderivative = q*(F)`
  with `[certified antiderivative: Uni.NE.nestQ_spec …]`. No differentiation, no second check.
  A first version that evaluated `exROK` and `exQ` after the search doubled or tripled the time
  of the slow vectors (3.4 s → 9.5 s); the one-evaluation form costs nothing (172 vectors:
  54.8 s before, 57.3 s after, within noise; no vector slower by 0.3 s).
* All 172 vectors (173 antiderivative lines) checked by sympy (`checks/check_nest.py`): 0 bad.
  In the 172, `q = 1` every time (the candidates of `exCands` are already scaled); in 7 the
  route answers a part of a sum (the tag is then on the part, and the benchmark, which looks for
  the tag anywhere in the answer, counts the vector complete although another part may be
  decision only: 6 vectors); in 4 the integrand line is a reading of the input ("the factor i
  dropped"), and the antiderivative is that of the integrand line, as for the other routes.

### Not covered

* `proj_elem` needs `Hyp`; the classes `uDecideRelTX` (96) and `uDecideRelXEWK` (64) are next
  by size and untouched.
* a212's "the reading is constant after reduction" and "different radicands" cases: untouched.
* a193's/a212's answers with a rational part (`[the antiderivative: the rational part …`, 3
  vectors) and a193's `uDecideEigMix` answers still count as decision only.

### Benchmark (VM, 6296 + 13 vectors, the binary of the diff)

| mode | ok | wrong | timeout | not ok | complete | decision only | time | baseline (Mac): complete / decision only |
|---|---|---|---|---|---|---|---|---|
| default | 6305 | 0 | 0 | 4 no answer | 5140 | 1032 | 6220 s | 4948 / 1196 |
| `--total` | 6304 | 0 | 0 | 2 no answer, 3 outside | 5124 | 1180 | 6414 s | 4969 / 1327 |
| `--ref` | 6306 | 0 | 0 | 3 no answer | 3695 | 2611 | 4523 s | 3474 / 2822 |
| `--nocert` | 6307 | 0 | 0 | 2 no answer | 3701 | 2606 | 4194 s | 3479 / 2817 |

The vectors not ok are old ones at the tool's 15/16 s clocks on the VM (2.5–3.1x slower than the
Mac, load 8–19 during the runs): `root(2x^6+1, 6)`, the two `sqrt(exp…+log(x)^2)/(log(x)*(exp…-1))`,
`x*y/(y + x) where y**3 = …`, and two more of the same kind that the unmodified binary answers
0.2–0.5 s under the clock on the VM: `(11 - 55*x)^(3/2)*(3*asin(5*x) + 2)^2/(35*x + 7)^(3/2)`
(`--total`: 15.5 s of 16) and `sqrt(exp(7*x)-x*exp(3*x)+(x-1)*exp(x)+x^2)/(x*(exp(x)-1))`
(`--ref`: 14.8 s of 15).

## a219 (2026-12-24): the residue criterion beyond simple finite poles over a logarithm — Hermite reduction on the curve, an exponential as the top generator, one reduction checked without fractions

Continues `notes/survey194.md` after the a209 section (a209 "Not done": poles of order > 1,
ramified places and places at infinity, an exponential on top, the 22 s of the level-2 input).
Files (new): `Mixed/NKResGen219.lean`, `Mixed/NKResTower219.lean`, `Mixed/NKRedChk219.lean`,
`Mixed/NKResProp219.lean`, `Mixed/FrontNKRes219.lean`, `CLI/NK219.lean`. Changed:
`CLI/Where202.lean` (one import; `a202NKText` calls `a219NKText` in the place of
`a193NKText`), `RischTragerBronstein.lean` (six imports). a193's and a209's modules are not
changed; `a193NKText` stays, unused by the chain.

### What is proved

1. `NKResGen219`: a209's two branch statements for any polynomial derivation `x′ = ω(x)` with
   constant coefficients in the sense used there (`residue_quot_gen`, `residue_trunc_genD`: the
   residue is `ρ · ω(a) ·` the coefficient of the denominator), and
   `Differential.not_const_of_bezoutE`: `A(α)/E(α)` is not a constant at a root `α` of `μ` when
   `U (A^δ E − A E^δ) + V μ = 1` (`E` any polynomial; a209 had `E = η D`).
2. `MTower.nk_not_elem_finResW` (`NKResTower219`): the tower statement for a top generator of
   either kind, `ω = wKC` (`[η]` for a logarithm, `[0, u′]` for `t = exp u`), `E = ω(pa) D′(pa)`.
   The certificate is a209's `FinPl`; the checker `FR.finResChkW` asks in addition (through the
   Bezout identity for `E`) that `ω(t₀) ≠ 0`, i.e. `t₀ ≠ 0` over an exponential. The proof is
   a209's with `ω` in the place of `η` (generated from it; `gen_tower.py` in the scratch dir).
3. `MTower.nkTrP_eq` (`NKRedChk219`): the reduction certificate `Red = (Ṽ, R, fp, D)`, all
   polynomials in `t`, with `De · Ṽ ≡ R`, `De · ∑ fpⱼ Yʲ ≡ D · Nu` modulo the curve, `R, D ≠ 0`,
   gives `De(θ) ≠ 0` and `Nu(θ)/De(θ) = ∑ⱼ (fpⱼ/D) θʲ`. The checks use the operations without
   normalization (`MO`, `zeroModC` of the unit deciders): on the input of item 4 below the two
   checks take 56 + 129 ms against 880 + 1140 ms with the reduced operations (`zeroModR`), whose
   every sum takes a gcd over `ℚ(x)`.
4. `FrontNKRes219`: `frontNK219_sound`, `frontNK219_valid`. The chain (`nkBody`):
   `nkShape`; over a logarithm a193's proposal at the rational places (`nkFirst`, `nkTry`,
   unchanged, `θ′` computed only when there is a proposal); `P219.redQ` + `nkTrChkP`; over an
   exponential nothing more unless `D` has a multiple root `≠ 0` or `finResFindW` finds a
   place (`P219.expGate`, before the check: the refusal is then immediate and a210's route
   follows; on a210's four vectors with a denominator in `y` this costs 40–130 ms of 0.9–1.7 s, measured side by side); `nkHerm` when `D` has a multiple root that is a
   finite place (`P219.hermNeeded`); otherwise, and when there is no checked Hermite proposal,
   `nkRed` on the reduced pair. `nkRed` (over an exponential the residue criterion comes before the trace test): a189's
   route `nkRunV` (over a logarithm, `D`
   squarefree, and `P219.resGate`: `Bⁿ ≡ 0` modulo the curve and `D`, which a residue-free
   certificate `Bᵏ ≡ U D`, `k ≤ n`, implies — so the gate loses nothing and saves `nkResK`), the
   trace test, the residue criterion. After a Hermite proposal the coordinates of `f − W′` are
   checked by `nkTrChkP` (the denominator of `f − W′` is the constant `D · Wd²`, so the
   certificate needs no inverse), then: zero coordinates give the answer `W` (`elMWFR` on the
   zero trace part supplies the trivial witness), otherwise `nkRed`. Soundness of the Hermite
   step needs nothing about `W`: `MTower.nkSubW_spec` (`W′` has an elementary integral).

### What is not proved (unverified proposals, each checked by the function)

`P219.redQ` (remainder sequence with cofactors in `Fₘ[t][Y]`, contents removed with a gcd whose
remainders are made monic — the plain Euclid of `GPoly.egcd` over `ℚ(x)` took 2.2 s on one
gcd), `P219.finResFindW` (a209's search; the Bezout identities over `ℚ` when the polynomial to
invert is a scalar times a rational polynomial, and then the place is not re-checked by the
proposer), `P219.hermProp`, the gates `resGate`, `poleGate`, `expGate`, `hermNeeded` (a wrong gate can
only lose an answer).

### Times (VM, `--ref --no-limit`, ms; baseline faf1f18 → a219)

| input | before | after |
|---|---|---|
| `1/(y-1) - 4/(3(log(x)^2-2)) - 2log(x)/(x(3y^2+1)(y-1)^2) where y^3+y=log(x)^2` | no answer in 120 s | N, 1780 |
| `-2log(x)/(x(3y^2+1)(y-1)^2) where y^3+y=log(x)^2` | refused, ~4000 | E, 820 |
| `x/y - x/(3(exp(x)^2+exp(x))) where y^3+y=exp(x)^2+exp(x)` | refused, 380 | N, 90 |
| `1/(y-1) - 4/(3(log(log x)^2-2)) where y^3+y=log(log x)^2` | N, 20800 | N, 7100 |
| `1/y - 1/(3log(x)(log(x)+1)) where y^3+y=log(x)^2+log(x)` (a209) | N, 2500 | N, 290 |
| `1/(x(y-1)) where y^3+y=log(x)^2` | refused, 4500 | refused, 580 |
| `y/(2y^2+1)^2 where y^4+y^2=log(x)^3+log(x)` | refused, 4900 | refused, 900 |
| `1/(x(y-1)^2) where y^3+y=log(x)` (a193, by `nkFirst`) | E, 8400 | E, 8100 |
| `1/y where y^3+y=exp(x)^2+1` | refused, 160 | refused, 210 |

The level-2 input: `finResFindW` 2.1 s and `finResChkW` 2.3 s (arithmetic of `F₁[X]`,
`F₁ = ℚ(x)(log x)`, in the Bezout checks of a209), `redQ` 1.1 s, `resGate` 0.9 s, the trace
test 0.5 s. The last refusal of the table is slower because the route now reduces the integrand and
searches a place where it refused on the kind of `t`.

### Where the time was (profiles with a stage timer, `Prof219.lean` in the scratch dir)

* `nkTrChk` (a193/a189) cost 1.9 s per call on `y³ + y = log(x)²` inputs with a denominator of
  degree 5 in `y`, and a193's/a209's chain called it once per route (`nkRChk`, `nkTrace`,
  `finResChk`), each after its own `invModU` (1.5–3 s) and `nkRedR` (did not finish in 60 s on
  the first input of the table: sums of fractions in `t` with denominators never reduced).
* `nkResK` (the search of the residue-free certificate) 3.2–3.6 s, replaced by `resGate` as a
  gate (17–400 ms at level 1) — `nkResK` runs only when the gate passes.
* On a non-squarefree `D` the trace test took 12 s (`elMWFR` on a trace with a denominator of
  degree 8): the Hermite reduction now comes first, and the trace test runs on `f − W′` (150 ms).
* a189's exact part `exactTLSWF` takes 8–15 s on these curves whatever the integrand (14.5 s on
  the zero integrand on `y³ + y = log(x)²`). Not changed. Consequence: an input with a multiple
  pole whose remainder `f − W′ ≠ 0` passes `resGate` now reaches it, e.g.
  `2log(x)/(x(3y^2+1)) - 2log(x)/(x(3y^2+1)(y-1)^2) where y^3+y=log(x)^2` is elementary in 18 s
  with `--no-limit` (exact part `y`, polar part `1/(y − 1)`), no answer at the 15 s clock;
  before it was refused in 4 s. The zero remainder is answered without `exactTLSWF`.

### Not done

1. **Ramified places.** Not implemented. What is needed and when: a pole at a ramified place
   matters only when the trace test and every unramified place are silent, e.g.
   `y/(2y^2+1)^2 where y^4+y^2=log(x)^3+log(x)` (refused). Two things are missing.
   (a) The criterion there: `CurveData.residue_fin` is already stated along `x = a + Tᴺ`; what
   is missing is the branch from a certificate — for `e = 2`, `θ = β + T Z` with `Z₀` a simple
   root of `F(a + T², β + T Z)/T²` at `T = 0` (Hensel as in `branch_of_trunc`), then the tower
   statement and a checker (a209's `NKResFinTower209` is 530 lines for `e = 1`).
   (b) The Hermite reduction in the basis `θʲ`: `W′` contains `θ′ = −F_t t′/F_y`, so the
   coordinates of `f − W′` get the factors of the discriminant in `D` (e.g.
   `1/(x(y-1)^2) where y^3+y=log(x)^2`: `D′ = (t² − 2)(t⁴ + 4/27)`), although `(f − W′) dx` has
   no pole at the ramified places. `resGate` then fails (the numerator does not vanish at the
   ramified point to the order the certificate `Bᵏ ≡ U D` asks) and the input is refused. A
   local integral basis at the roots of the discriminant (or a189's exact part on a basis that
   is integral there) is needed; this input is a differential of the second kind on a curve
   of genus 1 and should be "not elementary".
2. **Places at infinity.** Not done, no criterion was written. With the shape the front end
   accepts (`nkShape`: `gcd(n, d) = 1`) the single place at infinity is totally ramified
   (`e = n`), so this is the ramified case of item 1 with a branch in `t = T⁻ⁿ`; and over a
   logarithm `t′ = 1/x` has order `n + 1` there, so the statement to prove is not
   `residue_fin` (which needs `a′ ≠ ω(a)` at a finite `a`). What a189's exact part decides
   when `D` is squarefree and residue-free already covers the behaviour at infinity for those
   inputs.
3. **Exponentials the reading does not certify**: `exp(2*x) + exp(x)` in the curve gives two
   generators and `certC` refuses the tower (10 ms); written `exp(x)^2 + exp(x)` the input is
   decided. The reading of a193 is not changed.
4. **Over an exponential** there is no exact part: the answers are "not elementary" by the
   residue criterion or, after it, the trace test, and "elementary" only when `f = W′` after
   the Hermite reduction. The place `t = 0` (and `∞`) of an exponential is not a finite place;
   an input where the gate finds neither a multiple root `≠ 0` of `D` nor a place with a
   non-constant residue is refused at once (a210's route follows), so the trace test alone
   never answers over an exponential.
5. The level-2 input takes 7 s, not under 5: the two Bezout stages above.
<!-- a222: continues notes/survey194.md; insert after the section "## a211 (2026-12-23): cause 2 after
a198 — exact derivatives of a product of factors of the integrand". -->

## a222 (2026-12-24): a211's leftovers — why the nonzero tests failed, logarithms of sums, the cost of the late hook

**Why the tests failed** (diagnosed on the Hyperstack VM with a compiled probe, `work/t/D222*.lean`).

| id | polynomial not known nonzero | why no elimination proves it | time of the failing tests (VM) |
|---|---|---|---|
| w474 | `τ² + 1`, `τ = exp(i A)`, `A = √(x²+2)/((x+3)(ℓ+2))`, `ℓ = log(x²+2)` | `(τ²+1)′ = 2iA′τ²`: the eliminant is the numerator of `A′` *as the normal form has it*, a cubic of 26 terms in `ℓ` with the factors `(ℓ+2)²`, `(x+3)²` uncancelled; an elimination `K P′ + L P` keeps every repeated factor of `P`, so no depth succeeds | `nzT 1` 0.2 s, `nzT 2` 29 s, `nzD 1` 8.7 s — a211's 10 s |
| o031 | `a² + ρ² + 6ρ + 9`, the numerator of `1 + w²`, `a = asin(…)`, `ρ = ∛(sin x)` | a sum of two squares in two transcendentals; true only because `w′ ≠ 0` | 2.6–10 s |
| w466 | the radical `Y = √(2 + cos(u)/(2 + 1/√(x+1)))` itself, `u = ∛(x+1)` | its radicand is a quadratic in `e^{iu}` with algebraic coefficients; `fListD` does not conclude | 8–19 s |
| w497 | no proposal: `asinh(1/((2−x)√(√(3x+2)+2)))`; once `log(Y + G)` is proposed, the numerator of `Y + G` | 5 terms in three radicals | `nzT 1` 4.4 s, `nzD 1` 5.5 s, `nzRootW` 23 s |

Three other costs showed on the way: `fListD` tests every *position* of `e.nodes`, which lists a
node once per occurrence (o031: 226 positions, 35 s; 2.9 s with each distinct atom tested once); the
same numerator is tested again at every inversion in `nf4`; and `propG` cross-multiplies the two
uncancelled normal forms (w474: `(354, 765)` terms against `(60, 486)`, 8 s).

**The tests** (`Mixed/ExactNZ222.lean`, namespace `Uni.NZ222`; all with the semantics of `AX.nzT`:
`t P = true → pev (gA x ρ (x :: e.nodes)) P ≠ 0` in every field that realizes the nodes).

* `nzAlg e f t (B, c) P₀`: `c` has a nonzero entry, the nodes of `B` are nodes of `e`, the
  numerator of the normal form of `c₀ + c₁B + ⋯` is proportional to `P₀`, and the numerator of `B′`
  (`dUE`) is known nonzero by `t`. Proof (`nzAlg_ne`): `P₀ = 0` makes `B` a root of `CPoly.toPoly c`,
  algebraic over `ℚ`, so `B′ = 0` (`Differential.deriv_eq_zero_of_isAlgebraic`, Mixed/KYBack).
  Used with `B` the atom when `P₀` is a polynomial in one atom (`uniOf`; `τ² + 1`: the numerator
  of `τ′ = iA′τ` needs the numerator of `A′`, next item), and with the hints `(B, [c, 0, 1])` of the
  search for the sums `c + B²` (`asinh(x)² + 1`; the radicand of `√(1 + G²)`). A hint is tried only
  on a polynomial with the monomials of its expected numerator (`mkHN`, untrusted filter).
* `nzFacC e t (Gs, Q) P`: `P = ∏Gs · Q` modulo `clE` (checked by expansion), every factor known
  nonzero by `t`. The factorization comes from `facs divs P`, repeated exact division (`pdiv`, a
  sorted-merge division, untrusted) by the numerators of the sums inverted in `e` (`divsOf`). This
  is what proves the numerator of `A′` nonzero: `(ℓ+2)² (x+3) (x²+2)^k × (a factor linear in ℓ)`.
* `nzInv e f t U P`: the numerator of `polUE P · U` is known nonzero. With `U = Y − G` for
  `P` the numerator of `Y + G`: the product is the constant `Y² − G²`.
* `nzStep`: `AX.nzT` at level 0; for a polynomial of two terms or more: `uniOf`/`nzAlg`, the hints,
  `nzFacC`, `nzInv`, the norm over a square root (`RTX.nzRootW`: `P = A y + B`, `B² − A² y²` known
  nonzero by the level below; w188's `1 + Y − eˣ/2`), then one elimination (`AX.nzT 1`). `nzG k`:
  `k` levels of `nzStep` over `AX.nzT 1`. The deep eliminations of `RTX.nzE` (`nzT 2`, `nzD`) are
  not run at all.
* `fListU` (`fListU_ok`): the rounds of `RTX.fListD e 1` with each distinct atom tested once;
  `fListG`: one more round, for the radicals whose radicand `nzG 1` knows nonzero.
* `cancD` (`cancD_ok`): for each `G` of `divsOf`, while `G` divides the numerator and the
  denominator (`pdiv`, checked by multiplication modulo `clE`), divide both.
* `memoT`/`mkT`: the answers of `nzG` on the numerators that `nf4` will invert (`invNums`,
  untrusted list), as a table built once by the caller (data, not a closure:
  the eta-expansion trap again — as a function returning a closure the table was rebuilt at
  every call, 39 s).

**The checks.** `rtCheckG hs k e F R T Ls` (`rtCheckG_hei`) is `RTX.rtCheckE` with these pieces:
`e − L − R − T = F′`, `L = Σ c D′/D`, compared by `propG` after `cancD`. `rtCheckH S …`
(`rtCheckH_hei`) is for a logarithm `log S` whose argument no test knows nonzero (o031:
`S = 1 + w²`): `rep S c u` puts the constant `c` in the place of every `inv S` of `u` outside the
other inverses and the nodes; `hp x ρ S u : E[X]` is `u` as a polynomial in that place, with
`hp.eval (val S)⁻¹ = val u` (`hp_self`), `hp.eval c = val (rep S c u)` (`hp_rep`),
`natDegree ≤ hdeg S u` (`hp_deg`); the identity `rep S j (e − L − R) = F′` checked in normal forms
(`eqG`) for `j = 1, …, d + 1` makes the polynomial `hp (e − L − R) − C(F′)` vanish at `d + 1`
points, so it is zero, so the identity holds at `(val S)⁻¹` — whatever `val S` is
(`eq_zero_of_natDegree_lt_card_of_eval_eq_zero'`). `F` must not contain `inv S` (its normal form
is computed once, without the replacement); degree gate `d ≤ 4`. `S` is read as the check reads
the integrand (`sInv S`: inverses of products split).

**The decision.** `chk1`: a size gate on `e − L` (`gate1`: 160 node positions, 4000 constructors), `rtCheckG`
at two levels, else `rtCheckH` for the first three sums; `chkN`: the gate, then `RNG.rnRun` (one
normalization of a radical of a rational radicand) with the proposal rewritten by the same
replacement (`replP`); `epDecideG cs e`: the first eight proposals. `epDecideG_ok : ∀ cs,
UOK (epDecideG cs)`, `epDecideG_spec`; axioms `propext`, `Classical.choice`, `Quot.sound`
(`axioms.txt`). a211's `epDecideL` is not called any more: every a211 vector is decided by
`epDecideG` (benchmark below).

**The search** (`Uni.EP222.cands`, `Mixed/ExactProp222.lean`, untrusted): a211's, with two more
kinds of logarithmic terms found through the same hash table of ratios at three points modulo
`ℓ`: `log(Y + cG)` for a square-root node `Y`, a product `G` of at most three atoms (two when there
are more than 16 atoms; `dfsG`) and `c ∈ {±1, ±2, ±1/2}` (`asinhParts`: the ratio
`(Y′ + cG′)/(Y + cG)`), and `log(1 + G) − log(1 − G)` (`atanhParts`: `2G′/(1 − G²)`). Hints: `sqHints`
(the sums `c + B²` among the sums inverted in `e` and the arguments of the logarithms proposed),
the conjugates `Y − cG`, and the arguments of the logarithms that are sums (for `rtCheckH`).

**The late hook** (`CLI/Exact222.lean`, `a222Text` in the place of `a211Text` in `Main.lean`).
`a211Text` was: the exact route; else `termwiseRef` and `a183SplitText` with each part decided by
the exact route *or the reference function* — so an undecided input paid the reference function
on its parts (and the 9–29 s of a failing `nzE`) until the 10 s clock. `a222Text`:

1. `a222ExactText`: `EP222.cands` (milliseconds), the proposals with leftover terms that are not
   terms of `ldDecide` dropped (`a222PropGate`), `epDecideG` on the rest.
2. If a proposal covering the whole input was checked and refused: stop (`a222Whole`).
3. `termwiseRef` only if the exact route decides one of the groups (its answers computed once);
   else `a222SplitText` = `a183SplitText` with the reference function called on a part only when
   the exact route has decided the other one.

So an input with no proposal leaves the hook after the searches on it and on its parts, and the
reference function runs only beside an exact part. The clock stays (`RTB_MSX`, 10 s).

**The targets**, main binary (faf1f18) → clone, on the Hyperstack VM at load 13–25 (about 2.5× slower
than the Mac mini), cap 45 s; answer (`E`, `N`, `–` none, `T` cut) and seconds:

| id | want | before: default / `--total` / `--ref` / `--nocert` | after: default / `--total` / `--ref` / `--nocert` |
|---|---|---|---|
| o031 | E | – 15.8 / – 21.3 / – 15.3 / – 15.3 | – 6.0 / – 12.9 / – 6.1 / – 5.9 |
| o036 | E | E 14.1 / E 14.2 / E 14.3 / E 13.8 | E 13.7 / E 13.8 / E 13.8 / E 14.5 |
| o040 | E | E 6.3 / E 6.2 / E 6.2 / E 6.2 | E 2.9 / E 2.8 / E 3.0 / E 2.8 |
| o046 | N | N 8.2 / N 8.3 / N 8.2 / N 8.2 | N 4.6 / N 4.5 / N 4.5 / N 4.5 |
| w262 | E | E 3.6 / E 4.9 / E 1.3 / E 1.4 | E 3.9 / E 5.2 / E 1.4 / E 1.4 |
| w466 | E | – 26.1 / – 26.1 / T 45.0 / T 45.0 | – 24.1 / – 23.9 / T 45.0 / T 45.0 |
| w474 | E | – 17.9 / – 18.3 / – 18.1 / – 18.2 | E 12.0 / E 11.5 / E 11.7 / E 11.6 |
| w497 | N | – 17.3 / – 17.3 / – 24.8 / – 24.3 | N 20.0 / N 20.2 / N 27.5 / N 27.3 |
| w502 | N | – 26.1 / – 26.1 / T 45.0 / T 45.0 | – 23.9 / – 24.1 / T 45.0 / T 45.0 |
| w497 without `x tan x` | E | E 7.0 / – 3.0 / – 1.3 / – 1.3 | E 7.3 / E 7.2 / E 5.0 / E 5.1 |
| w188 (read) | E | E 16.8 / E 16.8 / T 45.0 / T 45.0 | E 16.8 / E 16.8 / T 45.0 / T 45.0 |
| o031 with `∛x` for `∛(sin x)` | E | – 20.6 / – 20.5 / – 23.6 / – 22.8 | E 19.5 / E 19.4 / E 22.4 / E 22.3 |
| `(asinh(log x/(x+1)))′` | E | – 5.2 / – 5.3 / – 4.6 / – 4.5 | E 5.6 / E 5.5 / E 4.6 / E 4.7 |
| `(tan(√(x²+1)/(log x+2)) + log(log²x + x))′` | E | – 7.8 / – 7.7 / – 7.5 / – 7.5 | E 5.9 / E 6.0 / E 5.8 / E 5.6 |
| `(asinh(√x/(log x+1)))′` | E | – 1.8 / – 1.6 / – 0.6 / – 0.6 | – 2.5 / – 2.2 / – 1.2 / – 1.2 |

o040 and o046 are faster (6.3 → 2.9 s, 8.2 → 4.6 s; only the hook changed, so the difference is
the check). o031 stays undecided and loses the 10 s of the hook (15.8 → 6.0 s).
w497 is decided 3 s later than it was refused. The last row is the cost of the route on an
undecided input with a proposal whose check fails: +0.6 s.

**The new vectors** (`newvectors.txt`), the same way:

| id | want | before: default / `--total` / `--ref` / `--nocert` | after: default / `--total` / `--ref` / `--nocert` |
|---|---|---|---|
| c01 | E | – 0.8 / – 0.7 / – 0.3 / – 0.2 | E 0.9 / E 0.8 / E 0.3 / E 0.3 |
| c02 | E | – 5.2 / – 5.3 / – 4.6 / – 4.5 | E 5.5 / E 5.4 / E 4.8 / E 4.7 |
| c03 | E | – 2.8 / – 2.5 / – 1.5 / – 1.5 | E 3.1 / E 2.9 / E 1.8 / E 1.7 |
| c04 | E | – 4.7 / – 4.8 / – 4.7 / – 4.7 | E 4.2 / E 4.1 / E 4.2 / E 4.1 |
| c05 | E | – 7.5 / – 7.4 / – 7.2 / – 7.2 | E 5.7 / E 5.9 / E 5.8 / E 6.0 |
| c06 | N | – 3.7 / – 3.3 / – 1.9 / – 1.9 | N 3.5 / N 3.0 / N 1.8 / N 1.8 |
| c07 | N | – 2.6 / – 2.8 / – 1.5 / – 1.4 | N 2.8 / N 3.0 / N 1.4 / N 1.4 |
| c08 | N | – 2.8 / – 2.3 / – 1.2 / – 1.3 | N 2.8 / N 2.3 / N 1.1 / N 1.1 |

**survey208** (684 inputs, default mode, cap 30 s, both binaries on the VM; `runs/s208all_*.tsv`):
51 inputs undecided by both, total time 636.9 s → 566.7 s (eleven of them 1–10 s faster: w038, w176
26.1 → 16.2, g026 22.1 → 12.6, w177 18.0 → 8.9, w157 12.2 → 3.3, w171, w165, o034, o048, o044, w142;
none more than 1 s slower); 630 decided by both, 815.7 s → 826.7 s, no answer changed, none lost; the
eleven inputs that a211's hook decided (o036, o046, w002, w039, w042, w131, w144, w153, w188, w211,
x028) are decided by `epDecideG`; three more are decided: w146 (E), w173 (N), w190 (E). w188
(`y² + y eˣ = x`, `F = 1/(y + 1)`) needed the norm over a square root in `nzStep`
(`RTX.nzRootW` with the leveled test): without it `1 + Y − eˣ/2` was not known nonzero and the
answer of a211 was lost — the one regression found on the way.

**Benchmark** (VM clone, 6304 vectors): default `ok 6295, wrong 0, timeout 1, no answer 8`
(6512 s); `--total` `ok 6296, wrong 0, timeout 1, no answer 4, outside 3` (6770 s); `--ref`
`ok 6302, wrong 0, no answer 2` (4671 s); `--nocert` `ok 6301, wrong 0, no answer 3` (4315 s). The
lines that are not `ok` are old vectors at the tool's 15–20 s clocks on the VM (the known ones,
and five more in the default and `--total` runs, which ran at load 50–68; re-run with main's binary
and this one in turn they behave the same); details in a222's final-report.md.

**Not done.**

* **o031**: the proposal is right, and `rtCheckH` removes the obstacle a211 reported (`1 + w²`:
  the two normal forms with `1, 2` in the place of `1/S` are computed, 5.4 s each on the VM); the
  identity then needs `ρ³ = sin x`, and `clE` has the relation of a radical only when its radicand
  is a polynomial in the atoms (`radsOf`). `RNG`'s normalization gives that, and its expression
  has 654 node positions and 6149 constructors: `fListU` 19 s, a nonzero test of a two-term
  polynomial 28 s, `epDecideG` 148 s and no answer. Behind `gate1` now (the route refuses it in
  0.5 s). What is needed is a compact node list for the normal forms (`RNG.ctx` does it for `plan`
  only) or the relation `yⁿ = P/Q` in `clE` without normalization — both are edits of the
  low-level files. With a polynomial radicand the same shape is decided: `log(1 + asin((x²+1)/3)²/(∛x + 3)²)′`
  (E in 19.5 s on the VM, 16 s of it the chain before the hook; not added as a vector for its time).
* **w466, w502**: after normalization 184 positions; the radicand of the new radical (a quadratic
  in `e^{iu}` over `ℚ(x, √(x+1), ∛(x+1))`) is not known nonzero by any test, old or new (`nzAlg`
  needs rational coefficients). The normalization itself (`RNG.stepD` for the proposal, `RNG.step` for the run:
  `fList (ctx e) 2` each) costs 7.4 s there before the gate can refuse: the hook takes about 8 s on
  them (10 s before).
* **`asinh(√x/(log x + 1))`**: proposal found; `RNG.plan` does not normalize `√(x/(ℓ+1)² + 1)`
  beside `√x` (not investigated), so the radical has no relation and the check fails (0.4 s).
* **The general reading `u = log g`** (item 3): not built. Every elementary target of cause 2 is
  an exact derivative that the check accepts with `τ = exp(i a)` for any `a`, so none needs it, and
  the reading is not sound in general (`x` is algebraic over `Kc(u)` only for special `g`; a198's and
  a211's argument). The N inputs whose non-elementary part is itself a trigonometric function of
  `log g` remain undecided.
* **Powers of a factor** and a certified printed antiderivative: as a211 left them.
* **Time of the new answers**: the route runs after the whole chain. w474 takes 11.3 s on the VM,
  of which the route is 3.3 s; w497 20 s (route 6 s, the chain 14 s). The vectors added are the
  ones under 6 s on the VM.

<!-- continues notes/survey194.md (append after the a221 section) -->

## a232 (2026-12-24): antiderivatives read off the certificates of the relation routes; curves `log x = Q(y)`; what the other classes need

Built and measured on the Hyperstack VM, on faf1f18 + a221.diff. Files: `Mixed/RelAnti232.lean`,
`CLI/Anti10.lean`; edits in `CLI/Parse.lean` (import, six call sites, one label),
`CLI/Where202.lean` (one function, one call), `scripts/bench.py`.

### 1. Relation routes (`uDecideRelTX` 96, `uDecideRelXEWK` 64, and the five other instances)

* What the decision checks. `relRun D Ls e′ e` is `relCheck e e′ Ls && D e′`; `relCheck` is an
  equality of normal forms `e = ∑ c D′/D + e′`. For the proposals of `relPropE`/`relPropM`/
  `relPropMN` the leaf is `dF D F`: `e′ = 0`, or `exactK e′ F` (`e′ = q F′`, the `q` hidden in a
  cross multiplication), or `D e′`. `uDecideRelT` checks `relCheckT` (a unit `U` and its
  conjugate) and then runs `uDecideRelE` on the remainder.
* The theorems. `REL.exactKQ` returns the `q` (`RTX.propQ` on the same normal forms; nothing more
  is computed) and `exactKQ_isSome` says it answers exactly when `exactK` does; `exactKQ_eq :
  e = (q F)′`; `relCheck_eq`, `relCheckT_eq` are the identities as equations in the field. The
  deciders `RA232.uRel…A` return `Option (Bool × Option Anti)`, `Anti = UE × List (ℚ × UE)`;
  `…_fst` is the equality with the old decider after `.map Prod.fst` (so `UOK`, totality and the
  call order are inherited, and the tool's decision cannot change), `…_anti` the identity
  `val e = (val G)′ + ∑ c (val D)′ (val D)⁻¹`. The field of the `_anti` statements is any
  differential field of characteristic 0 with `x′ = 1` realizing the nodes: no generation
  hypothesis, no constants hypothesis (they are needed for *not elementary* only).
* Generic part: `uRelPA P DA` for any proposer `P` and any carrying decider `DA`
  (`uRelPA_fst`, `uRelPA_aok`), `liftA` (a decider without antiderivative: the second component
  is `none`), `orA`; a new relation route gets its antiderivative by instantiating these.
* When the antiderivative is `none`: the remainder was decided by a decider that solves a Risch
  equation on the curve (`uDecideKEK`, `uDecideKEW`, `uDecideKEWK`, `uDecideKP`, `uDecideKB`)
  or by `rtDecideE`, `uDecideS`, `uDecideTw`. These do find a solution, but return a `Bool`.
  Giving them the `…A` shape is the next step for the 5 vectors left (and for the routes
  `uDecideKEK` etc. called directly).
* The twist `uDecideKapRel`/`uDecideRelTK` (3 vectors): the relation holds after `√κ`; the
  antiderivative has coefficients in `ℚ(√κ)`, so `Anti` needs constants `a + b γ` and the
  statement a field with `γ² = κ` (the argument of `kap_core`, about 150 lines).
* Census on the VM (189 vectors of the family): 161 decision-only answers now print the
  antiderivative, 5 do not, 23 are N; no decision changed; total time 102 s → 98.5 s (the
  A-versions do the same work). All 161 checked by sympy.
* The reading `x = y + s` of a158 prints the antiderivative of `g(y)`, not of `e^D g`: the line
  now says so. (A printed antiderivative under a reading is always that of the reading; the
  checker `checks/check_rel.py` multiplies by `e^D` and substitutes.)

### 2. Curves `c log x = F(y)` (a202), 25 vectors

The reading is an expression in `y` and `exp(Q(y))`, i.e. in the class of the total integrator.
`a232TowerAnti pe r` replaces the line `elementary` of the reference answer by the answer of
`lineTotal` when there is one; no search, no clock (33–200 ms measured on the read integrands).
The answer is in the variable `y`, written `x`, as the reading header says. Checked by sympy from
the input alone (`checks/check_where.py`). `(y/x + 1)/(3*y^2 - log(x)) where y^3 - y*log(x) = x`
is not of this shape and stays a decision.

### 3. What the other classes of a221's census need (not done)

* `akcDecideA` (42): correctness is `conic_elem`, an existence theorem on a conic with algebraic
  constants (a rational parametrization exists, so the integral is elementary); the decision
  computes no certificate. An antiderivative needs an integrator: the parametrization over
  `ℚ(α)` explicitly, partial fractions there, and `Anti` with algebraic coefficients.
* `tDecideT4` (36): the route is `runTrigN t4SumS`; the leaves `t4PairX`/`t4PairL` do check a
  `GAnti` by `gCheck`, and `gCheck_spec` is an identity, so `t4_el` can be restated as
  `tf.ev g = (A.v)′ + ∑ c D′/D` over `g4 x v τ₁ i τ₂`. What is long: (i) the same for the
  Hermite leaves (`hTestE`, `hElCore`), (ii) `t4SumS`/`t4SumP`/`dXP`/`dXH` return `Bool`s through
  five layers, (iii) the statement lives in `E(i)` with `τⱼ = Cⱼ + i Sⱼ`, so the transport of
  `runTrigN_spec` has to be redone for an identity, and the printer needs `exp(i b)` back in
  sines and cosines.
* `uDecideEulerK` (25): an Euler substitution, then the inner chain; 24 of 25 already try the
  integrator and print "abandoned after N s" (4 s on the VM). The antiderivative is that of
  the inner decider pulled back, so it needs the `…A` shape for the whole inner chain.
* `uDecideS` (41): 16 are the where-curves of §2 (done); the rest are readings (`ueGuard`,
  `ProdBranch`) whose integrator is abandoned on its clock (log powers, cube roots).
* By route, where-curves still decision only (a221's census): 10 of degree one in `x`
  (`linCurveText`), 10 of the a210 tower route, 5 `uDecideKA`, 5 `uDecideKRT`, 3 `chebDecide`,
  3 `uDecideORX`.

### 4. `scripts/bench.py`

`has_anti`: a tag inside a `part k: …: elementary` block covers that part; an answer is
complete with a tag at top level or one in every part. On a221's outputs 5 answers counted
complete are not (two parts, one tag).
<!-- continues notes/survey194.md (after the a218 section "finishing a210 — the condition y′ ≠ 0, w004, the indicial bound, the antiderivative over an exponential") -->

## a230 (2026-12-24): T8 — the exact part over an exponential: fast rows, the candidates, `exactTRE` proposed

Inputs: a218 "Not done" 1 (a proposer for `exactTRE`), a210/a218 on the speed of `exactTG`, and
the question whether the box of `searchTEVQ` is complete. Files (all new):
`Mixed/NKExactTGQ230.lean`, `Mixed/NKDecidesTEVQ230.lean`, `Mixed/NKWitQ230.lean`,
`Mixed/NKCand230.lean`, `Mixed/FrontNKE230.lean`, `Mixed/FrontNKC230.lean`, `CLI/EC230.lean`;
`Main.lean`: one import, and in `whereF` `a230NKExpText` in the place of `a218NKExpText`.
The diff is against faf1f18 + a218.diff. Times are on the shared VM (load 20–65 on 32 cores;
about twice the Mac mini).

**1. Where the time of `exactTG` went** (profiled stage by stage, `work/Prof230.lean`). Not in
the linear algebra: in the arithmetic. `MOr = MO.normalizeBy redL` runs the executable Euclidean
algorithm of `F_m[t]` after every operation: one product of two entries of the cubic
`y³ + eˣ y = eˣ + e²ˣ` costs 14.6 ms with `MOr`, 0.5 ms unreduced and 3.8 ms reduced by
`redFast` (a210's `MTRedFast`: a gcd proposed over the rationals, the identity `A′ B = A B′`
checked). With `x` in a coefficient the rows cost 3.1 s (`nkRows`), the matrix 3.5 s (`tgW`),
the check of the power sums 1.2 s.

**2. `MOq`, and a defect of the fast reduction.** `MOq = MO.normalizeBy redFZL`, `redFZ` =
`redFast` except that a fraction whose numerator is the zero polynomial is read as the code of
zero. The exception is needed: the proposer of `redFast` returns a zero denominator for `0/B`
when `B(0) = 0` (`RFP.reduce.oneLike`), the check fails, the fraction stays `0/B`; then the
common denominator `q` of the matrix keeps the factor `t`, `q(0) = 0`, and every candidate is
refused (`y³ = eˣ + e²ˣ` went from "not elementary" to no answer in the first version). `MPq`
is the model of `MOq` (`ev_redFZ`), with the same `sem` as `MPr`, so the statements about `MPr`
transfer by `rfl` at the boundary (`WexSpecQ`, `ExWQ`, `evθQ_eq`, `toPoly_MPq`).
The proofs of `exactTG_correct`, `traceCR_sound`, `exactTEV_correct`, `nk_iffTEV`,
`exactTLEVSW_valid` and of the front end were ported mechanically (generators `gen/gen1–4.py`:
the source text with the names replaced, the places where the model matters rewritten by hand).
New statements: `exactTGQ_correct`, `traceCRQ_sound`, `exactTEVQ_correct`, `nk_iffTEVQ`,
`exactTLEVSWQ_valid`, `frontNKExp230_sound`, `frontNKExp230W_dec`, `frontNKExp230W_valid`,
`frontNKExp230WLine_sound`, `frontNKExp230WLine_valid` — the statements of a210/a218 with the
new functions. After: `nkRows` 580 → 170 ms and `tgW` 490 → 200 ms on the cubic; 3100 → 365 ms,
3500 → 307 ms and `traceCR` 1170 → 64 ms with `x` in a coefficient.

**3. The candidates** (`Mixed/NKCand230.lean`; unverified, each one checked by `exactTEVQ`).
* *Is the box of a210 complete?* No. `searchTEVQ` tries two bases (`nkTc`, normal at infinity;
  the powers of `θ`) and the shifts `{0} × {−1, 0, 1, 2}^{n−1}`. A scan of cubics
  `y³ + a₂ y² + a₁ y = a₀` with constant coefficients, both shapes holding
  (`work/Scan230b.lean`: for each basis and shift, the tests that the exact test makes before it
  solves anything — no pole at `t = 0`, the gauge at `0`, the degree of the `W`-matrix, the
  triangular limit, the diagonal read) finds curves where no pair passes. Two were then run
  through the function of a210 itself (`frontNKExp nkLine … 3`, `work/Old230.lean`):
  `y³ + t³ y = t⁴ + t⁷` → `none` in 3.0 s (both bases have a pole at `t = 0`: `d₀ = 4`, so the
  powers of `θ` are not integral at `0`, and `nkTc` divides by more);
  `y³ + t y² + t³ y = t² + t⁵` → `none` in 84 s (`nkTc` has a pole at `0`; the powers of `θ`
  need the shifts `(0, 2, 3)`, and `3` is outside the box); `y³ + (t + t³) y = t + t⁵` → `none`
  after 47 min. Degree 5 in `t` is the smallest in the family scanned: of the 156 curves with
  both shapes, no pair of the box passes on 93 (0 of 14 at degree ≤ 4, 8 of 24 at degree 5, 44
  of 62 at degree 7, 41 of 56 at degree 8).
* *What is tried now.* A third basis, `θⁱ / t^{⌊i d₀/n⌋}` (`nkTc0`; `d₀ = ord₀ a₀`), normal at
  `t = 0`. Shifts: `0`; then every combination of `⌊i d/n⌋` and `⌈i d/n⌉` (`θⁱ ∼ t^{i d/n}`),
  for `nkTc0` and for the powers of `θ`; then the box. The limit at infinity has to be upper
  triangular as it stands (no gauge at infinity is proposed), which is why neither "all
  floors" nor "all ceilings" is enough: `(0, 2, 3)` is `⌈5/3⌉, ⌊10/3⌋`.
* *The degree test in the proposer* (`dgInfE230`). `dgInfE` of a210 checked the triangular
  limit and read the diagonal, but not that the `W`-matrix has no pole at infinity; a shift
  failing only that test went to `exactWREV`, which refused it after computing the indicial
  bound (3 s on a cubic). The test costs 0.12 s in the proposer.
* *The indicial bound once.* The candidate needs the bound `B` of `indBound2` only to rebuild
  the denominator of the system; `exactWREV` computes it again. It is `0` on every curve met,
  so the first pass guesses `0` (a wrong guess makes a diagonal that the exact test refuses) and
  a second pass computes it only if the first gave nothing.
The scan (504 cubics, `a₀` a binomial of degree ≤ 8, `a₁`, `a₂` of at most two terms; the
indicial bound taken as `0`): each of the 156 curves with both shapes has a passing pair among
the new candidates. That is an observation, not a theorem, and passing the pre-tests is
necessary for an answer, not sufficient. Through the command line, of the 38 curves of degree
≤ 5: 15 answered before, 24 after (the others wait for `indBound2`, §5).

**4. `exactTRE` proposed, and the completeness theorem reached from typed input**
(`Mixed/FrontNKC230.lean`). `nk_decidesTREP` decides constant curves over an exponential with
both shapes — for every large bound `searchTREP` answers — but its `Encodable` enumeration
never ends in practice and nothing produced the precomputed candidates. `preTRE`: the basis
`nkTc0` (its residue matrix at `0` has the eigenvalues `i d₀/n − ⌊i d₀/n⌋ ∈ [0, 1) ∩ (1/n)ℤ`,
so `N₀ = n`), the shifts `⌈i d/n⌉ − ⌊i d₀/n⌋` (then the floors), and `C` the permutation that
orders the rescaled basis by its order at infinity. `constCurveC` recognises a constant curve
(the coefficients of the compiled polynomials read by `ratValC`, confirmed by the zero test;
`constCurveC_spec` gives the monic `F₀ ∈ ℚ[X][X]` of the theorem). `frontNKExpC_sound`,
`frontNKExpC_decides` (under `frontNKExpCGate`: for every realization, a bound from which the
front end answers, correctly). It answers on the seven cubics tried, in 6–31 s (the rows of
`exactTRE` are still the slow ones), with the answers of §3; it is the independent check of the
new N vectors. Not called by the command line: slower than `frontNKExp230W` on the same class,
and no antiderivative.

**5. What limits the route now**: `indBound2` inside `exactWREV` — 2.5 s when the common
denominator of the matrix has degree 6, 3.4 s at 6 with a larger numerator, 70 s at degree 8
(`y³ + eˣ y = eˣ + e⁵ˣ`: no answer within the clock, before and after). It interpolates the
indicial polynomial of degree `n · deg q` at as many points, each a determinant over `F_m`.

<!-- continues notes/survey194.md (after the a230 section "T8 — the exact part over an exponential: fast rows, the candidates, `exactTRE` proposed") -->

## a237 (2026-12-25): R11-3 — the indicial bound inside the exact test over an exponential; `exactTRE` on the fast rows

Inputs: a230 "Not done" 2–4 and "Found on the way". Diff against 05ba615. Times on the shared
VM under load 20–60 (about twice the Mac mini, and noisy).

**Where the time was.** `indBound2` (`Mixed/SysIndM2.lean`) is
`intRootBound2 (indCoeffsC …)`; a218 replaced `indCoeffsC` by an interpolation of the indicial
norm at `d n + 1` integers (`indCoeffsC218`). Each value is `detF` of the `d × d` multiplication
matrix of `P_k = pdetC(A₀ − k dq I)` modulo `q`. `detF` expands along the first row and
recomputes the minor of every path: `≈ e d!` products of codes. For
`y³ + eˣ y = eˣ + e⁵ˣ`: `d = 8`, `n = 3`, 25 values, 77 s of 77 s (`work/Prof237.lean`).

**Path A, an equality (`Computable/DetFast237.lean`).** The minors met by the expansion are
those of the last `n − r` rows on a set of `n − r` columns. `detTab237` builds, from the last
row up, the table of them indexed by the bit mask of the columns still present; `detStep237`
is one row of the expansion reading the table below. Proof of `detF_eq_237`: `detF = detL237`
(the expansion on the list of remaining columns; `filter_bne_getD237` for the deleted column),
`detM237` (the same on masks, `bits237` the list of bits of a mask, `bits237_xor`), and
`detTab237_getD` (the table holds `detM237`). No ring law: both sides are the same expression
in `add`, `mul`, `neg`, so the equality is of functions and `@[csimp]` applies
(`detF_eq_detF237`). The csimp lemma replaces compiled code only in declarations compiled after
it is imported, hence the import in `Computable/SysIndC.lean` (741 modules of Main's closure
rebuild; the one alternative was to edit `Computable/DetF.lean` itself). Measured: `indBound2`
2793 → 1246 ms at `d = 6`, 77199 → 3379 ms at `d = 8`.

**Path B, a new function with the same specification (`Computable/IndFast237.lean`,
`Mixed/SysIndG237.lean`).** After A the time is in the `d` divisions `P Xʲ mod q` (1.3 s) and
the `d 2ᵈ⁻¹` products (2.8 s). `shiftCols237`: column `j + 1` is `X · col_j mod q`, one
subtraction of a multiple of `q` (`toPoly_shiftCols237`). `detG237`: elimination on the rows,
pivot the first row with a non-zero head (exact test `isZ`), `elimRow237`; the sign is counted
by the position of the pivot. `detG237_spec`: for `n` rows of length `n`,
`sem (detG237 rows) = det (values)`, by induction on `n` (expansion along the first column
after the row operations, `Matrix.det_succ_column_zero`; the case of a zero column gives 0).
`sem_indValG237` is the statement of `sem_indValC`; `sem_indCoeffsG237`, `indCoeffsG237_root`
those of `sem_indCoeffsC`, `indCoeffsC_root` (the Vandermonde inverse of a218 as before, the
Lagrange basis computed once, `A₀` as a table). `indBound237 := intRootBound2 (indCoeffsG237 …)`
with `indBound237_spec`, `indBound237_isSome`: same statements and argument order as
`indBound2_spec`, `indBound2_isSome`, so the consumers change by renaming only:
`NKExactWRE` (which imports the new module), `NKExactWRESome`, `NKWitTRE`, `NKExactWREV`,
`NKExactWREVL`, `NKExactWREVSome`, `NKExactWitE`, `NKCandE210`, `NKCand230`,
`NKExactTLEVGSome` (105 modules of Main's closure rebuild). The logarithmic exact tests
(`NKExactWR…`), `SysExp`, `SysPrim` and the files on several places keep `indBound2` (faster
by A). Measured at `d = 8`: `pdetC` 58 ms, division and shifts 184 ms, elimination 333 ms,
interpolation 323 ms; `indBound237` 0.95 s against 3.4 s (A) and 77 s; with `e³ˣ y` in the
curve (larger codes) 1.9 s against 7.0 s.

**Result on a230's scan** (`results/t38-*.txt`, `results/t14-*.txt`; the route's clock is
`RTB_MS210` = 7 s): the 38 curves of the degree-5 family: 20 answers before, 28 with A alone,
35 with A and B; the 14 without an answer in a230: 11–12 answer in 2.1–6.6 s (two runs; one
curve at 6.9 s in one run and over the clock in the other);
`y³ + eˣ y² + (eˣ + e³ˣ) y = eˣ + e⁵ˣ` is still over it (rows 1.4 s, two `tgW` 1.2 s, bound
2.1 s, then the exact test); `y³ = e²ˣ + e⁵ˣ` is not this route's bound (three bounds of 85 ms
each in the profile; a230 already noted it; not investigated).

**`oneLike`.** `RFP.reduce` returns `(0, oneLike d)` for a zero numerator; `oneLike` built the
polynomial `1` of the depth of `d` by following the constant coefficients, and a zero constant
coefficient is the empty polynomial `p []` whatever its depth, so `0 / B` with `B(0) = 0` got
the denominator `p [p []] = 0`, the check of `redFast` failed and the fraction stayed `0/B`.
It follows the leading coefficients now (`getLast?`; non-zero in a normalised polynomial).
`oneLike` became a top-level `partial def` (it was a `where` clause); RFP is in no statement,
no proof changed. `#eval` (`work/One237.lean`): for `B = p [p [], p [c 1]]` the old clause
gives `[[]]` (a polynomial whose one coefficient is zero), the new one `[[1]]`, and
`reduce 0 B` now has the denominator `[[1]]`. No change of time or answer was measured from it.
`redFZ` of a230 (which read a zero numerator before reducing) is left as it is.

**`exactTRE` on the fast rows (`Mixed/NKExactTREQ237.lean`, `Mixed/FrontNKCQ237.lean`;
library only).** `exactTREQ`: `exactTRE` with the rows `exactTGQ` of a230 (operations `MOq`)
and the entries reduced by `redQ`; `wexSpec_exactWREQ`, `exactTREQ_correct` (statement of
`exactTRE_correct`), `nk_sufficientTREQ`, `nk_necessaryTREQ`, `nk_iffTREQ`. For the decision
theorem no comparison of the two tests is needed: `searchTREPQ` tries the candidates with
`exactTREQ` and then runs the old enumeration `searchTRE`; `searchTREPQ_sound` (an answer is
one of `exactTREQ` or of `exactTRE`, both correct), `searchTREPQ_complete` (it answers where
`searchTRE` does), `nk_decidesTREPQ` (statement of `nk_decidesTREP`). The front end
`frontNKExpCQ` = `nkCCore` of a230 with the last step `finCQ`; `frontNKExpCQ_sound`,
`frontNKExpCQ_decides` and the two `Line` forms. The trace check inside `nkCCore` is still on
the slow rows. Measured (`work/Box237.lean`): `y³ + eˣ y = eˣ + e²ˣ` 2.6 s against 7.1 s for
`frontNKExpC`, `… = eˣ + e⁵ˣ` 4.7 s against 14.9 s (both `some false`, both after B).

**Not done.** `frontNKExpWhy` (a210, `Mixed/FrontNKE210.lean`) is not ported: neither Main nor
CLI refers to it. `frontNKExpCQ` is not wired into the tool. A completeness proof of the
candidates of the tool's route (a230 "Not done" 1) is untouched.

<!-- continues notes/survey194.md (append after the a230 section) -->

## a239 (2026-12-24): the answers "elementary" without an antiderivative, counted by route; the exact route, the radical curve and the binomial substitution print what their checks prove

Built and measured on the Hyperstack VM on 05ba615. Files: `Mixed/KAAnti239.lean`,
`Mixed/RatSubAnti239.lean`, `Mixed/ExactAnti239.lean`, `CLI/Anti239.lean`; three hunks in
`Main.lean` (one import, the hook at the end of `answerCore0`, the answer of the raced exact
route in `answerCore`).

### 1. Which route answers the decision-only vectors

`tools/census.py` (scratch directory) runs every vector and keeps the output; the answers that
`scripts/bench.py` counts as "elementary certified without its antiderivative" are grouped by
the route named in their first `[certified decision: …]` tag. The count depends on the machine:
the routes run under clocks, so the speed of the machine changes which route answers (the
exact route of a222 is raced beside the core). `tests/baseline.txt` has 876; the unmodified
binary of 05ba615 on the VM of this round (about 2.4 times slower than the baseline run, by
the total time) gives 906 in the census and 918 in `scripts/bench.py` under load. Census of the
unmodified binary against the final one, same machine, same hour (old vectors only; all 148
groups in `checks/route-table.tsv`):

| route (first tag) | without antiderivative before | gained | still without |
|---|---|---|---|
| `Uni.NZ222.epDecideG` | 65 | 53 | 12 |
| `akcDecideA` | 42 | 5 | 37 |
| `tDecideT4` | 36 | 0 | 36 |
| `uDecideS` | 27 | 0 | 27 |
| `uDecideEulerK` | 25 | 0 | 25 |
| `cbDecideT` | 20 | 0 | 20 |
| `subTXG` | 19 | 3 | 16 |
| `uRun0_spec` | 18 | 3 | 15 |
| `sfDecide` | 18 | 9 | 9 |
| `Uni.trigSinCosTan` | 17 | 0 | 17 |
| `kumDecide_spec` | 17 | 10 | 7 |
| `uDecideHL` | 15 | 10 | 5 |
| `axQ1` | 14 | 2 | 12 |
| `axB` | 14 | 0 | 14 |
| `brDecide` | 13 | 0 | 13 |
| `nestDecide` | 13 | 4 | 9 |
| `acsDecide3` | 13 | 1 | 12 |
| `daDecide` | 13 | 0 | 13 |
| `tDecideLX` | 12 | 3 | 9 |
| `uDecideKA` | 12 | 11 | 1 |
| `cfDecide` | 12 | 0 | 12 |
| `rexDecide` | 12 | 11 | 1 |
| `decideExp_spec_subst` | 11 | 0 | 11 |
| `kumHypMob_spec` | 11 | 0 | 11 |
| `nestXDecide` | 11 | 2 | 9 |
| `conicDecide_spec` | 11 | 0 | 11 |
| `Uni.llDecide` | 11 | 0 | 11 |
| `linDecide_spec` | 10 | 0 | 10 |
| `lamDecide` | 10 | 0 | 10 |
| `decideExpExp_spec_subst` | 9 | 1 | 8 |
| `rtDecideE` | 9 | 1 | 8 |
| `asBr` | 9 | 0 | 9 |
| 116 more groups of fewer than 9 | 357 | 80 | 277 |
| **all** | **906** | **209** | **697** |

(4 more answers are complete after that were not in this class before — 3 without a
certificate, 1 display — by timing; none went the other way: the census counts 5473 → 5686
complete answers on the old vectors.) How the 209 were gained: 55 by `epCert_anti` as the check of the
deciding route (§2), 25 by `radCert_anti` (§3), 8 by `kum_ratSub_anti` and 1 conic (§4), 116 by
a certificate of its own (§5: 109 exact, 7 nested radical), 4 by timing alone.

### 2. The exact route (`Mixed/ExactAnti239.lean`)

* What the decision checks. `epDecideG ps e` accepts a proposal `p = (F, R, Ls, hints, S)` when
  `chk1 p e`: with `L = ∑_{(c,D) ∈ Ls} c D′/D`, either `axCheckG` / `rtCheckG` (the normal forms
  of `e − L − R` and `F′` cross-multiplied: `e − L − R = q F′` for a rational `q` that the
  check never names) or `axCheckH` / `rtCheckH` (the identity with `q = 1`, as a polynomial in
  the inverse of a sum). `chkN` adds the normalization steps `RNG.step`, `RNG.stepD`.
* The theorems. `axQ222`, `rtQ222` are the two cross-multiplying checks returning the ratio
  (`RTX.propQ` on the same normal forms: nothing more is computed), with `axQ222_chk`,
  `rtQ222_chk` (they answer when `axCheckG`, `rtCheckG` do) and `axQ222_eq`, `rtQ222_eq`
  (`val e − L = q · (val F)′`). `axCheckH_eq`, `rtCheckH_eq` are the equations behind the two
  other checks (the proof of `axCheckH_hei` stopped one step before it concludes; the file is
  generated from the repository's proof by `tools/gen_exact.py`, kept in the scratch directory).
  `chk1A p e : Option ℚ` is `chk1` returning the ratio; `chk1A_dec : chk1A p e = some q →
  chk1 p e = true`; `epCert p e` asks in addition `gate1 e`, no normalization step applicable
  (`RNG.step e = none`, `RNG.stepD e = none`) and `R = 0`; `epCert_dec : epCert p e = some _ →
  epDecideG [p] e = some true`; `epCert_anti : val e = (q · val F)′ + ∑ c (val D)′ (val D)⁻¹`.
  The field is any differential field of characteristic 0 with `x′ = 1` realizing the nodes.
* Lean detail worth keeping: two definitions written with the same `match` do not share a
  matcher, so `rw` between `chk1` and `chk1A` fails with "motive is not type correct"; the proof
  that works is `cases hL : lgUE …`, `split at h`, `split_ifs with c1 c2 c3` and casts
  `have c1' : (!gate1 …) = true := c1`.
* In the tool (`a239ExactPE`): the same reading, gates and proposals as `a222ExactText`; the
  first of the first eight proposals with a certificate. The exact route is raced beside the
  core in `answerCore`, so its answer does not pass through the end of `answerCore0`: the
  second hunk of `Main.lean` is there for that.
* Not covered: `R ≠ 0` and sums `S` (the antiderivative then needs `ldSum`/`atSum` terms printed
  from the hints), and an integrand on which a normalization step applies (the proposal is
  checked against the normalized expression; `RNG.rnRun_ok` relates the two decisions, and the
  equation between the two values, which the antiderivative needs, is inside its proof and
  not stated). In the census 12 answers of this route stayed decisions
  for these reasons or because the clock ran out.

### 3. The candidate on the radical curve (`Mixed/KAAnti239.lean`)

`uDecideKA` and `uDecideHLF` build the tower of the reading (`Prep.run`, `uAuto`), take a
candidate (`KX.exactCand`: an exact derivative; `HL.hypLogCandF`: a logarithm
`log((U + V y)/(U − V y))` and the rest) and run `antiCheckR`. `antiCheckR_spec` is what the
check proves, as an equation: `e = v′ + ∑ c u′/u + ∑ U′ · r(U)/s(U)`. `radCert gen e` returns
the candidate together with the reading; `radCert_run` says that the decision ran exactly this
check; `kaCert_dec`, `hlCert_dec` give back the decision; `radCert_anti` is the identity for the
parsed expression, the radical being `evRaw x (ρ (.root n a))`. In the tool this also answers
curves given by `where` that `radFind` reads as a radical, with the shift (`y² + 3y = x⁵`:
`y = √(9/4 + x⁵) − 3/2`). `uDecideNeg` (the twist `w = i y`) is not covered.

### 4. The binomial substitution (`Mixed/RatSubAnti239.lean`)

`kumDecide_spec` with the certificate `ratSub` checks `c u′ = 1` and `c e D(u) = A(u)` by the
zero test of the curve. `kum_ratSub_anti` composes this with `integrateRational` and
`rationalCheck_integrateRational`: `e = (gn(u)/gd(u) + Q(u))′ + (r/s)(u) · u′`, `s(u) ≠ 0`,
`s` squarefree, `deg r < deg s` — the logarithmic part is the sum over the roots of `s`, which
the tool prints as such (`hasElementaryIntegral_rootSum`). `PE.canon` wants the radicand as
`PE.ofPoly s`: the certificate is computed on the `simpRad` reading and checked on the input
tree (`a239Tree`), with the convention `treeOK` of the other displays. A conic shown through
its parametrization gets the tag only when the existing `checkCand` passes on the input tree;
the displays whose radical the reader rewrote (10 of the 11 in the census) stay displays,
because the reading is only guarded numerically (`signGuard`).

### 5. Certificates "of its own"

For an answer of another route the hook tries `a239ExactPE … false` and `a239Nest`
(`Uni.NE.nestQCert`) on the parsed input. The identity printed is proved (`epCert_anti`,
`nestQ_spec`), and the tag says "a certificate of its own": it is not what the deciding route
checked. This is how the gains outside §2–§4 come (116 of 209 in the census). It
is honest as an antiderivative and as a second proof of "elementary"; it says nothing about
the route that decided, and it is the part of this round to drop first if the cost matters:
`RTB_MS239G=0` turns it off.

### 6. Not done, and what each needs

* `akcDecideA` (42), `uRun0` with constants (18), `uDecideEulerK`/`PKK` (31): the decisions go
  through a field `ℚ(α)`; the theorems are existence statements (`ratK`: a rational function
  over a field has an elementary integral). An antiderivative needs the rational integrator
  over `ℚ(α)` as a function with its identity (Hermite and the Rothstein–Trager resultant over
  the number field), then the transport through the substitution of each route. Largest
  remaining block; a round of its own.
* `tDecideT4` (24) and the trigonometric substitution routes (`subTXG`, `tDecideSN`, `trxH`):
  the decision is on the image under `t = tan(a/2)` or `exp(i a)`; an antiderivative of the
  image exists in the tool only when the inner decider prints one. Needs the `…A` shape of
  a232 (`Option (Bool × Option Anti)`) for `tDecideT4` and the transfer lemma of the
  substitution for values, not only for decisions.
* `uDecideNeg`: the identity lives on the twisted curve `w² = −p`; `Anti` needs the constant
  `i`.
* The exact route after `RNG.step`, and proposals with `R ≠ 0` or sums (§2).
* Displays under a reading of the radical (§4): needs the reading proved (`simpRad` as an
  equation of values, with the sign), not guarded.

### 7. Cost

Two clocks: `RTB_MS239` (2000 ms) when the answer is one of the routes of §2–§4,
`RTB_MS239G` (600 ms) for §5. The hook runs only on an answer that is elementary, certified,
and without an antiderivative tag (`a239Gate`, text only), never with `--ref` or `--nocert`.
With 1500 ms for §5, 39 vectors that stay decisions were slower by more than 1 s (the clock
spent without a result); of the 128 certificates of their own found with 1500 ms, 124 are
found with 600 ms and 120 with 300 ms, hence 600. Census of the final binary against the
unmodified one (6542 vectors, 6 at a time): total time 6328 s → 6201 s; 7 vectors slower by
more than 1 s (largest +2.2 s, a conic display whose candidate takes the 2000 ms clock), 54
slower by more than 0.5 s, 47 faster by more than 0.5 s (noise of the machine in both
directions).
