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
