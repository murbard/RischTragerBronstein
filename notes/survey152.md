# Survey a152: what `rtb` decides on main 133e4b9 (2026-12-17)

Binary: the clone `~/src/rtb-a152` at main 133e4b9 (after a135–a148; 4890 vectors), copied as
`survey/rtb-main` before any a152 edit (the a152 routes of part 2 are not in it). Generators,
scripts and raw data: `/media/bigdisk/rtb-scratch/agents/a152/` (`gen/`, `raw/`, `work/`). Runs:
1250 fresh inputs × 4 modes (5000), 820 progress inputs in the default mode, 540 runs of
them in the other modes, 60 + 5 probes; 20 s limit, **one `rtb` at a time at nice 15** on the Mac
mini while three other agents built and benchmarked and, for two hours, beside a152's own four-mode
benchmark (times are inflated, roughly 1.3–2×; two slowdowns checked side by side were load).

## Method

* **Fresh set (1250):** a stratified 40 % of `gen/gen.py 152` (a130's 27-class generator, new seed:
  519 inputs, ids `s…`), half of `gen/gen2.py 1522` (clusters 2–10, 135, ids `cc…`), and all of
  **`gen/gen4.py`** (seed 1524, 596 inputs, ids `f…`) with new families: `inv-mix` (asin … acsch of
  linear arguments beside `exp`, `log`, `sin`, radicals; 40 open + 45 E by construction),
  `trigtower` (trig/hyperbolic functions of `exp`, `log`, roots, trig, atan; 40 + 45 E), `cbase`
  (`aˣ` with `a ∈ {2, 3, 5, 10}`; 30 + 30 E), `offset` (constant offsets in `log`/`exp` arguments:
  `log(3x)` beside `log x`, `exp(x + 2)` beside `exp(x)`; 30 + 35 E), `nest` (`√(x + √q)`,
  `x^{1/3}` beside `x`, roots over roots; 30 + 30 E, plus 15 `nest-lin` and 15 `nest-euler`, E by
  substitution), `curve` (the `… where F(x, y) = 0` syntax: cubic curves, `y² + xy = cubic`,
  genus 1–3; 25 open + 30 E (derivatives of `G(x, y)` on the curve) + 12 N), `tower3` (height-3
  towers; 20 + 30 E), `hypinv` (inverse hyperbolics of `eˣ`, of powers; 20 + 25 E), `classic`
  (25 E, 23 N from the classical families: Ei, Si/Ci, erf, li, elliptic, with offsets and bases).
* **Progress set (820):** a138's inputs unanswered in at least one mode (670, ids `F…`/`A…` + a138's
  id) plus 150 a138 inputs answered in all modes (regression sample), run in the default mode; the
  other modes on the inputs newly answered in the default mode and on a random 40 (`--ref`).
* **Answers checked** against the answer known by construction (731 fresh inputs), against sympy
  `risch_integrate` / `integrate` (`gen/hints.py`, 519 fresh inputs without a known answer), across
  the four modes, and **every antiderivative printed by the default mode on an E answer**
  (`gen/adcheck2.py`: 4 complex points + up to 12 real points); the N answers without a sympy
  decision reviewed by hand (below). `gen/analyze.py`, `gen/modes.py`, `gen/speed.py`,
  `gen/refusals.py`, **`gen/causes.py`** (unanswered inputs clustered by expression features),
  `gen/progcmp.py` (against a138's per-mode statuses, `gen/a138_status.json`).

## Headline

* **No wrong decision, no mode disagreement.** 5000 fresh runs: every answer with a known answer
  is right (731 inputs × 4 modes), 107 inputs agree with sympy's `risch_integrate`; the 2
  "disagreements with a hint" are sympy's `integrate` returning special functions for elementary
  integrands (`eˣ + log(√2 √x + 3)`, `(1 − x)(3 − 3x)^{1/4}/(1 − 3x)`: both obviously elementary,
  `t = √x`, `t⁴ = 3 − 3x`). 1250 inputs in all four modes: **0 inputs with E in one mode and N in
  another**. Progress set: 0 answers lost or changed against a138 (291 runs answered by a138).
* **Printed antiderivatives:** 543 + 201 default-mode antiderivatives checked numerically, all
  right (one known branch difference off the real domain, a138's `x asech(1 − x/2)`); 250 not
  parsed by the checker (mostly no antiderivative printed: trig towers, curves, Lev's `L = log a`
  display for constant bases).
* **Coverage:** fresh 1102 / 1250 decided by the default mode (88 %), 1060 `--ref`, 1082
  `--total`, 1056 `--nocert`; 1105 by some mode. On a130's generator classes (same generator,
  new seed) the default mode decides 88 % (a138: 84 %), `--ref` 86 % (a138: 81 %); biggest gains
  in several radicals (`c8-sevrad` 100 %, `--ref` 50 % → 100 %), `drv-mixed`, `rnd-rad`,
  `rnd-mixed`.
* **Progress:** of a138's 529 inputs unanswered by the default mode, **116 are now decided**
  (75 N, 41 E): several radicals, mixed derivatives, long sums, `1/(√p + √q)` (a146).
  In `--ref`, 181 of 316 a138 inputs left undecided by its `--ref` are now decided
  (`drv-alg` 31, `rnd-rad` 30, `c8-sevrad` 29, `drv-mixed` 24, …); the 116 newly decided inputs
  are decided by `--total` (111 of 113 run) and `--nocert` (110 of 111) too, with the same answers.
* **145 fresh inputs are decided by no mode**; clustered below by cause (the missing reader,
  decider or theorem). The largest: radicals over exp/log towers, inverse trig beside other
  transcendentals, trig of non-polynomial arguments, several radicals / superelliptic radicals of
  high genus.

## 1. Progress: a138's unanswered inputs on main 133e4b9

| mode | runs | a138 undecided in this mode | now decided | a138 decided | lost or changed |
|---|---|---|---|---|---|
| default | 820 | 529 | **116** (75 N, 41 E) | 291 | 0 |
| `--ref` | 316 | 316 | **181** | – | – |
| `--total` | 113 | 113 | 111 | – | – |
| `--nocert` | 111 | 111 | 110 | – | – |

Gained in the default mode, by class: `rnd-rad` 24, `drv-mixed` 15, `drv-alg` 12, `rnd-trig` 11,
`longsum` 11, `c8-sevrad` 10, `rnd-alg` 7, `drv-log` 5, `rnd-trigprod` 5, `drv-trig` 4, `c5-atan` 4,
`drv-explog` 1. The 108 progress inputs run in all four modes have no E/N disagreement (one gap:
`A0238`, not decided by `--nocert`). (`gen/progcmp.py`; the other modes were run only on the
inputs newly decided by the default mode and, in `--ref`, on 40 random others and the first ~100
of the full list, to keep the survey at one process: the full list timed out at 20 s on most
inputs.)

## 2. Fresh inputs, per class, four modes (answered = E or N)

| class | n | known answer | default | `--ref` | `--total` | `--nocert` | any mode |
|---|---|---|---|---|---|---|---|
| c10-conic | 15 | 15 | 15 | 15 | 15 | 15 | 15 |
| c2-explog | 15 | 15 | 15 | 14 | 14 | 14 | 15 |
| c3-onerad | 15 | 8 | 13 | 13 | 13 | 13 | 13 |
| c4-radtower | 15 | 8 | 15 | 15 | 15 | 15 | 15 |
| c5-atan | 15 | 9 | 13 | 13 | 13 | 13 | 13 |
| c6-trignp | 15 | 7 | 14 | 14 | 14 | 14 | 14 |
| c7-sums | 15 | 15 | 15 | 15 | 15 | 15 | 15 |
| c8-sevrad | 15 | 9 | 15 | 15 | 15 | 13 | 15 |
| c9-depconst | 15 | 15 | 15 | 15 | 15 | 15 | 15 |
| cbase | 30 | 0 | 30 | 30 | 30 | 30 | 30 |
| cbase-E | 30 | 30 | 30 | 30 | 30 | 30 | 30 |
| classic | 1 | 0 | 1 | 1 | 1 | 1 | 1 |
| classic-E | 25 | 25 | 25 | 25 | 25 | 24 | 25 |
| classic-N | 23 | 23 | 23 | 23 | 23 | 23 | 23 |
| curve | 25 | 0 | 15 | 15 | 15 | 15 | 15 |
| curve-E | 30 | 30 | 30 | 30 | 30 | 30 | 30 |
| curve-N | 12 | 12 | 12 | 12 | 12 | 12 | 12 |
| drv-alg | 44 | 44 | 43 | 43 | 43 | 43 | 43 |
| drv-explog | 44 | 44 | 43 | 42 | 42 | 42 | 43 |
| drv-log | 16 | 16 | 13 | 13 | 13 | 13 | 13 |
| drv-mixed | 36 | 36 | 33 | 30 | 33 | 30 | 33 |
| drv-trig | 44 | 44 | 31 | 29 | 32 | 29 | 32 |
| hypinv | 20 | 0 | 16 | 15 | 13 | 15 | 16 |
| hypinv-E | 25 | 25 | 18 | 15 | 14 | 15 | 18 |
| inv-mix | 40 | 0 | 30 | 27 | 27 | 27 | 30 |
| inv-mix-E | 45 | 45 | 39 | 35 | 35 | 35 | 40 |
| nest | 30 | 0 | 23 | 23 | 23 | 23 | 23 |
| nest-E | 30 | 30 | 30 | 30 | 30 | 30 | 30 |
| nest-euler | 15 | 15 | 15 | 15 | 15 | 15 | 15 |
| nest-lin | 15 | 15 | 15 | 15 | 15 | 15 | 15 |
| nonel-* | 50 | 50 | 50 | 50 | 50 | 50 | 50 |
| offset | 30 | 0 | 22 | 21 | 22 | 21 | 22 |
| offset-E | 35 | 35 | 35 | 32 | 35 | 32 | 35 |
| rat | 36 | 36 | 36 | 36 | 36 | 36 | 36 |
| rnd-alg | 40 | 0 | 30 | 29 | 29 | 29 | 30 |
| rnd-explog | 40 | 0 | 40 | 40 | 40 | 40 | 40 |
| rnd-mixed | 36 | 0 | 27 | 25 | 25 | 25 | 27 |
| rnd-rad | 36 | 0 | 18 | 18 | 18 | 18 | 18 |
| rnd-radtrans | 25 | 0 | 24 | 24 | 24 | 24 | 24 |
| rnd-trig | 40 | 0 | 25 | 23 | 24 | 23 | 25 |
| rnd-trigprod | 32 | 0 | 31 | 31 | 31 | 31 | 31 |
| tower3 | 20 | 0 | 19 | 19 | 19 | 19 | 19 |
| tower3-E | 30 | 30 | 30 | 30 | 30 | 30 | 30 |
| trigtower | 40 | 0 | 30 | 25 | 28 | 25 | 30 |
| trigtower-E | 45 | 45 | 40 | 30 | 41 | 29 | 41 |
| **all** | 1250 | 731 | 1102 | 1060 | 1082 | 1056 | 1105 |

On a130's generator classes, seed 152 against a138's seed 138 (default and `--ref`; the classes
of `gen.py`/`gen2.py`):

| class | a138 (seed 138) default | a152 (seed 152) default | a138 `--ref` | a152 `--ref` |
|---|---|---|---|---|
| c10-conic | 30/30 (100 %) | 15/15 (100 %) | 30/30 (100 %) | 15/15 (100 %) |
| c2-explog | 28/30 (93 %) | 15/15 (100 %) | 28/30 (93 %) | 14/15 (93 %) |
| c3-onerad | 28/30 (93 %) | 13/15 (87 %) | 28/30 (93 %) | 13/15 (87 %) |
| c4-radtower | 30/30 (100 %) | 15/15 (100 %) | 30/30 (100 %) | 15/15 (100 %) |
| c5-atan | 22/30 (73 %) | 13/15 (87 %) | 22/30 (73 %) | 13/15 (87 %) |
| c6-trignp | 27/30 (90 %) | 14/15 (93 %) | 27/30 (90 %) | 14/15 (93 %) |
| c7-sums | 30/30 (100 %) | 15/15 (100 %) | 30/30 (100 %) | 15/15 (100 %) |
| c8-sevrad | 25/30 (83 %) | 15/15 (100 %) | 15/30 (50 %) | 15/15 (100 %) |
| c9-depconst | 30/30 (100 %) | 15/15 (100 %) | 30/30 (100 %) | 15/15 (100 %) |
| drv-alg | 99/110 (90 %) | 43/44 (98 %) | 93/110 (85 %) | 43/44 (98 %) |
| drv-explog | 109/110 (99 %) | 43/44 (98 %) | 109/110 (99 %) | 42/44 (95 %) |
| drv-log | 33/40 (82 %) | 13/16 (81 %) | 32/40 (80 %) | 13/16 (81 %) |
| drv-mixed | 74/90 (82 %) | 33/36 (92 %) | 59/90 (66 %) | 30/36 (83 %) |
| drv-trig | 84/110 (76 %) | 31/44 (70 %) | 75/110 (68 %) | 29/44 (66 %) |
| nonel-* | 122/123 (99 %) | 50/50 (100 %) | 122/123 (99 %) | 50/50 (100 %) |
| rat | 89/89 (100 %) | 36/36 (100 %) | 89/89 (100 %) | 36/36 (100 %) |
| rnd-alg | 68/100 (68 %) | 30/40 (75 %) | 68/100 (68 %) | 29/40 (72 %) |
| rnd-explog | 97/100 (97 %) | 40/40 (100 %) | 97/100 (97 %) | 40/40 (100 %) |
| rnd-mixed | 55/90 (61 %) | 27/36 (75 %) | 55/90 (61 %) | 25/36 (69 %) |
| rnd-rad | 34/90 (38 %) | 18/36 (50 %) | 32/90 (36 %) | 18/36 (50 %) |
| rnd-radtrans | 61/62 (98 %) | 24/25 (96 %) | 61/62 (98 %) | 24/25 (96 %) |
| rnd-trig | 66/100 (66 %) | 25/40 (62 %) | 58/100 (58 %) | 23/40 (58 %) |
| rnd-trigprod | 70/79 (89 %) | 31/32 (97 %) | 70/79 (89 %) | 31/32 (97 %) |
| **all** | 1311/1563 (84 %) | 574/654 (88 %) | 1260/1563 (81 %) | 562/654 (86 %) |

## 3. Soundness

### Decisions
0 wrong (2924 runs with a known answer, 426 with a sympy Risch decision), 0 mode disagreements
(1250 inputs in all four modes). The N answers on inputs without a known answer and without a sympy
decision (183 in the default mode, and 19 with only a weak `integrate` hint) were reviewed by hand; all agree with a hand argument where one
was found, e.g. `x tan x` (Clausen), `cos(sin x)` (Bessel), `∫ tan(3x² + x − 2)`, `atan(x)³`,
`√x + x(√x + x)^{1/3}` (`t = √x`: `2t^{10/3}(1 + t)^{1/3}`, Chebyshev fails), `acosh(eˣ + 1)`,
`atanh(e^{−x})`, `x asinh(eˣ)` (dilogarithms after `t = eˣ`), `eˣ cosh(log(x + 2))` (Ei),
`x√(eˣ − 2)` (`t = √(eˣ − 2)`: `∫ log(t² + 2)/(t² + 2)` is a dilogarithm), `eˣ/(5ˣ(x + 1))` (Ei).

### Printed antiderivatives (default mode)

| set | E answers with a printed antiderivative checked | ok (complex) | ok (real line) | wrong | not parsed |
|---|---|---|---|---|---|
| fresh (`raw/adc_fresh_default.jsonl`) | 742 | 543 | 522 (+21 without a real point) | 0 | 199 |
| progress (`raw/adc_progress_default.jsonl`) | 253 | 201 + 1 partial | 172 (+30) | 0 | 51 |

The partial one is a138's `x asech(1 − x/2)` (differs at x > 2, where the input is complex). Not
parsed (fresh): 80 E answers without an antiderivative (19 trig towers, 8 curves, 7 `c6-trignp`, 7
`classic-E`, 6 `inv-mix-E`), 32 Lev displays with the constant `L = log a` (`cbase`), 25 searches
abandoned at 4 s, 62 others (substitution displays, `y` left free).

### Mode gaps (not disagreements)
Fresh inputs decided by some modes only (`gen/modes.py`): 25 by default and `--total` only, 19 by
default only (mostly trig towers and inverse functions, where the default chain has more routes),
4 not by `--nocert`, 3 not by `--total`, 1 not by default, 1 by `--ref`/`--nocert` only, 1 by
`--total` only. Most gaps are the time limit: `f269` (E 13.8–17.2 s), `f521 = acosh(x² + 2)/x`
(N 12.8–15.0 s), `f523 = eˣ acsch(x²)` (N 11.8–14.5 s), `s0472` (E 15.9–16.1 s), `f001` (E
16.7 s) are decided at the edge of the 16 s window and missed by the mode that runs out first.
Genuine gaps: **`--nocert`** times out where `--ref` answers fast: `asin(x) acos(x)` (E 0.4 s
`--ref`), `1/(√(2x − 2) + √(−3x² − 3x + 2))` (E 0.2 s `--ref`), `1/(√(1 − x) + √(−3x² − x − 3))`
(E 1.8 s); and `cosh(atan x)/(x² + 1)` is *outside* in `--nocert` only (E 0.2 s elsewhere): the
certificate data these use is absent in `--nocert`, and the total deciders behind them are slow or
missing. `--total`: `sinh(x) acosh(2x)`, `sinh(x) acosh(x + 2)` N in 0.9 s by default, *outside*
after 16 s in `--total`, timeouts in `--ref`/`--nocert`; `s0336` (a mixed derivative) E in 0.6–1.0
s by default/`--total`, a 20 s timeout in `--ref`/`--nocert`.

## 4. Speed (fresh; `raw/speed_fresh.md`, 93 inputs over 5 s in some mode)

| mode | decided | median | 90th percentile | over 5 s | over 10 s |
|---|---|---|---|---|---|
| default | 1102 | 0.12 s | 0.82 s | 12 | 5 |
| `--ref` | 1060 | 0.06 s | 0.26 s | 12 | 7 |
| `--total` | 1082 | 0.15 s | 0.73 s | 10 | 5 |
| `--nocert` | 1056 | 0.07 s | 0.26 s | 13 | 7 |

Most of the 93 slow inputs are refusals that come only after 16–20 s (a138's item 7 persists):
`exp(x) log(x + 2) asin(x)`, `sin(x) asinh(x)/(x² + 1)`, `cos(asinh(x/3))`,
`(2x + 3)^{1/5} √(3x² − 3x − 3)`, `1/(√(x + 1) + √(−2x⁴ − …))`.

## 5. The undecided inputs, by cause

145 fresh inputs decided by no mode (`work/causes_fresh.tsv`) and 413 progress inputs undecided
in every mode run (`work/causes_progress.tsv`), clustered by `gen/causes.py` (expression features;
the assignments of the fresh ones read by hand):

| cluster | fresh | progress | examples | missing |
|---|---|---|---|---|
| **G** radicals over `exp`/`log` towers: several radicals, nested, a radical in an argument | 17 | 101 | `√(√(eˣ + 2) + log(√x + 2) + 3)`, `(√(1 − x) + 1)^{1/3} e^{√(x−2)}`, `x(e^{−2x−1} − 2)^{1/3}`, `log(√(−3x²−3x+2)√(3x³−…) + 2)` | a decider for several radicals over a transcendental tower (the one-radical deciders KE/KX/KR/KY/KZ take one radical; `a133RootText` one radical with the radicand's generators on top); a radical in the argument of `exp` (`e^{√(x−2)}` beside `(√(1−x)+1)^{1/3}`): the base field must contain the radical first |
| **C** inverse trig/hyperbolic beside other transcendentals or radicals | 28 | 49 | `eˣ log(x + 1) acos(x/2)`, `√x eˣ acos(x/3)`, `sin(x) asinh(x)/(x² + 1)`, `tan(x) asinh(x)`, `x sin(x) asinh(2x − 2)`; E: `exp(x) + acosh(2x)/(x² + 1) + 2 atan(x)/(√(2x−1)√(2x+1))` | `atan u = (1/2i) log((1 + iu)/(1 − iu))`, `asinh u = log(u + √(u²+1))` beside towers with `i` (a132's UnifiedAtanLogI unfinished); a145's routes take `asin`/`acos` beside exponentials and trigonometric quotients, not beside a logarithm or a radical as well; 7 of the E inputs are refused by the reading of `√(u − 1)√(u + 1)` (sympy's `acosh′`): `simpRad` does not keep the values (`√(2x−1)√(2x+1) ≠ √(4x²−1)` for `x < −½`) — a sign-tracked reading `√(u−1)√(u+1) = s √(u²−1)` |
| **B** trig/hyperbolic functions of non-polynomial arguments | 27 | 50 | `x tan(eˣ)`, `log(x) sin(e^{eˣ})`, `sinh(e^{−x−1})`, `x tanh(e^{3x−3})`, `cos(√x) sinh(log x)`, `tan(tanh(atan √x))`, `cos(asinh(x/3))` | (1) a rewrite pass: `sinh(log x) = (x − 1/x)/2`, `cosh(√(−x)) = cos(√x)` (refused: "a root of a constant that is not a perfect power"), `sinh(e^{−x−1}) = (exp(e^{−1}e^{−x}) − …)/2` with the constant `e^{−1}` (refused or "no answer at this bound"); (2) `cos(asinh u)`, `tanh(atan x)`: the inverse function as the variable (`x = sinh t`: `∫ cos t cosh t dt`, E); (3) `tan`/`sin` of `exp`, `log`, roots beside other generators: beyond a133 (a138 item 3) |
| **A2** several radicals (products, `1/(√p + √q)`, different indices) | 16 | 76 | `(3x²+3x−3)^{1/3}√(−2x⁴−…)`, `(2x+3)^{1/5}√(3x²−3x−3)`, `1/(√(x+1) + √(−2x⁴−…))`, `(−x−1)^{1/4}√(2x³+x²−3x)/√(−x³−…)` | the compositum curve (`y₁² = p`, `y₂³ = q` as one plane curve) for `decideTotal`, and its speed: these are genus 3–10; a146's genus-2 route covers some `1/(√p + √q)` with `q` quintic |
| **A1** one radical of high genus (superelliptic) | 10 | 67 | `(3x−1)(x²−3x+1)^{1/6}/(2x²−2x)`, `−2/((3x²−2x)(−x⁴−2x³−2)^{1/5})`, `(x+1)(2x⁴−…)^{1/3}/(1−2x)` | speed of the one-radical pipeline at genus ≥ 4 (branch-point fields of degree 4–6, torsion of the residue divisor): all time out at 16–20 s |
| **A3** nested radicals `√(x + √q)`, `q` cubic | 10 | 21 | `√(x + √(2x³ + 3x + 2))`, `x√(x + √(−3x³ − x² + 2))`, `√(x^{1/3} + x)/(x + 3)` | the curve `(y² − x)² = q` (genus 2–3) for `decideTotal`; with `q` quadratic these are now decided (`nest` 23/30) |
| **C/B2** trig of polynomial arguments beside other functions | 9 | 30 | `tan(cos(−2x²+3x+1))`, `tanh(cos(log x)) + cosh(log x)/(sin x + 3)`, `sin(log log x) cos x` | as B; plus sums whose terms are of different kinds (term-wise split, a138 item 1) |
| **D** inverse hyperbolics of `eˣ` or of powers | 8 | – | `x acsch(eˣ)`, `acsch(eˣ)/x`, `x asech(e^{−x})`; E: `1/(x√(1 − e^{−2x})) − asech(e^{−x})/x²` | a reading `√(1 + e^{−2x}) = √(e^{2x} + 1)/eˣ` (refused: "a radical inside exp, log or another radical"; `acsch u = log(1/u + √(1/u² + 1))`) |
| **E** constant offsets | 8 | – | `log(3x)/(log x + 1)`, `log(4x²)/(x(log x + 2))`, `(log(2x) − log x)e^{x²}`, `√(eˣ + e^{x/2+1})`, `√(eˣ + e^{2−x})` | the reading `log(c x^k) = log c + k log x` with `log c` a transcendental constant (now a theorem: `RTB.Schanuel`; FrontSemLog reads it only in some positions) and `exp(a x + c) = e^c exp(a x)` under a radical (a129/a144 read offsets elsewhere) |
| **F2** plane curves: `y³ = cubic`, `y² + xy = cubic` | 5 | – | `y/(y + x) where y³ = −3x³ + 2x² − x + 3`, `1/((x+2)(y+1)) where xy + y² = −3x³ − …` | the general-curve pipeline's speed on plane cubics with a non-trivial integrand (20 s timeouts in all modes; the E inputs on the same curves pass) |
| **F1** `where` with `exp`/`log` beside `y` | 5 | – | `y log(x)/(y + x) where y³ = …`, `y eˣ/(y + 1) where y² = …` | the curve reader accepts only `R(x, y)` ("the integrand must be a rational function of x and y"): a mixed front end (curve + tower) |
| **H** exp/log towers without radicals | 2 | 19 | `(… log(exp(−3x − 2)) …)`, a derivative with `log(2x − 1)` beside `log x` | `log(exp(u)) = u` and dependent logarithms with offsets (as E) |

(The `--ref`/`--nocert` refusals of the progress set are dominated by the same A clusters: of a138's
algebraic inputs, the reference deciders time out or answer *outside* where the default mode's
curve front end decides.)

**Survey cluster 8** (a146's 60 remaining inputs, `--ref` on the a152 binary, `work/c8_ref.out`):
0378, 0442, 0464 are decided by a152's new routes (part 2: the nonzero tests from the algebraic
independence of `x`, `log`, `exp`), 1222 is already decided on main 133e4b9 (N, an earlier merge);
40 → 43 of 99. The other 56: 40 *outside*, 16 timeouts (radicals over towers, cluster G; several
radicals, A2).

## 6. What remains, ranked (commonness × feasibility)

1. **Rewrite pass for trig/hyperbolic of logs and of imaginary roots** (cluster B (1), cheap):
   `sinh(log x)`, `cosh(log(x + 2))`, `cosh(√(−x)) = cos √x`, `sin(i u)`. Several fresh inputs and many
   generated derivatives contain them.
2. **Constant offsets** (cluster E, cheap–medium, the constant is a theorem now): `log(c x^k)`
   beside `log x`, `exp(ax + c)` under radicals; `exp(c eˣ)` with `c = e^{−1}`.
3. **Sign-tracked product of radicals** `√(u − 1)√(u + 1) = s√(u² − 1)` (sympy's `acosh′`; 7 fresh E
   inputs refused by the reading; medium).
4. **Inverse functions as the variable** (`x = sinh t`, `x = tan t`) for `cos(asinh u)`,
   `tanh(atan x)`, `acsch(eˣ)` (D): medium.
5. **atan/asinh beside other transcendentals through `log` with `i`** (cluster C, a138 item 4):
   hard, the largest open class of the new families.
6. **Several radicals over towers** (G) and **compositum curves** (A2, A3) for `decideTotal`, with
   the pipeline's speed at genus ≥ 3 (A1, F2): hard; the most common class of random inputs.
7. **Refusal cost** (93 inputs over 5 s, most refused only after 16–20 s): a shape test before the
   expensive routes.
8. **Mixed curves** (`where` with `exp`/`log`, F1): a front end over the curve's function field.

## Files (all under `/media/bigdisk/rtb-scratch/agents/a152/`)

* `gen/`: `gen.py`, `gen2.py` (a130/a138), **`gen4.py`** (new families, seed 1524), `run.py`,
  `hints.py`, `classify.py`/`analyze.py`/`speed.py`/`adcheck2.py` (a138), **`modes.py`**,
  **`refusals.py`**, **`causes.py`**, **`progcmp.py`**, **`pickvec152.py`**, `chain1.sh`,
  `chain3.sh`; inputs `fresh_in.txt`, `progress_in.txt`, `progress_*_in2.txt`.
* `raw/`: `fresh.jsonl` (5000 runs), `progress.jsonl`, `hints_fresh.jsonl`, `adc_fresh_default.jsonl`,
  `adc_progress_default.jsonl`, `table_fresh.md` (per class, per mode, per check), `fresh_compact.md`,
  `speed_fresh.md`.
* `work/causes_fresh.tsv`, `work/causes_progress.tsv`, `work/c8_ref.out`, `work/unans_fresh.txt`.
* `out/a152-checks.tsv` (108 fresh inputs decided in all four modes within 4 s, not in
  `tests/integrals.txt`, each with an independent check: sympy `risch_integrate`, the printed
  antiderivative differentiated, construction) and `out/a152-survey-vectors.txt` (the same as
  `E | …`/`N | …` lines).
