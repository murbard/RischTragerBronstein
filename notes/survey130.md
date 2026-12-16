# Survey a130: what `rtb` decides after seven rounds of merges (2026-12-16)

Binary: the clone `~/src/rtb-a130` = main 861cdc9 (after a109–a127; 3542 vectors), unchanged (no code edits).
Generator and data: `/media/bigdisk/rtb-scratch/agents/a130/` (`gen/` scripts, `raw/` inputs and raw outputs).

## Method

* `gen/gen.py` (plain Python + sympy, **seed 130**) re-creates a120's 25 generated classes from the
  description in `notes/survey120.md` (same shapes, sizes and answer-by-construction methods; the a120
  generator itself was wiped with /tmp, so this is a re-implementation — see the caveat below):
  `rat`, `drv-*` (sympy derivatives, half through `together`: answer E), `nonel-*` (classical families,
  a third plus a random derivative: answer N), `rnd-*` (answer unknown). `book` (112 textbook exercises
  reproduced from memory, 90 E + 22 N, all also checked by sympy), `syntax` (66 typed variants), and the
  new families `new-param` (7), `new-hyp` (38), `new-abs` (9), `new-large` (30), `new-nested` (24): 1579 inputs.
* `gen/gen2.py` (seed 1302): 30 fresh inputs for each of a120's ranked clusters 2–10 (270), E by
  construction (derivatives), N by construction where an argument exists, otherwise unknown.
* `raw/a120ex_in.txt`: the 40 literal reproducers named in survey120.md (clusters 2–10), and
  `raw/probes_in.txt`: 25 soundness probes (hidden constants and identities: `acos x + asin x`,
  `atan x + atan(1/x)`, `log 6 − log 2 − log 3`, `√2√3 − √6`, `exp(x)² − exp(2x)`, branch cases).
* Runner `gen/run.py` on the Mac: every input in the four modes (default, `--ref`, `--total`,
  `--nocert`), 20 s limit, 3 at a time; raw outputs `raw/raw1.jsonl` (survey, default+ref),
  `raw2.jsonl` (survey+clusters, total+nocert), `raw3.jsonl` (clusters, default+ref), `raw4.jsonl`
  (reproducers + probes, four modes): 7716 runs.
* sympy hints `gen/hints.py` (`risch_integrate` first = an independent decision on its class;
  otherwise `integrate` + numeric derivative check = **unverified** hint): `raw/hints_all.jsonl`.
* **Antiderivative check** `gen/adcheck.py`: every antiderivative printed by the default mode on an
  E answer is rebuilt from the text (tower definitions `t0 := …`, `where D1 = …`, `with u = …, y^n = …`,
  substitutions, sums over roots `sum over the roots a of P of R * log(S)` evaluated with the numeric
  roots of `P`) and differentiated numerically (mpmath, 30 digits) at 4 complex points against the input
  (`raw/adc1.jsonl`, `raw/adc3.jsonl`).
* Analysis `gen/classify.py`, `gen/analyze.py` → `raw/table_all.md` (four modes), `raw/table1.md`,
  `raw/table3.md`; `gen/compare.py` → `raw/compare.md`.

## Headline

* **No wrong decision, no mode disagreement.** 1849 inputs × 4 modes + 65 × 4: 0 wrong answers on the
  1189 inputs with a known answer (construction / classical families / textbook), 0 against the 111 sympy
  `risch_integrate` decisions; 1483 inputs are answered by all four modes and **the four modes never
  disagree**. The 3 "disagreements with a hint" are sympy's (`log(√(3x−3)+3) + log x`,
  `eˣ + log(√x+1) + log(√(x−3)+2)`, `x ∛(4−2x) log(−2x−3) + log(√x+2)`: linear radicands, elementary,
  sympy returned `meijerg` forms). The 25 probes: no wrong answer (hidden-constant identities are
  either decided correctly — `x(acos x+asin x)²`, `exp(acos x + asin x)`, `(atan x+atan(1/x))/(1+x²)`,
  `(2ˣ3ˣ−6ˣ)/x`, `(sin²+cos²−1)e^{x²}` — or refused: `(acos x+asin x)e^{x²}`, `(log 6−log 2−log 3)e^{x²}`).
* **One wrong printed antiderivative family (finding 1, glue)**: every antiderivative containing
  `acos` is wrong where the argument of `acos` is negative. Decisions are not affected.
* Of the default-mode antiderivatives, 893 parsed and differentiated at complex points: 890 agree, 2
  disagree (both `acos`, finding 1), 1 mismatch was my own mis-parse of `sin x cos x`. The other 4
  `acos` antiderivatives agree at those points but are wrong on the real interval where the argument
  of `acos` is negative (finding 1, checked with sympy on real points). 76 E answers print no
  antiderivative (decision only), ~40 printed forms were not parsed (listed in `raw/adc1.jsonl`);
  spot checks of those by hand found no error.
* Speed: answered inputs, default mode: median 0.10 s, 90 % under 1.05 s, 11 over 5 s, none over 10 s.

## The table (classes × outcomes), survey inputs (1579)

"correct": the answer known by construction; "agrees (sympy Risch)": with `risch_integrate`;
"agrees (sympy hint)": with `integrate` (unverified); "refused": `unsupported…` / outside the class;
"no answer in time": the mode's own 16 s limit; "timeout 20s": killed.


**mode `default`**

| class | n | correct | agrees(sympy Risch) | agrees(sympy hint) | answered, unchecked | WRONG | disagrees w/ hint | refused | no answer at bound | no answer in time | timeout 20s | parse error |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| book | 112 | 112 |  |  |  |  |  |  |  |  |  |  |
| drv-alg | 110 | 102 |  |  |  |  |  | 6 |  | 2 |  |  |
| drv-explog | 110 | 107 |  |  |  |  |  |  | 2 | 1 |  |  |
| drv-log | 40 | 33 |  |  |  |  |  | 1 | 1 | 5 |  |  |
| drv-mixed | 90 | 70 |  |  |  |  |  | 14 |  | 6 |  |  |
| drv-trig | 110 | 84 |  |  |  |  |  | 24 |  | 2 |  |  |
| new-abs | 9 |  |  |  |  |  |  |  |  |  |  | 9 |
| new-hyp | 38 | 35 |  |  |  |  |  |  |  |  |  | 3 |
| new-large | 30 | 29 |  |  |  |  |  |  |  | 1 |  |  |
| new-nested | 24 | 22 |  |  |  |  |  | 2 |  |  |  |  |
| new-param | 7 |  |  |  |  |  |  |  |  |  |  | 7 |
| nonel-Ei | 22 | 22 |  |  |  |  |  |  |  |  |  |  |
| nonel-Si | 13 | 13 |  |  |  |  |  |  |  |  |  |  |
| nonel-dilog | 7 | 7 |  |  |  |  |  |  |  |  |  |  |
| nonel-ellip | 26 | 26 |  |  |  |  |  |  |  |  |  |  |
| nonel-erf-shape | 8 | 8 |  |  |  |  |  |  |  |  |  |  |
| nonel-exp-poly | 14 | 13 |  |  |  |  |  | 1 |  |  |  |  |
| nonel-fresnel | 10 | 10 |  |  |  |  |  |  |  |  |  |  |
| nonel-li | 9 | 9 |  |  |  |  |  |  |  |  |  |  |
| nonel-nested | 6 | 6 |  |  |  |  |  |  |  |  |  |  |
| nonel-root | 8 | 8 |  |  |  |  |  |  |  |  |  |  |
| rat | 89 | 89 |  |  |  |  |  |  |  |  |  |  |
| rnd-alg | 100 |  | 8 | 23 | 39 |  |  | 13 |  | 17 |  |  |
| rnd-explog | 100 |  | 93 |  | 2 |  |  |  | 5 |  |  |  |
| rnd-mixed | 90 |  | 8 | 19 | 34 |  | 3 | 18 | 5 | 3 |  |  |
| rnd-rad | 90 |  |  | 3 | 31 |  |  | 15 |  | 41 |  |  |
| rnd-radtrans | 62 |  | 2 | 8 | 48 |  |  |  |  | 4 |  |  |
| rnd-trig | 100 |  |  | 33 | 26 |  |  | 38 | 3 |  |  |  |
| rnd-trigprod | 79 |  |  | 23 | 49 |  |  | 7 |  |  |  |  |
| syntax | 66 | 65 |  |  |  |  |  |  |  |  |  | 1 |
| **all** | 1579 | 870 | 111 | 109 | 229 |  | 3 | 139 | 16 | 82 |  | 20 |

**mode `ref`**

| class | n | correct | agrees(sympy Risch) | agrees(sympy hint) | answered, unchecked | WRONG | disagrees w/ hint | refused | no answer at bound | no answer in time | timeout 20s | parse error |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| book | 112 | 112 |  |  |  |  |  |  |  |  |  |  |
| drv-alg | 110 | 86 |  |  |  |  |  | 23 |  |  | 1 |  |
| drv-explog | 110 | 108 |  |  |  |  |  | 2 |  |  |  |  |
| drv-log | 40 | 32 |  |  |  |  |  | 6 |  |  | 2 |  |
| drv-mixed | 90 | 62 |  |  |  |  |  | 20 |  |  | 8 |  |
| drv-trig | 110 | 76 |  |  |  |  |  | 27 |  |  | 7 |  |
| new-abs | 9 |  |  |  |  |  |  |  |  |  |  | 9 |
| new-hyp | 38 | 35 |  |  |  |  |  |  |  |  |  | 3 |
| new-large | 30 | 30 |  |  |  |  |  |  |  |  |  |  |
| new-nested | 24 | 21 |  |  |  |  |  | 3 |  |  |  |  |
| new-param | 7 |  |  |  |  |  |  |  |  |  |  | 7 |
| nonel-Ei | 22 | 22 |  |  |  |  |  |  |  |  |  |  |
| nonel-Si | 13 | 13 |  |  |  |  |  |  |  |  |  |  |
| nonel-dilog | 7 | 7 |  |  |  |  |  |  |  |  |  |  |
| nonel-ellip | 26 | 26 |  |  |  |  |  |  |  |  |  |  |
| nonel-erf-shape | 8 | 8 |  |  |  |  |  |  |  |  |  |  |
| nonel-exp-poly | 14 | 13 |  |  |  |  |  | 1 |  |  |  |  |
| nonel-fresnel | 10 | 10 |  |  |  |  |  |  |  |  |  |  |
| nonel-li | 9 | 9 |  |  |  |  |  |  |  |  |  |  |
| nonel-nested | 6 | 6 |  |  |  |  |  |  |  |  |  |  |
| nonel-root | 8 | 8 |  |  |  |  |  |  |  |  |  |  |
| rat | 89 | 89 |  |  |  |  |  |  |  |  |  |  |
| rnd-alg | 100 |  | 8 | 23 | 37 |  |  | 16 |  |  | 16 |  |
| rnd-explog | 100 |  | 93 |  | 2 |  |  | 5 |  |  |  |  |
| rnd-mixed | 90 |  | 8 | 19 | 31 |  | 2 | 26 |  |  | 4 |  |
| rnd-rad | 90 |  |  | 3 | 27 |  |  | 19 |  |  | 41 |  |
| rnd-radtrans | 62 |  | 2 | 8 | 48 |  |  |  |  |  | 4 |  |
| rnd-trig | 100 |  |  | 32 | 21 |  |  | 42 |  |  | 5 |  |
| rnd-trigprod | 79 |  |  | 23 | 49 |  |  | 6 |  |  | 1 |  |
| syntax | 66 | 65 |  |  |  |  |  |  |  |  |  | 1 |
| **all** | 1579 | 838 | 111 | 108 | 215 |  | 2 | 196 |  |  | 89 | 20 |


Four modes, all 1579 survey inputs: default E 885 + N 437 = 1322 answered (84 %); `--total` 1311;
`--ref` 1274; `--nocert` 1264. Full four-mode tables: `raw/table_all.md`.

## Comparison with a120, class by class (answered = E or N)

| class | a120 n | a120 default | a130 n | a130 default | a120 `--ref` | a130 `--ref` |
|---|---|---|---|---|---|---|
| book | 97 | 97/97 (100 %) | 112 | 112/112 (100 %) | 96/97 (99 %) | 112/112 (100 %) |
| drv-alg | 110 | 102/110 (93 %) | 110 | 102/110 (93 %) | 91/110 (83 %) | 86/110 (78 %) |
| drv-explog | 110 | 103/110 (94 %) | 110 | 107/110 (97 %) | 95/110 (86 %) | 108/110 (98 %) |
| drv-log | 40 | 31/40 (78 %) | 40 | 33/40 (82 %) | 25/40 (62 %) | 32/40 (80 %) |
| drv-mixed | 90 | 76/90 (84 %) | 90 | 70/90 (78 %) | 67/90 (74 %) | 62/90 (69 %) |
| drv-trig | 110 | 92/110 (84 %) | 110 | 84/110 (76 %) | 82/110 (75 %) | 76/110 (69 %) |
| new-abs | – | – | 9 | 0/9 (0 %) | – | 0/9 (0 %) |
| new-hyp | – | – | 38 | 35/38 (92 %) | – | 35/38 (92 %) |
| new-large | – | – | 30 | 29/30 (97 %) | – | 30/30 (100 %) |
| new-nested | – | – | 24 | 22/24 (92 %) | – | 21/24 (88 %) |
| new-param | – | – | 7 | 0/7 (0 %) | – | 0/7 (0 %) |
| nonel-* | 123 | 115/123 (93 %) | 123 | 122/123 (99 %) | 115/123 (93 %) | 122/123 (99 %) |
| rat | 89 | 89/89 (100 %) | 89 | 89/89 (100 %) | 89/89 (100 %) | 89/89 (100 %) |
| rnd-alg | 100 | 68/100 (68 %) | 100 | 70/100 (70 %) | 66/100 (66 %) | 68/100 (68 %) |
| rnd-explog | 100 | 96/100 (96 %) | 100 | 95/100 (95 %) | 96/100 (96 %) | 95/100 (95 %) |
| rnd-mixed | 90 | 61/90 (68 %) | 90 | 64/90 (71 %) | 55/90 (61 %) | 60/90 (67 %) |
| rnd-rad | 90 | 38/90 (42 %) | 90 | 34/90 (38 %) | 36/90 (40 %) | 30/90 (33 %) |
| rnd-radtrans | 62 | 54/62 (87 %) | 62 | 58/62 (94 %) | 53/62 (85 %) | 58/62 (94 %) |
| rnd-trig | 100 | 73/100 (73 %) | 100 | 59/100 (59 %) | 66/100 (66 %) | 53/100 (53 %) |
| rnd-trigprod | 79 | 63/79 (80 %) | 79 | 72/79 (91 %) | 59/79 (75 %) | 72/79 (91 %) |
| syntax | 56 | 52/56 (93 %) | 66 | 65/66 (98 %) | 52/56 (93 %) | 65/66 (98 %) |
| **27 classes (without syntax, new-*)** | 1390 | 1158/1390 (83 %) | 1405 | 1171/1405 (83 %) | 1091/1390 (78 %) | 1123/1405 (80 %) |

**Caveat.** The generator is a re-implementation from the a120 notes, not a120's code: the grammar
details differ (mine puts `asinh`/`tanh`/`tan` of `exp`/`log`/`√x` arguments and products of two
trigonometric levels into `drv-trig`/`rnd-trig` more often, and two radicals into `drv-mixed`), so
per-class rates are comparable only roughly. The fair progress measure is the next two sections
(a120's own reproducers, and fresh cluster inputs). Overall: 83 % → 83 % (default) and 78 % → 80 %
(`--ref`) on the generated classes; clear gains in `drv-explog` (94 → 97 %, `--ref` 86 → 98 %),
`drv-log`, `nonel-*` (93 → 99 %), `rnd-radtrans` (87 → 94 %), `rnd-trigprod` (80 → 91 %), `book`;
apparent losses in `drv-trig`/`rnd-trig` and `rnd-rad` come from the harder grammar (refusal
reasons: "trigonometric functions of these arguments" 48, "several different radicals" 72).

## a120's reproducers, re-run (40 inputs, all unanswered by a120's binary)

| a120 cluster | inputs | decided now (all four modes) | still open |
|---|---|---|---|
| 2 exp/log towers (Hermite blow-up) | 4 | 3 (0.1–0.4 s; were > 40 s) | `d/dx[e^{−3x/(3x−2)}/(eˣ+log x+1)]` (16 s) |
| 3 one radical, random coefficients | 8 | 7 (`√(−2x⁴+2x+3)` 0.5 s, was > 300 s; `∛(2x³+x+1)` 5 s, was > 300 s) | `√(−3x²+x+2)√(−x²+3x+2)` (default times out, `--nocert` answers N in 7 s) |
| 4 radicals over a tower | 6 | 4 (`√(eˣ+2) log(x+2)`, `x∛(eˣ+3) log x`, …: N) | `√(e^{2−2x}−3)eˣ`, `e^{2x−1}/∛(e^{1−2x}+3)` (dependent exponentials) |
| 5 atan/asin beside other transcendentals | 3 | 0 | `atan(eˣ)/√x`, `x^{1/4} atan(log x)`, `e^{−√x} asin x` |
| 6 trig of non-polynomial arguments | 4 | 3 (`cos x tan √x`: N, `cos(e^{eˣ})`: N, the sum) | `√x tan(log x)` |
| 7 sums across classes | 3 | 3 (all N) | – |
| 8 several radicals | 2 | 0 | `√(2x²−3x) ∛(x³+3x+3)`, `√(x+√(−x³+x²−3x−2))` |
| 9 dependent exponentials, constants | 4 | 0 | all four |
| 10 conic without rational point under log | 6 | 0 | all six (timeouts) |
| **total** | **40** | **20** | |

## Fresh inputs for clusters 2–10 (270, `gen/gen2.py`), default mode

| cluster | n | decided | correct (known) | open |
|---|---|---|---|---|
| 2 exp/log towers of height 2 (derivatives) | 30 | 29 (97 %) | 29/30 | 1 (time) |
| 3 one radical, degree 3–6 | 30 | 26 (87 %) | 18/18 | 4 (time: `∛(quartic…sextic)/linear`) |
| 4 radicals over a tower | 30 | 28 (93 %) | 18/18 | 2 (bound: `√(x+e^{−3x−1})eˣ`, `∛(x+e^{−2x−3}) log x`) |
| 5 atan/asin of transcendental arguments | 30 | 26 (87 %) | 19/19 | 4 refused |
| 6 trig of non-polynomial arguments | 30 | 26 (87 %) | 17/17 | 4 refused |
| 7 sums with one non-elementary term | 30 | 29 (97 %) | 29/30 | `eˣ sin x + e^{sin x}` refused |
| 8 several radicals | 30 | 21 (70 %) | 17/19 | 9 (refused / time) |
| 9 dependent exponentials, `√2` factors | 30 | 30 (100 %) | 30/30 | – |
| 10 log of a conic | 30 | 20 (67 %) | 20/30 | **all 10 without a rational point** (time) |

(`--ref`: the same except cluster 8, 11/30, and timeouts instead of "no answer in time".) Cluster
10 split: 20/20 conics with a rational point decided (0.1–2 s), 0/10 without one. Cluster 9's fresh
inputs are easier than a120's reproducers (my construction keeps exponents independent over ℚ up
to the `exp(k b)` reading); the reproducers with exponents dependent up to constants (`e³`, `e^{3/2}`)
are all still open.

## Findings

### 1. (top finding, glue) `acos` is read as `atan(√(1−z²)/z)`: printed antiderivatives wrong for z < 0

`CLI/Parse.lean` line 420 reads `acos(z)` as `atan(√(1 − z²)/z)`. That function equals `acos z` only for
`0 < z ≤ 1`; for `−1 ≤ z < 0` it equals `acos z − π` (and it has a pole at `z = 0`). The comment calls
these readings "primitives with the right derivative", which is true, and the **decision is not
affected** (the shift `t ↦ t − π` is a differential automorphism of `K(t)` over `K`, so `f(t)` and
`f(t − π)` are elementary together; and in the `Realizes` semantics a primitive node is any solution).
But the antiderivative printed with `t = atan(root(1 − z²)/z)` is an antiderivative of the *read*
integrand only, and it is the wrong function wherever `z < 0`:

```
$ rtb 'acos(x)'
  integrand = atan(root((1 + -x*x), 2)*1/(x))
  elementary; antiderivative, with y^2 = 1 - x^2, t = atan(root((1 + x*x*-1), 2)*1/(x)):
    (1 + x)*t + (-1)*t^1 + (-1)*y
  [certified antiderivative: Lev.spec]
```
d/dx of `x·atan(√(1−x²)/x) − √(1−x²)` minus `acos x` = **−π at x = −0.5** (0 at x = 0.5) (sympy).
Same for `acos(x)²` (−3.29 at −0.5), `(x²+1) acos(1−2x)` (−5.15 at x = 0.8), `(x²+1) acos(−3x−1)²`,
`x acos x`, `(x²+1)acos(x/2)²` …: every printed antiderivative with `acos` (5 survey inputs: `(x²+1)acos(x/2)`,
`(x²+1)acos(−3x−1)²`, `acos x`, `(x²+1)acos(x/2)²`, `(x²+1)acos(1−2x)`, plus the textbook `acos x`). All four modes read the same way (`--ref`/`--nocert` print no
antiderivative). Fix options (not made: no wrong *decision*; it changes the reading under 75+
specialised arcsine routes tuned to `atan(y/x)` and needs the four benchmarks):
(a) read `acos(z)` as `2·atan(√(1 − z²)/(1 + z))` (= `acos z` on all of `(−1, 1]`, half-angle formula;
same conic `y² = 1 − z²`, same shape of argument `y/(linear)`); or (b) keep the reading and print
`t = acos(z)` (valid: `F` satisfies `F′ = f(t)` formally for any `t` with `t′ = −z′/√(1−z²)`).
`asin` (`atan(z/√(1−z²))`), `acot` (`atan(1/z)`, sympy's convention), `atanh`, `asinh` are correct on
their whole real domain; `acosh` for `z ≥ 1`. Similarly (minor, the usual CAS convention) `√(x²q)`
is read as `x√q` (the printed antiderivative is the one for `x > 0`).

### 2. No other wrong answer, no disagreement

See the headline. Also: `--ref`, `--total`, `--nocert` on 1849 + 65 inputs agree with the default
whenever they answer. `(log(x²) − 2 log x) e^{x²}` is answered E in all modes (the reading
`log(x²) = 2 log x`, right on `x > 0`); `(∛(x³) − x) e^{x²}` E (default) / outside (others).

### 3. New families

* **Parameters** (`a*x`, `exp(a*x)`, `1/(x^2+a^2)`, `x^n`, `sin(k*x)`, `exp(-a*x^2)`, `1/(a+b*x)`): all
  parse errors: `parse error: unknown name 'a' (known: x, e, exp, log, …)`. The message is clear but
  does not say that symbolic parameters are unsupported (suggest: "symbolic constants are not
  supported; substitute a number, e.g. a = 2"). Deciding with a parameter would need a decision
  uniform in the parameter (`exp(a x²)`: N for a ≠ 0) — a separate project.
* **Hyperbolic functions and inverses**: 35/38 decided, all correct, all < 0.1 s (`sech`, `csch`,
  `coth`, powers, `x acosh x`, `x atanh x`, `asinh²`, `tanh(x)/x` N, `x/sinh x` N, `exp(cosh x)` N).
  **`acoth`, `asech`, `acsch` are unknown names** (parse error) — glue: `acoth z = atanh(1/z)`,
  `asech z = acosh(1/z)`, `acsch z = asinh(1/z)` in `CLI/Parse.lean` next to line 416 (with `arcoth`,
  `arsech`, `arcsch` aliases).
* **`abs`, `|x|`, `ln|x|`, `sign`, `floor`, `max`, `Heaviside`, piecewise**: all parse errors
  (`unknown name 'abs'`, `unexpected character '|'`). `ln|x|` is the most common of them (it is the
  textbook way to write `∫ 1/x`); reading `log|u|` as `log u` (same derivative) would be sound for
  the decision and the antiderivative. `abs(x)` itself is not a differential-field operation (on each interval it is `±x`, so the
  answer is piecewise, `∫|x| = x|x|/2`); a message saying so would help.
* **Large coefficients, degree 20**: 29/30 in default (all in `--ref`), fast (≤ 0.4 s) except
  `x^10 cos(10⁶ x)` (4 s) and **`log(x^20 + 10⁶)`: no answer in 16 s** (default; `--ref` answers E):
  integrating `log p` by parts leaves `x p′/p` with an irreducible degree-20 denominator — the
  Rothstein–Trager resultant with 10⁶-size coefficients is slow in the default route.
* **Deep nesting (depth 4–6)**: 22/24 (default), all correct, ≤ 1.1 s (`exp⁵` chain-rule products,
  `1/(x log x log log x log log log x log⁴ x)`, `√(1+√(1+√x))`-type, `tan(e^{eˣ})e^{eˣ}eˣ`). Refused:
  `sin(sin(sin x))` and `exp(sin(eˣ))` ("unsupported: trigonometric functions of these arguments"; both N).
* **Textbook** (`book`, 112): 112/112 correct in all four modes.

### 4. Usability

* Parse errors on reasonable syntax (beyond the above): `ln|x|`; otherwise all 66 `syntax` variants
  parse (a120's widening holds: `sin x cos x`, `sin^2 x`, `sec^2(x)`, `Exp[x]`, `x e^x`, `1.5x^2`, `x^-2`).
* Refusal messages are mostly informative; the least helpful: "unsupported: trigonometric functions
  of these arguments" (48 inputs; does not say which argument), "this tower of two generators is not
  one of the decided shapes", "no answer at this bound" (18; gives no hint that `--no-limit` does not
  help), "a root of a constant that is not a perfect power in Q" for `exp(√(−x))`.
* Printed antiderivatives: correct (888/890 checked) but sometimes hard to read: degree-1 "sums over
  the roots" with `x`-dependent roots (`∫(1+x)eˣ/(xeˣ+1)` prints `sum over the roots a of 1/x + t0 (as a
  polynomial in t0) of 1 * log(1 - a/t0)` + `sum over the roots a of 1*x of log(x - a)` for
  `log(xeˣ+1)`); `cos(1x)`, `cos(0x)` terms; `D2 = (1 + tan(u/2)*(0 + tan(u/2)*((-1) + …)))` for
  `cos u`; coefficients like `8796093022208/4782969` after a nested-radical substitution; and 76 E
  answers print no antiderivative (trig with non-polynomial arguments, term-wise sums, `rexDecide`).

## What remains, ranked (commonness × feasibility)

1. **Fix finding 1** (cheap, glue): `acos` reading or display (above). Common (`acos` is in every
   exercise list).
2. **`log` of a conic without a rational point** (cluster 10, unchanged since a120: 0/16): `log(x+√(3x²+3x+2))`,
   `log(√(−3x²−2))`, `log(1+√(2x²+3))`, `x log(√(3x²+2x+2))`, `log(−x+√(−3x²−2x−2)−2)`. Needs: the
   reading `log(ⁿ√p) = (1/n) log p` (exact for the principal branch: `√p = exp(½ Log p)`) disposes of
   `log(√q)` at once; the rest needs `UnifiedEuler` with the constant node `√a` (`w = √a x + y`) and
   `uDecide0`, as a120 proposed. Cheap–medium.
3. **Several radicals** (cluster 8, 72 refusals "several different radicals" + 41 `rnd-rad` timeouts):
   `√(2x²−3x)∛(x³+3x+3)`, `1/(√(2x+1)+√(−3x³+x))`, `(2√x+√3)/(4√x√(√3√x+x))`, `√(x+√(−x³+x²−3x−2))`,
   `√(−2x²+x+2)∛(−2x³+x²−2)`. Needs: Trager on the compositum (primitive element + integral basis),
   or for `1/(√p+√q)` the rationalisation `(√p−√q)/(p−q)` then term-wise. Low–medium.
4. **Trig of non-polynomial arguments** (48 refusals; cluster 6 87 % on fresh inputs):
   `√x tan(log x)`, `x cos(e^{eˣ})`, `eˣ tan(log x)`, `eˣ cos(x/(x+1))`, `sin(sin(sin x))`. Needs the
   tower `ℚ(i)(x)(…)(exp(i u))` for a non-polynomial `u` with the independence check. Medium.
5. **atan/asin beside other transcendentals** (13 refusals; a120 reproducers 0/3): `atan(eˣ)/√x`,
   `log x · atan(eˣ)`, `eˣ atan(log x)`, `cosh(x−1) atan(x/2)`, `sinh(2x+1) asin x`. Needs
   `atan u = (1/2i) log((1+iu)/(1−iu))` over the tower with `i` (a120's plan). Medium.
6. **Random one-radical integrands with a rational coefficient and a pole** (cluster 3 leftovers,
   `rnd-rad`/`rnd-alg` time): `(x−1)∛(−x⁵−…)/(2x)`, `3∛(x⁴+2x³+x²+x)/(−3x−2)`,
   `(2−x)⁴√(3x⁴+2x³−x²+2x−1)/(3x−1)`, `(2x⁴+2x³+3x−2)^{1/3} log 2x`, `log(x+1)/∛(−3x³−x²−2x+1)`. Time
   (16 s). The pure `ⁿ√p` case was fixed since a120 (0.5–5 s); poles at finite places still go
   through the slow branch-point field. Medium.
7. **Dependent exponentials up to constants** (cluster 9 reproducers 0/4, `rnd-explog` "no answer at
   this bound" 5): `e^{2x+3}(−2x−1)/(xe^{−3}+2)`, `−3eˣe^{−3x−2}/(eˣ+3)`,
   `(x−1)e^{−x}/((3x−2)e^{1−3x}+2)`, `eˣe^{x²−3x+1}e^{−e^{x²−2x}}`, `√(e^{2−2x}−3)eˣ`. Needs the
   `FrontSem` semantics (README missing lemma 3). Medium.
8. **Radicals over towers at the bound** (cluster 4, 2/30 left; `rnd-mixed` 5): `√(x+e^{−3x−1})eˣ`,
   `∛(x+e^{−2x−3}) log x`, `(3x−3)∛(eˣ+3)e^{√x}`, `√(log(−3x−2)+2)e^{2√x}eˣ`, `x(eˣ−2)^{1/3}` (time).
   Needs the eventual-answer theorem for `rootTower` (README missing lemma 1, remaining part). Medium.
9. **Exp/log towers, last Hermite cases** (cluster 2 essentially closed: 29/30 fresh, 3/4 reproducers):
   `d/dx[e^{−3x/(3x−2)}/(eˣ+log x+1)]`, `d/dx[…e^{(3x+2)/(x−3)}…]`, drv-explog 0156, 0188, 0195.
   An exponential of a rational function over a log-and-exp denominator. Low commonness.
10. **Glue/usability** (cheap): `acoth`/`asech`/`acsch`; `ln|x|`, `abs` messages; a "parameters are
    not supported" message; `log(x²⁰+10⁶)` in the default route.
11. **Hidden zero constants** (rare in practice, safe today — refused): `(√2√3−√6)e^{x²}+1`,
    `(log 6 − log 2 − log 3)e^{x²}`, `(√(eˣ) − e^{x/2})/x`, `(log(eˣ+1) − log(1+eˣ))/x` (the last two
    are 0 by a syntactic normalisation and are still "no answer at this bound").

## Files (all under `/media/bigdisk/rtb-scratch/agents/a130/`)

* `gen/gen.py`, `gen/gen2.py` (generators), `gen/book.txt`, `gen/syntax.txt`, `gen/newfam.txt`,
  `gen/hints.py`, `gen/run.py`, `gen/classify.py`, `gen/analyze.py`, `gen/compare.py`, `gen/adcheck.py`
* inputs `raw/all_in.txt` (id | class | known | expr), `raw/clusters_in.txt`, `raw/a120ex_in.txt`, `raw/probes_in.txt`
* raw outputs `raw/raw1.jsonl` … `raw4.jsonl` (one JSON line per input and mode, first 8000 characters
  of the output), hints `raw/hints_all.jsonl`, antiderivative checks `raw/adc1.jsonl`, `raw/adc3.jsonl`
* tables `raw/table_all.md`, `raw/table1.md`, `raw/table3.md`, `raw/compare.md`
* `newvectors.txt` (189 vectors), `newvectors_checks.tsv` (id, class, answer, input, independent check)
