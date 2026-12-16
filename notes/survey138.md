# Survey a138: what `rtb` decides after rounds a128–a134 (2026-12-16)

Binary: the clone `~/src/rtb-a138` = main dc5bd47 (after a128–a134; 4027 vectors), unchanged (no code
edits: no wrong decision was found). Generator, scripts and raw data: `/media/bigdisk/rtb-scratch/agents/a138/`
(`gen/`, `raw/`). 16 568 runs: a130's exact 1914 inputs × 4 modes (7656), 2106 fresh inputs × 4 modes
(8424), 100 syntax variants × 4 (400), 22 probes × 4 (88); 20 s limit (probes 40 s), 3 `rtb` at a time, on
the Mac mini while three other agents built and benchmarked (times are inflated, roughly 1.3–2×).

## Method

* **Progress set:** a130's `raw/all_in.txt` (1579), `clusters_in.txt` (270), a120's 40 reproducers and
  a130's 25 probes, re-run in the four modes; compared with a130's raw outputs (`gen/compare2.py`).
* **Fresh set (seed 138):** `gen/gen.py 138` (a130's 27-class generator, new seed: 1293 inputs),
  `gen/gen2.py 1382` (clusters 2–10, 270 inputs, ids `g…`), and `gen/gen3.py` (seed 1383, 543 inputs,
  ids `n…`) with the new families: `lit` (108 integrands from the literature reproduced from memory:
  Chebyshev/Davenport/Trager's `x/√(x⁴+10x²−96x−71)` (E, antiderivative checked) and its `−72` neighbour (N),
  Bronstein's `(x²+2x+1+(3x+1)√(x+log x))/(x√(x+log x)(x+√(x+log x)))` (E, checked), Bronstein's Hermite and
  Lazard–Rioboo–Trager rational examples, Liouville/Cherry classics `e^{−x²}`, `eˣ/x`, `1/log x`,
  `x^x(1+log x)`, `√(tan x)`, `(x−tan x)²/tan² x` (E), Charlwood-type `asin(x) log x`, Chebyshev binomials),
  `param` (136: `xⁿe^{ax}`, `1/(x²±a²)`, `e^{−ax²}`, `sin(ax)/x`, `x^a/log x`, `√(ax²+2x+3)`, `xⁿe^{x²}` … for
  a ∈ {1, 2, 3, ½, −1, −3/2, 5}), `param-cheb` (60 binomials `x^m(a+bxⁿ)^p`, answer by Chebyshev's criterion),
  `longsum` (40 sums of 10–20 terms mixing classes; half with one classical non-elementary term),
  `inv-*` (64: `asin … acsch` of linear arguments, E by construction or from the classical criterion),
  `nest-trig-*`, `h3-E` (a133/a134 routes), `conic-norat` (50, a132), `numfield` (20, a134), `deplog` (20).
* **Answers checked** against the answer known by construction (5112 + 4350 runs), against sympy
  `risch_integrate` (`gen/hints.py`, 60 s, 912 runs agree), across the four modes, and **every antiderivative
  printed by the default mode on an E answer** with `gen/adcheck2.py`: a130's `adcheck.py` (4 complex points;
  extended here to roots-sums with roots depending on x, nested parentheses, term-wise sums with per-term
  towers, informational lines) **plus a real-line check**: F′ = f at up to 12 points of (−4, 4) where the input
  is real (principal branches) — this is what catches branch errors such as the old `acos` one.
* Usability: `raw/syntax2_in.txt` (100 typed variants not in a130's list), refusal texts, the longest printed
  antiderivatives.

## Headline

* **No wrong decision, no mode disagreement.** 4020 inputs × 4 modes: every answer with a known answer is right
  (9462 runs), 912 runs agree with sympy's `risch_integrate`; the only disagreement with it is sympy's bug:
  `risch_integrate(exp(x + exp(x)))` returns NonElementaryIntegral (it is `e^{eˣ}`; sympy decides
  `exp(x)*exp(exp(x))` correctly). 3335 inputs are answered by all four modes and they never disagree.
  The 32 (fresh) + 10 (a130 set) "disagreements with a hint" are sympy's `integrate` returning meijerg/special
  forms for `log(√x+2)`-type integrands.
* **Printed antiderivatives:** of 2316 default-mode E answers, 1895 printed antiderivatives were parsed and
  differentiated: 1888 agree at the 4 complex points (the other 7: my own mis-parse of `sin x cos x`, one branch
  choice outside the real domain (f0991), `x asech(1−x/2)` at a point outside its domain, 4 not evaluable); on the
  real line 1826 agree and 57 have no real point in (−4, 4); **5 are right only on part of the real domain**, all from the
  same reading (finding 1): `√(s²q)` read as `s√q` / `√(q/s²)` as `√q/s`. all 15 parsed `acos` antiderivatives,
  and all parsed ones of `asin`, `acot`, `acoth`, `asech`, `atanh`, `acosh`, `asinh` and plain `acsch` agree on both sides
  of 0 (table below). 355 E answers print no antiderivative (finding 3); 66 print one in a format the checker does not parse (4 checked by hand: right).
* **Progress since a130 (same inputs):** answered default 1594 → 1638 (+44), `--total` 1582 → 1626, `--ref`
  1534 → 1580, `--nocert` 1521 → 1571 (+50); **nothing lost, no answer changed**. a120's 40 reproducers: 20 → 31.
  Cluster 10 (log of a conic without rational point) 20/30 → 30/30 and 0/6 → 6/6 reproducers (a132);
  `rnd-trig` +7 (a133); cluster 9 reproducers 0/4 → 3/4 (a128/a129); `acoth/asech/acsch` parse (a131).
* **Fresh inputs:** generated classes 1061/1293 (82 %, default; a130's seed now 1074/1293), clusters 2–10
  250/270 (93 %), new families 532/543 (98 %): `lit` 108/108, `param` 136/136, `param-cheb` 60/60, `numfield`
  20/20, `conic-norat` 50/50, `nest-trig` 36/36, `inv-*` 64/64 — but `longsum` 29/40 (finding 2).
* **Speed:** answered inputs, default mode: median 0.10 s, 90 % under 1.05 s, 25 over 5 s, 6 over 10 s.
  129 E answers spend 4 s on an abandoned antiderivative search (62 of them the a132 conic route).

## 1. Progress: a130's inputs on the new binary (four modes, answered = E or N)

| class | n | default before → after | total before → after | ref before → after | nocert before → after |
|---|---|---|---|---|---|
| a120-c10 | 6 | 0 → 6 (+6) | 0 → 6 (+6) | 0 → 6 (+6) | 0 → 6 (+6) |
| a120-c2 | 4 | 3 → 3 | 3 → 3 | 3 → 3 | 3 → 3 |
| a120-c3 | 8 | 7 → 7 | 7 → 7 | 7 → 7 | 8 → 8 |
| a120-c4 | 6 | 4 → 6 (+2) | 4 → 6 (+2) | 4 → 6 (+2) | 4 → 6 (+2) |
| a120-c5 | 3 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| a120-c6 | 4 | 3 → 3 | 3 → 3 | 3 → 3 | 3 → 3 |
| a120-c7 | 3 | 3 → 3 | 3 → 3 | 3 → 3 | 3 → 3 |
| a120-c8 | 2 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| a120-c9 | 4 | 0 → 3 (+3) | 0 → 3 (+3) | 0 → 3 (+3) | 0 → 3 (+3) |
| book | 112 | 112 → 112 | 112 → 112 | 112 → 112 | 112 → 112 |
| c10-conic | 30 | 20 → 30 (+10) | 20 → 30 (+10) | 20 → 30 (+10) | 20 → 30 (+10) |
| c2-explog | 30 | 29 → 29 | 29 → 29 | 29 → 29 | 29 → 29 |
| c3-onerad | 30 | 26 → 26 | 26 → 26 | 26 → 26 | 26 → 26 |
| c4-radtower | 30 | 28 → 30 (+2) | 28 → 30 (+2) | 28 → 30 (+2) | 28 → 30 (+2) |
| c5-atan | 30 | 26 → 26 | 26 → 26 | 26 → 26 | 22 → 25 (+3) |
| c6-trignp | 30 | 26 → 27 (+1) | 26 → 27 (+1) | 26 → 27 (+1) | 26 → 27 (+1) |
| c7-sums | 30 | 29 → 30 (+1) | 29 → 30 (+1) | 28 → 29 (+1) | 28 → 29 (+1) |
| c8-sevrad | 30 | 21 → 21 | 21 → 21 | 11 → 11 | 11 → 11 |
| c9-depconst | 30 | 30 → 30 | 30 → 30 | 30 → 30 | 30 → 30 |
| drv-alg | 110 | 102 → 102 | 101 → 101 | 86 → 86 | 82 → 82 |
| drv-explog | 110 | 107 → 108 (+1) | 107 → 108 (+1) | 108 → 109 (+1) | 108 → 109 (+1) |
| drv-log | 40 | 33 → 33 | 33 → 33 | 32 → 32 | 32 → 32 |
| drv-mixed | 90 | 70 → 70 | 72 → 72 | 62 → 63 (+1) | 62 → 63 (+1) |
| drv-trig | 110 | 84 → 84 | 84 → 84 | 76 → 76 | 74 → 75 (+1) |
| new-abs | 9 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| new-hyp | 38 | 35 → 38 (+3) | 35 → 38 (+3) | 35 → 38 (+3) | 35 → 38 (+3) |
| new-large | 30 | 29 → 29 | 29 → 29 | 30 → 30 | 29 → 29 |
| new-nested | 24 | 22 → 23 (+1) | 22 → 23 (+1) | 21 → 22 (+1) | 20 → 22 (+2) |
| new-param | 7 | 0 → 0 | 0 → 0 | 0 → 0 | 0 → 0 |
| nonel-* | 123 | 122 → 122 | 122 → 122 | 122 → 122 | 122 → 122 |
| probe | 25 | 17 → 17 | 16 → 16 | 16 → 16 | 16 → 16 |
| rat | 89 | 89 → 89 | 89 → 89 | 89 → 89 | 89 → 89 |
| rnd-alg | 100 | 70 → 71 (+1) | 68 → 69 (+1) | 68 → 70 (+2) | 66 → 67 (+1) |
| rnd-explog | 100 | 95 → 98 (+3) | 95 → 98 (+3) | 95 → 98 (+3) | 95 → 98 (+3) |
| rnd-mixed | 90 | 64 → 65 (+1) | 61 → 62 (+1) | 60 → 61 (+1) | 60 → 61 (+1) |
| rnd-rad | 90 | 34 → 34 | 30 → 30 | 30 → 30 | 30 → 30 |
| rnd-radtrans | 62 | 58 → 60 (+2) | 58 → 60 (+2) | 58 → 60 (+2) | 58 → 60 (+2) |
| rnd-trig | 100 | 59 → 66 (+7) | 56 → 63 (+7) | 53 → 60 (+7) | 53 → 60 (+7) |
| rnd-trigprod | 79 | 72 → 72 | 72 → 72 | 72 → 72 | 72 → 72 |
| syntax | 66 | 65 → 65 | 65 → 65 | 65 → 65 | 65 → 65 |
| **all** | 1914 | 1594 → 1638 (+44) | 1582 → 1626 (+44) | 1534 → 1580 (+46) | 1521 → 1571 (+50) |

answers changed (E ↔ N): **0**; answered before and not now: **0** in every mode.
a120's reproducers now decided: cluster 10 all six (`log(x+√(3x²+3x+2))`, `log(√(−3x²−2))`, `log(1+√(2x²+3))`, … E,
4 s each, see speed), cluster 4 `√(e^{2−2x}−3)eˣ` (E), `e^{2x−1}/∛(e^{1−2x}+3)` (E), cluster 9
`eˣe^{x²−3x+1}e^{−e^{x²−2x}}` (N), `(e^{3x}+e^{2x+3}) log(e^{2x/3+1/3}+3)` (E), `log(log(x+2))/(eˣe^{3/2−9x/2}+1)` (N).
Still open: `d/dx[e^{−3x/(3x−2)}/(eˣ+log x+1)]` (16 s), `√(−3x²+x+2)√(−x²+3x+2)` (default 16 s; `--nocert` N in 6 s),
cluster 5 (`atan(eˣ)/√x`, `x^{1/4}atan(log x)`, `e^{−√x}asin x`), `√x tan(log x)`, cluster 8 (`√(2x²−3x)∛(x³+3x+3)`,
`√(x+√(−x³+x²−3x−2))`), `e^{2x+3}(−2x−1)/(xe^{−3}+2)`.

## 2. Fresh inputs (seed 138), per class, four modes

Answered (E or N) / n. "a130 inputs, a130 binary" and "a130 inputs, now" are the same classes on a130's seed.

| class | default: a130 inputs, a130 binary | a130 inputs, now | fresh, now | ref: a130 inputs, a130 binary | a130 inputs, now | fresh, now | fresh `--total` | fresh `--nocert` |
|---|---|---|---|---|---|---|---|---|
| c10-conic | 20/30 (67 %) | 30/30 (100 %) | 30/30 (100 %) | 20/30 (67 %) | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) |
| c2-explog | 29/30 (97 %) | 29/30 (97 %) | 28/30 (93 %) | 29/30 (97 %) | 29/30 (97 %) | 28/30 (93 %) | 28/30 (93 %) | 28/30 (93 %) |
| c3-onerad | 26/30 (87 %) | 26/30 (87 %) | 28/30 (93 %) | 26/30 (87 %) | 26/30 (87 %) | 28/30 (93 %) | 28/30 (93 %) | 28/30 (93 %) |
| c4-radtower | 28/30 (93 %) | 30/30 (100 %) | 30/30 (100 %) | 28/30 (93 %) | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) |
| c5-atan | 26/30 (87 %) | 26/30 (87 %) | 22/30 (73 %) | 26/30 (87 %) | 26/30 (87 %) | 22/30 (73 %) | 22/30 (73 %) | 21/30 (70 %) |
| c6-trignp | 26/30 (87 %) | 27/30 (90 %) | 27/30 (90 %) | 26/30 (87 %) | 27/30 (90 %) | 27/30 (90 %) | 27/30 (90 %) | 27/30 (90 %) |
| c7-sums | 29/30 (97 %) | 30/30 (100 %) | 30/30 (100 %) | 28/30 (93 %) | 29/30 (97 %) | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) |
| c8-sevrad | 21/30 (70 %) | 21/30 (70 %) | 25/30 (83 %) | 11/30 (37 %) | 11/30 (37 %) | 15/30 (50 %) | 25/30 (83 %) | 12/30 (40 %) |
| c9-depconst | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) | 30/30 (100 %) |
| conic-norat | – | – | 40/40 (100 %) | – | – | 40/40 (100 %) | 40/40 (100 %) | 40/40 (100 %) |
| conic-norat-N | – | – | 10/10 (100 %) | – | – | 10/10 (100 %) | 10/10 (100 %) | 10/10 (100 %) |
| deplog | – | – | 20/20 (100 %) | – | – | 14/20 (70 %) | 20/20 (100 %) | 14/20 (70 %) |
| drv-alg | 102/110 (93 %) | 102/110 (93 %) | 99/110 (90 %) | 86/110 (78 %) | 86/110 (78 %) | 93/110 (85 %) | 98/110 (89 %) | 92/110 (84 %) |
| drv-explog | 107/110 (97 %) | 108/110 (98 %) | 109/110 (99 %) | 108/110 (98 %) | 109/110 (99 %) | 109/110 (99 %) | 109/110 (99 %) | 109/110 (99 %) |
| drv-log | 33/40 (82 %) | 33/40 (82 %) | 33/40 (82 %) | 32/40 (80 %) | 32/40 (80 %) | 32/40 (80 %) | 33/40 (82 %) | 32/40 (80 %) |
| drv-mixed | 70/90 (78 %) | 70/90 (78 %) | 74/90 (82 %) | 62/90 (69 %) | 63/90 (70 %) | 59/90 (66 %) | 72/90 (80 %) | 59/90 (66 %) |
| drv-trig | 84/110 (76 %) | 84/110 (76 %) | 84/110 (76 %) | 76/110 (69 %) | 76/110 (69 %) | 75/110 (68 %) | 81/110 (74 %) | 75/110 (68 %) |
| h3-E | – | – | 8/8 (100 %) | – | – | 8/8 (100 %) | 8/8 (100 %) | 7/8 (88 %) |
| inv-N | – | – | 12/12 (100 %) | – | – | 10/12 (83 %) | 10/12 (83 %) | 10/12 (83 %) |
| inv-acos | – | – | 6/6 (100 %) | – | – | 6/6 (100 %) | 6/6 (100 %) | 6/6 (100 %) |
| inv-acosh | – | – | 6/6 (100 %) | – | – | 5/6 (83 %) | 5/6 (83 %) | 5/6 (83 %) |
| inv-acot | – | – | 5/5 (100 %) | – | – | 5/5 (100 %) | 5/5 (100 %) | 5/5 (100 %) |
| inv-acoth | – | – | 4/4 (100 %) | – | – | 4/4 (100 %) | 4/4 (100 %) | 4/4 (100 %) |
| inv-acsch | – | – | 6/6 (100 %) | – | – | 1/6 (17 %) | 2/6 (33 %) | 1/6 (17 %) |
| inv-asech | – | – | 5/5 (100 %) | – | – | 1/5 (20 %) | 2/5 (40 %) | 1/5 (20 %) |
| inv-asin | – | – | 5/5 (100 %) | – | – | 5/5 (100 %) | 5/5 (100 %) | 5/5 (100 %) |
| inv-asinh | – | – | 5/5 (100 %) | – | – | 5/5 (100 %) | 5/5 (100 %) | 5/5 (100 %) |
| inv-atan | – | – | 5/5 (100 %) | – | – | 5/5 (100 %) | 5/5 (100 %) | 5/5 (100 %) |
| inv-atanh | – | – | 6/6 (100 %) | – | – | 6/6 (100 %) | 6/6 (100 %) | 6/6 (100 %) |
| lit | – | – | 108/108 (100 %) | – | – | 107/108 (99 %) | 108/108 (100 %) | 107/108 (99 %) |
| longsum | – | – | 29/40 (72 %) | – | – | 30/40 (75 %) | 31/40 (78 %) | 30/40 (75 %) |
| nest-trig-E | – | – | 19/19 (100 %) | – | – | 19/19 (100 %) | 19/19 (100 %) | 19/19 (100 %) |
| nest-trig-N | – | – | 17/17 (100 %) | – | – | 17/17 (100 %) | 17/17 (100 %) | 17/17 (100 %) |
| nonel-* | 122/123 (99 %) | 122/123 (99 %) | 122/123 (99 %) | 122/123 (99 %) | 122/123 (99 %) | 122/123 (99 %) | 122/123 (99 %) | 122/123 (99 %) |
| numfield | – | – | 20/20 (100 %) | – | – | 20/20 (100 %) | 20/20 (100 %) | 20/20 (100 %) |
| param | – | – | 136/136 (100 %) | – | – | 136/136 (100 %) | 136/136 (100 %) | 136/136 (100 %) |
| param-cheb | – | – | 60/60 (100 %) | – | – | 60/60 (100 %) | 60/60 (100 %) | 60/60 (100 %) |
| rat | 89/89 (100 %) | 89/89 (100 %) | 89/89 (100 %) | 89/89 (100 %) | 89/89 (100 %) | 89/89 (100 %) | 89/89 (100 %) | 89/89 (100 %) |
| rnd-alg | 70/100 (70 %) | 71/100 (71 %) | 68/100 (68 %) | 68/100 (68 %) | 70/100 (70 %) | 68/100 (68 %) | 68/100 (68 %) | 69/100 (69 %) |
| rnd-explog | 95/100 (95 %) | 98/100 (98 %) | 97/100 (97 %) | 95/100 (95 %) | 98/100 (98 %) | 97/100 (97 %) | 97/100 (97 %) | 97/100 (97 %) |
| rnd-mixed | 64/90 (71 %) | 65/90 (72 %) | 55/90 (61 %) | 60/90 (67 %) | 61/90 (68 %) | 55/90 (61 %) | 55/90 (61 %) | 55/90 (61 %) |
| rnd-rad | 34/90 (38 %) | 34/90 (38 %) | 34/90 (38 %) | 30/90 (33 %) | 30/90 (33 %) | 32/90 (36 %) | 32/90 (36 %) | 32/90 (36 %) |
| rnd-radtrans | 58/62 (94 %) | 60/62 (97 %) | 61/62 (98 %) | 58/62 (94 %) | 60/62 (97 %) | 61/62 (98 %) | 61/62 (98 %) | 61/62 (98 %) |
| rnd-trig | 59/100 (59 %) | 66/100 (66 %) | 66/100 (66 %) | 53/100 (53 %) | 60/100 (60 %) | 58/100 (58 %) | 59/100 (59 %) | 58/100 (58 %) |
| rnd-trigprod | 72/79 (91 %) | 72/79 (91 %) | 70/79 (89 %) | 72/79 (91 %) | 72/79 (91 %) | 70/79 (89 %) | 70/79 (89 %) | 70/79 (89 %) |
| **all** | 1294/1563 (83 %) | 1323/1563 (85 %) | 1843/2106 (88 %) | 1235/1563 (79 %) | 1266/1563 (81 %) | 1774/2106 (84 %) | 1820/2106 (86 %) | 1769/2106 (84 %) |

(The `--ref`/`--nocert` gaps on `inv-acsch`/`inv-asech` are "outside the class": the verified reference function
has no route for `acsch`/`asech` of a non-trivial linear argument (`acsch(3x−1)`, `x asech(1−x/2)`), the default
mode decides them by certificate (`Lev`). `deplog` in `--ref`: `x/(log(3x) − log x)` outside, derivatives of
`x log(e^{x+a}+eˣ+1)` time out.)

**Default mode, outcome by class (fresh):**

| class | n | correct | agrees(sympy Risch) | agrees(sympy hint) | answered, unchecked | WRONG | disagrees w/ hint | refused | no answer at bound | no answer in time | timeout 20s | parse error |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| c10-conic | 30 | 30 |  |  |  |  |  |  |  |  |  |  |
| c2-explog | 30 | 28 |  |  |  |  |  |  |  | 2 |  |  |
| c3-onerad | 30 | 20 |  |  | 8 |  |  |  |  | 2 |  |  |
| c4-radtower | 30 | 17 |  |  | 13 |  |  |  |  |  |  |  |
| c5-atan | 30 | 14 |  | 4 | 4 |  |  | 8 |  |  |  |  |
| c6-trignp | 30 | 14 |  | 4 | 9 |  |  | 3 |  |  |  |  |
| c7-sums | 30 | 30 |  |  |  |  |  |  |  |  |  |  |
| c8-sevrad | 30 | 17 |  |  | 8 |  |  | 1 |  | 4 |  |  |
| c9-depconst | 30 | 30 |  |  |  |  |  |  |  |  |  |  |
| conic-norat | 40 | 40 |  |  |  |  |  |  |  |  |  |  |
| conic-norat-N | 10 | 10 |  |  |  |  |  |  |  |  |  |  |
| deplog | 20 | 20 |  |  |  |  |  |  |  |  |  |  |
| drv-alg | 110 | 99 |  |  |  |  |  | 5 |  | 6 |  |  |
| drv-explog | 110 | 109 |  |  |  |  |  |  | 1 |  |  |  |
| drv-log | 40 | 33 |  |  |  |  |  | 4 |  | 3 |  |  |
| drv-mixed | 90 | 74 |  |  |  |  |  | 13 |  | 3 |  |  |
| drv-trig | 110 | 84 |  |  |  |  |  | 21 | 4 | 1 |  |  |
| h3-E | 8 | 8 |  |  |  |  |  |  |  |  |  |  |
| inv-N | 12 | 7 |  |  | 5 |  |  |  |  |  |  |  |
| inv-acos | 6 | 6 |  |  |  |  |  |  |  |  |  |  |
| inv-acosh | 6 | 6 |  |  |  |  |  |  |  |  |  |  |
| inv-acot | 5 | 3 |  |  | 2 |  |  |  |  |  |  |  |
| inv-acoth | 4 | 3 |  |  | 1 |  |  |  |  |  |  |  |
| inv-acsch | 6 | 4 |  |  | 2 |  |  |  |  |  |  |  |
| inv-asech | 5 | 4 |  |  | 1 |  |  |  |  |  |  |  |
| inv-asin | 5 | 5 |  |  |  |  |  |  |  |  |  |  |
| inv-asinh | 5 | 5 |  |  |  |  |  |  |  |  |  |  |
| inv-atan | 5 | 4 |  |  | 1 |  |  |  |  |  |  |  |
| inv-atanh | 6 | 3 |  | 1 | 2 |  |  |  |  |  |  |  |
| lit | 108 | 100 | 1 | 1 | 6 |  |  |  |  |  |  |  |
| longsum | 40 | 29 |  |  |  |  |  | 11 |  |  |  |  |
| nest-trig-E | 19 | 19 |  |  |  |  |  |  |  |  |  |  |
| nest-trig-N | 17 | 6 |  |  | 11 |  |  |  |  |  |  |  |
| nonel-Ei | 22 | 22 |  |  |  |  |  |  |  |  |  |  |
| nonel-Si | 13 | 13 |  |  |  |  |  |  |  |  |  |  |
| nonel-dilog | 7 | 7 |  |  |  |  |  |  |  |  |  |  |
| nonel-ellip | 26 | 26 |  |  |  |  |  |  |  |  |  |  |
| nonel-erf-shape | 8 | 8 |  |  |  |  |  |  |  |  |  |  |
| nonel-exp-poly | 14 | 14 |  |  |  |  |  |  |  |  |  |  |
| nonel-fresnel | 10 | 9 |  |  |  |  |  |  |  | 1 |  |  |
| nonel-li | 9 | 9 |  |  |  |  |  |  |  |  |  |  |
| nonel-nested | 6 | 6 |  |  |  |  |  |  |  |  |  |  |
| nonel-root | 8 | 8 |  |  |  |  |  |  |  |  |  |  |
| numfield | 20 | 20 |  |  |  |  |  |  |  |  |  |  |
| param | 136 | 136 |  |  |  |  |  |  |  |  |  |  |
| param-cheb | 60 | 60 |  |  |  |  |  |  |  |  |  |  |
| rat | 89 | 89 |  |  |  |  |  |  |  |  |  |  |
| rnd-alg | 100 |  | 6 | 29 | 32 |  | 1 | 16 |  | 16 |  |  |
| rnd-explog | 100 |  | 97 |  |  |  |  |  | 3 |  |  |  |
| rnd-mixed | 90 |  | 3 | 19 | 27 |  | 6 | 21 | 6 | 8 |  |  |
| rnd-rad | 90 |  |  | 8 | 26 |  |  | 16 |  | 40 |  |  |
| rnd-radtrans | 62 |  | 5 | 10 | 45 |  | 1 |  |  | 1 |  |  |
| rnd-trig | 100 |  |  | 25 | 41 |  |  | 33 | 1 |  |  |  |
| rnd-trigprod | 79 |  |  | 19 | 51 |  |  | 9 |  |  |  |  |
| **all** | 2106 | 1308 | 112 | 120 | 295 |  | 8 | 161 | 15 | 87 |  |  |

All four tables (default, `--ref`, `--total`, `--nocert`): `raw/table_fresh.md`, `raw/table_rerun.md`.

## 3. Soundness

### Decisions
0 wrong (9462 runs with a known answer, 912 with a sympy Risch decision), 0 mode disagreements (3335 inputs
answered by all four modes, 0 inputs with E in one mode and N in another), 0 parsed-but-misread inputs among the
100 new syntax variants (63 parse, all E, all four modes agree). My own labels were wrong three times and the tool
was right each time (`atan(x)²`, `atanh(x)²`, `acot(x)²` are **not** elementary — `∫ x atan x/(1+x²)` is `∫ s tan s ds`;
`x atanh(x+½)²` N but `x atanh(2x)²` E; `√(1+e^{3x})` E); I had marked them `?` and the tool's answers are
consistent with the hand argument.

### Printed antiderivatives (default mode, `gen/adcheck2.py`, `raw/adc_rerun.jsonl`, `raw/adc_fresh.jsonl`)

| function / route | E answers | checked (complex + real line) | right only for s > 0 | branch outside the real domain | not parsed by the checker | no antiderivative printed |
|---|---|---|---|---|---|---|
| asin | 53 | 29 | 0 | 0 | 2 | 22 |
| acos | 16 | 15 | 0 | 0 | 0 | 1 |
| acot | 3 | 3 | 0 | 0 | 0 | 0 |
| asinh | 38 | 23 | 0 | 0 | 0 | 15 |
| acosh | 9 | 9 | 0 | 0 | 0 | 0 |
| atanh | 8 | 8 | 0 | 0 | 0 | 0 |
| acoth | 4 | 4 | 0 | 0 | 0 | 0 |
| asech | 5 | 4 | 0 | 1 (`x asech(1−x/2)` at x > 2, where the input is complex) | 0 | 0 |
| acsch | 5 | 3 | **2** (finding 1) | 0 | 0 | 0 |
| nested trig (a133) | 92 | 0 | 0 | 0 | 0 | **92** |
| conic without rational point (a132) | 100 | 48 | 0 | 0 | 1 | 51 (abandoned at 4 s) |
| number-field constants (a134) | 13 | 0 | 0 | 0 | 0 | 13 |
| height-3 towers (a134) | 8 | 8 | 0 | 0 | 0 | 0 |
| dependent logs/exps (a134, a128/a129) | 18 | 14 | 0 | 0 | 0 | 4 |
| **all E answers** (a130 set + fresh) | 2316 | 1826 (+57 with no real point) | 5 | 2 | 66 | 355 |

(`acsch(x)`, `acsch(x)/x²`, `−acsch(3x−1)` were also checked by hand on both sides of the pole, with sympy: right.)

### Finding 1 (glue, display only; known convention, now also through inverse functions): `√(s²q) = s√q`

Five printed antiderivatives are antiderivatives of the input only where `s > 0`:
`(3x(3−x)(4x²+x+2) − 2√(x²(3x²+x+3)))/(2√(x²(3x²+x+3))(3−x))` (0271), `√(−x⁴−2x³+3x²) + log(x+3)` (0720),
`√(x²) e^{x²}` (probe p05), and two inputs with sympy's derivative of `acsch`, which contains `√(1 + 1/s²)`:

```
$ rtb '(x**2*sqrt((x**2 + 1)/x**2)*acsch(x) - 1)*exp(x)/(x**2*sqrt((x**2 + 1)/x**2))'
  substitution: y^2 = 1 + x^2, u = (y - 1)/(x - 0)
  ... elementary; tower:  t0 := log((1/(u*(-2 + u*0)*1/((-1 + u*u))) + ...)),  t1 := exp(u*(-2 + u*0)*1/((-1 + u*u)))
  level t1: ((((1))*t0)*t1)
  [after the change of variable (hasElementaryIntegral_rescale_iff): certified: decision and antiderivative, total integrator integrateTF]
```
i.e. `eˣ acsch(x)` for x > 0, but for x < 0 the printed F has F′ − f = −2·Re f + iπeˣ (at x = −3.875:
F′ = 0.0066 + 0.0652i, f = −0.0066). Same for `3 log(x)/(√(1+(3x−1)^{−2})(3x−1)²) − acsch(3x−1)/x` (n396): F′ − f =
−iπ/x for 3x − 1 < 0. Cause: the radicand normalization / Euler substitution reads `√(1 + 1/s²)` as `√(s²+1)/s`, so
for s < 0 the reading is the negative root and the `acsch` logarithm `log(1/s + √(1+1/s²))` becomes the log of a
negative number (an extra `iπ`). The **decision is not affected** (`y ↦ −y` is an automorphism of `K(x)(y)`);
the certificates certify the antiderivative of the *read* integrand. Plain `acsch(u)` (read as
`log(1/u + √(1/u²+1))`, no normalization) is right on both sides. **Not fixed** (it is a130's "√(x²q) = x√q"
convention; the reading is inside the general radical normalization (`UnifiedRadNorm`, Euler substitutions), so a
fix is not a local glue edit). Proposed: when a square factor `s²` with non-constant sign is taken out of a
radicand, print `(valid where s > 0)` next to the antiderivative, or display in terms of the original radical
(`y_orig = y/s`).

Branch remark (not an error on the real domain): `(−3x²+3x)(−x³−3x²−3x−1)^{1/6}` (f0991) is read with `y² = −1 − x`,
right for x ≤ −1 (where the input is real) but for x > −1 it picks the 6th root `i√(x+1)` of `−(x+1)³` instead of
the principal `e^{iπ/6}√(x+1)`.

### Finding 2 (glue, completeness): the default mode is weaker than `--total` on long sums

```
n320: −2(3x²e^{x³}) + 3/(1+cos x) + cos³x + x log x + … (17 elementary terms)   default: REFUSED after 16.1 s
                                                                              --total: E in 0.4 s (term by term)
n330 (17 elementary terms):                                                   default: REFUSED 16.2 s, --total: E 0.6 s
n328 (one N term):                                                            default: REFUSED 16.5 s, --ref: N 14.7 s
q12: sin²x + tan x + sec²x + cos³x + x² sin x + 1/(1+cos x) + eˣ sin x + x cosh x + tanh x + x (10 E terms):
                                                                              no answer in any mode (16 s, 40 s)
```
Default refusals: "unsupported: trigonometric functions of these arguments: log(x)" / "… with these
logarithms" (`cos(log x)/x` or `1/(x log x)` beside `sin`, `sec`): the whole-sum tower is tried first and the
16 s budget is spent before the term-wise split (`StepExt`), although every term alone is decided in < 0.5 s.
`longsum`: 29/40 in default, 11 refused after 16 s (9 of them N by construction). Sums of 3–5 such terms are fine
(probes q01–q11). Fix (glue): try the term-wise split first when the sum has ≳ 6 terms, or give it a time share.

### Finding 3 (usability): E answers without an antiderivative

355 E answers print none: **all 92 nested-trig E answers** (a133's `nestXDecideN` prints "read as the derivative
of cos(cos(x)) (up to a rational factor)" without the factor; once "the derivative of 2*1/((0*x + 2*1))*exp(x)*cos(sin(2*x))"),
all 13 number-field E answers (a134), `Tower.integrate3` results, and **129 inputs whose antiderivative search is
abandoned after 4 s** (62 on the a132 EulerK conic route, e.g. `log(√(2x²+3))`: default 4.1 s and no
antiderivative, `--ref` decides in 0.1 s; the obvious `½ log(2x²+3)` is not found).

### Mode gaps (not disagreements)
`--ref` is "outside the class" for `acsch`/`asech` of a linear argument other than `x`/`2x`, for `x/(log(3x) − log x)`
and times out on derivatives of `x log(eˣ + e^{x+a} + 1)`; the default answers them by certificate. Strictly
these are `--ref` coverage items, not errors.

## 4. Speed (> 5 s in any mode; full list with routes `raw/speed_all.md`, 343 inputs)

| kind | inputs | examples (default / total / ref / nocert, s) |
|---|---|---|
| unanswered in every mode, time limit | 146 | one radical with poles or two radicals: `x(eˣ−2)^{1/3}`, `√(x+2)√(−3x³+x−3)`, `log(2x+∛(−x²+x+3))` (ref N in 17.5 s), `(2x³−3x²+x+1)^{1/3} log(x²+2x−1)`, `log(x²⁰+10⁶)` (ref E in 18 s) |
| unanswered, refused only after the limit | 109 | `sin(x) asin(x)`, `−sinh(2x+1) asin x`, `cos(2x−1) asin(x/2)`, `(acos x+asin x)e^{x²}` — 16 s then "unsupported"; and finding 2's sums |
| answered only slowly (> 5 s in every answering mode) | 30 | `e^{x²} log(x+√(5x²+2x+3))` (N, 11–16 s; all 10 `conic-norat-N` 6–16 s), `√x log(√(3x²+x+1))` (E 11–15 s), `√x log(√(1−3x²))` (E 8–10 s), `(−3x−1)(−3x³+2x²−2x+2)^{1/3}` (N 9–13 s), `(xe^{−2x}+(3−3x)e^{3x+3})/((−3x−2)e^{x−2}+3)` (N 7–11 s), `d/dx[…(3x+2)^{1/5}…]` (E 6–7 s) |
| fast in one mode, slow or unanswered in another | 59 | `--ref`/`--nocert` time out where the default answers by certificate in ≤ 1 s (37: derivatives with `asinh`, `sinh(x/3)`, `e^{√x}`, `deplog`); `--nocert` slow on trivial inputs under load (`log(3−2x)` 8.4 s, `(x−2)^{1/5}+√(2x+2)` 8.6 s — 0.1 s in the other modes); `--total` 16 s where default answers (`log(2+(3x²+2x−3)/(3−2x)^{1/3})`, `x(4−2x)^{1/3}log(−2x−3)+log(√x+2)`, `sinh(eˣ)asinh(x/2)`) |
| default 4 s: decision fast, antiderivative search abandoned | 129 | `log(x+√(2x²+3))` 4.1 s (ref 0.2 s), `x log(√(3x²+2x+2))`, sums of 10 elementary terms (q11: 4.1 s, ref 0.1 s) |

Default mode over 5 s on answered inputs: 25 (of 3481 answered); over 10 s: 6.

## 5. New families

* **Literature (108):** 108/108 answered in default and `--total`, 107/108 in `--ref`/`--nocert`; every known answer
  right: Trager/Davenport `x/√(x⁴+10x²−96x−71)` E and `…−72` N, Bronstein's `√(x+log x)` example E, `√(tan x)` E,
  `(x−tan x)²/tan²x` E (printed through `u = tan(x/2)`, `t = arctan u = x/2`: `−x² cot x − x³/3 + x`), `x tan x`, `log(sin x)`,
  `atan(x)/x`, `asin(x)/x` N, all Chebyshev binomials right.
* **Parameters replaced by numbers (136 + 60 binomials):** 196/196, all four modes, all right (Chebyshev's criterion
  checked on all 60 binomials, e.g. `x³(2x³+5)^{2/3}` E, `x/(x³+√2)^{1/3}` N). Symbolic parameters are still parse
  errors with a clear message ("symbolic constants (parameters) are not supported … substitute a number").
* **Long sums (40):** finding 2.
* **Inverse functions of linear arguments (64):** all answered in default; antiderivatives right (table above).
  `atan(ax+b)²`, `atanh²`, `acot²`, `acoth²`, `acsch²` N, `asin²`, `acos²`, `asinh²`, `acosh²` E — consistent.
* **Nested trig / height 3 (a133/a134):** 36/36 + 8/8, but no antiderivatives printed for nested trig.
* **Conics without rational point (a132):** 50/50 (E: 4 s each in default, see speed; N: `e^{x²} log(x+√q)` 6–16 s).
* **Number-field constants (a134):** 20/20 (`1/√(x³+√2x+1)` N, `log(x+√(3x²+√2))` E, `x/(x³+√2)^{1/3}` N …).
* **Dependent logarithms (a134):** 20/20 default.

## 6. Usability

**Parse errors on reasonable syntax** (`raw/syntax2.jsonl`; 63/100 parse, all correct):
`tan^{-1}(x)` ("expected a number after 'tan^'"; `tan^-1(x)` works), `asec`/`acsc`/`arcsec` (unknown function),
`sinx`, `lnx`, `cosx^2` (read as unknown names; the message talks about parameters), LaTeX (`\frac{1}{x}`,
`\sin(x)`, `\sqrt{x}`, `\int x^2 dx`, `x\,dx`: "unexpected character '\'"), `½`, `x^½`, `∜x`, `x²·eˣ` (superscript ˣ),
`.5x`, `pow(x,2)`, `Power[x, 2]`, `log_2(x)`, `logb(x,3)`, `int x^2 dx`, `integrate x^2`, `x^2 d x`, `f(x) = x^2`,
`y = x^2`, `∫_0^1 x dx` (definite integrals), another variable (`t^2 dt`, `sin(t)`, `u^2 du`: "unknown name 't':
symbolic constants … x is the only variable"). `pi`/`π`: clear message. `abs`, `|x|`, `ln|x|`: clear messages (a131).

**Refusals that do not say why or cost the full budget:** "no answer within the time limit (16 s; --no-limit removes
it)" (176), "no answer at this bound" (25; e.g. `log(x)/√(log²x+1)`, `sinh(√x)cosh(x+3)`), "unsupported:
trigonometric functions of these arguments: log(x)" for a sum whose terms are each decidable (finding 2),
"unsupported: trigonometric functions inside exp, log or radicals, or with logarithms and e…" for `sin(x) asin(x)`
**after 16 s**, "this tower of two generators is not one of the decided shapes" (`atan(eˣ)/√x`).

**Correct but unreadable antiderivatives (worst five):**
1. `1/((x−1)^10 (x+2)^5)`: 7.8 KB — the rational part as one polynomial over a 37-digit denominator with 52-digit
   numerators (`(2086303550146925908007540703099943054563260497920000/4246991865820268460450532848457153567) + …`),
   no partial fractions.
2. `log(√(x²+x−3)+1)`: `sum over the roots a of 37930404712194221882707445441268794570908819711137043535225408125/47615759313200111684109393771971055952851957989018734137895801032 − … *a^4 of …` (a quartic with a common 65-digit factor not removed).
3. `√(x+√(x²−x+3))`: in `v` after two substitutions: `((-8796093022208/4782969)*v^3 + (274877906944/531441)*v^5 + …)/((137438953472/59049)*v^6 + …)`.
4. Nested trig: "read as the derivative of `2*1/((0*x + 2*1))*exp(x)*cos(sin(2*x))` (up to a rational factor)" — the
   factor is not printed (it is 1 here).
5. `eˣ sin x` inside a sum: `exp(1x)*((-1/4)*cos(1x) - (-1/4)*sin(1x)) + exp(1x)*((-1/4)*cos(1x) - (-1/4)*sin(1x))`
   (the same term twice, `1x`, `- (-1/4)`); and `coth x` as `sum over the roots a of (-1) + t0^2 of 1 * log(1 - a/t0) + x`.

## What remains, ranked (commonness × feasibility)

1. **Long sums / term-wise split in the default chain** (finding 2; 11/40 long sums, cheap glue). Examples: n320,
   n330 (17 E terms, `--total` 0.5 s), q12 (10 trig/hyp E terms, nothing in 40 s), n318 (`… + cos(log x)/x + …`, N),
   n333. Needs: term-wise first above ~6 terms (`StepExt` already proved), or a time share.
2. **Several radicals / nested radicals** (143 refusals "several different radicals" + ~60 time limits):
   `√(x+√(−2x²−2))`, `√(√2√x+x)`, `√(x+1)√(2x³−1)`, `1/(√(1−x)+√(−x⁴−2x³+x²+3x+3))`, `√(2x²−3x)∛(x³+3x+3)`.
   Needs: `√p√q → √(pq)` (one radical, often genus ≥ 1, then the one-radical route), `1/(√p+√q) = (√p−√q)/(p−q)`
   then term-wise, and `√(x+√q)` as one curve `(y²−x)² = q` for the general-curve decider (`decideTotal`).
3. **Trig of non-polynomial arguments, beyond a133** (88 + 9 + 14 refusals): `√x tan(log x)`, `x cos(e^{eˣ})`,
   `eˣ tan(log x)`, `sin(sin(sin x))`, `cos(x asin x)`. Needs: tan of a non-polynomial argument (`(t²−1)/(i(t²+1))`
   with `t = e^{iu}`), depth 3, `log`/`√` arguments beside other generators (the independence check).
4. **atan/asin beside other transcendentals** (26 + 14 + 6): `cosh(x) atan(x)`, `log(x) atan(eˣ)`, `eˣ atan(log x)`,
   `√x asin x`, `sin(x) asin(x)` (16 s). Needs: `atan u = (1/2i) log((1+iu)/(1−iu))` over towers with `i`
   (UnifiedAtanLogI did not finish, a132), and for `√x asin x` a sine beside the genus-1 curve `y² = 1 − u⁴`.
5. **One radical with finite poles / log of an algebraic function at the time limit** (most of the 176
   "no answer within the time limit"): `x(eˣ−2)^{1/3}`, `(1−3x)^{1/3}√(−x²−2)`, `log(2x+∛(−x²+x+3))`,
   `(2x⁴+2x³+3x−2)^{1/3} log 2x`, `log(x²⁰+10⁶)` (`--ref` 18 s). Needs: speed of the branch-point field
   (a130's item 6); for `log p` with large degree, the LRT/resultant route of `--ref` in the default chain.
6. **Antiderivative display** (finding 3; 355 E answers): nested trig (print `q·F`), number-field constants, EulerK
   conics (display through `w = s x + y` as `conicDecide` does; or the reading `log(√p) = ½ log p`), the 4 s
   abandonment (129 inputs). Cheap–medium.
7. **Refusal cost**: 109 inputs refused only after 16 s (`sin(x) asin(x)`, `cos(2x−1) asin(x/2)`,
   `(acos x + asin x)/x`, `sinh(2x+1)asin x`, `sin(x)acos(x)/(x²+1)`): a cheap shape test before the expensive routes.
8. **Display convention `√(s²q) = s√q`** (finding 1): 5 inputs (`√(x²)e^{x²}`, `√(−x⁴−2x³+3x²)`, sympy's `acsch`
   derivatives). Print the validity condition or keep the original radical.
9. **"No answer at this bound"** (25): `sinh(√x)cosh(x+3)`, `log(x)/√(log²x+1)`, `(x²+log x)/(log(2x)+1)`,
   `(x+log x)e^{3x+2}log(2x)`, `√(x/(eˣ+3)+3)`. Needs: `log(2x) = log 2 + log x` in more positions (FrontSemLog),
   `sinh(√x)` with `e^{√x}`, the eventual-answer bound.
10. **Constants**: `√2√x cosh(eˣ)`, `exp(√(−x))`, `1/(√(3x²−3x−2)+√3√(x²))`, `(acos x+asin x)/x` (= (π/2)/x: π),
    `(log 6 − log 2)e^{x²}`. Needs: `√a` beside towers in more routes; π and `log a` as constants.
11. **Parser** (cheap): `asec`, `acsc`, `tan^{-1}`, `sinx`/`lnx`, LaTeX, `½`, `.5`, superscript letters, `pow`,
    `log_b`, a variable other than x when `dt`/`du` names it, `int … dx`.

## Files (all under `/media/bigdisk/rtb-scratch/agents/a138/`)

* `gen/`: `gen.py` (a130's, seed argument), `gen2.py` (seed argument), **`gen3.py`** (new families), `syntax2.txt`,
  `run.py` (clone path), `hints.py`, `classify.py`, `analyze.py`, **`compare2.py`** (before/after), **`compare3.py`**
  (fresh vs a130 seed), **`adcheck.py`** (extended), **`adcheck2.py`** (+ real line), **`speed.py`**, **`pickvec.py`**,
  `chain.sh`, `bench_chain.sh`.
* `raw/`: inputs `a130set_in.txt`, `fresh_in.txt`, `survey_in.txt`, `clusters_in.txt`, `new_in.txt`, `syntax2_in.txt`,
  `probes2_in.txt`; raw outputs `rerun.jsonl` (a130 set, 4 modes), `fresh.jsonl`, `syntax2.jsonl`, `probes2.jsonl`;
  sympy hints `hints_fresh.jsonl` (a130's `hints_all.jsonl` for its set); antiderivative checks `adc_rerun.jsonl`,
  `adc_fresh.jsonl`; tables `compare_a130set.md`, `compare_fresh.md`, `table_rerun.md`, `table_fresh.md`, `speed_all.md`;
  vector benchmarks `nb_default.out`, `nb_total.out`, `nb_ref.out`, `nb_nocert.out`.
* `newvectors.txt` (197 vectors: 146 E, 51 N), `newvectors_checks.tsv` (id, class, answer, input, independent check).
  On the binary of dc5bd47: default ok 197 wrong 0 timeout 0 (slowest 1.9 s); `--total` ok 197 (slowest 3.8 s);
  `--ref` ok 197, outside 0 (slowest 1.3 s); `--nocert` (60 s) ok 197, outside 0 (slowest 1.3 s).
