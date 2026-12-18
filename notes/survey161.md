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

## a165: survey161 clusters 3, 5 and 8 (mixed radicals, trig of non-linear arguments, `where` curves)

**Products of two square roots, no hypothesis** (`Mixed/ProdFresh.lean`). a155's `pbRun` needs
`ProdBranch` because `√(ab)` may be a node of the input already; a155's candidates also demand that
the square-free part `c` be the radicand of another root of the input, so `√(x²+1) √(x²+2)` had no
plan at all. `pfRun D a b e`: when `root(2, a b)` is not a node of `e`, add it as
`0 · root(2, a b)` (`pfE`), replace every `√a √b` by the term `1 · root(2, a b)` (`replOK` asks for
a term, not a node), put `√a`, `√b` back as `0 · root` (`zsum`). `pfRun_spec` updates the
realization at the fresh node to `ρ(√a) ρ(√b)` (`Function.update`; `realizes_congr`,
`gen_congr`, `val_congr`), `realizes_pfE` (the new root clause is `(ρ√a ρ√b)² = a b`), then
a155's `repl_core` and `zsum_spec`. CLI: `a165FreshText`, last in `a155Late`, gated by
`a165FreshSmall` (polynomial radicands, total degree ≤ 4, ≤ 2 with an exponential: a155 found
`eˣ √(x²+1) √(x²+3)` past 25 s; it still is, `exp(x)*sqrt(x**2+1)*sqrt(x**2+2)` is left
undecided). Before/after `--ref`: `log(x) √(x²+1) √(x²+2)` outside the class (0.2 s) → N 3.0 s;
default 16 s limit → N 3.8 s.

**A root of a linear polynomial beside sines and other nodes** (`Mixed/UnifiedTrigRtLN.lean`).
`tDecideRtL` (a root of `αx+β`, no other node) and `tDecideRtN` (other nodes, radicand `x`) left
`cos(√(2x+3)) log x` out. `rtSigLN r k α β`: `x ↦ xL = (wᵏ − β)/α`, `root(r, k) ↦ w`, other nodes
carried; the lemmas of `UnifiedTrigRtN` with `xL_nodes` for `pw_x_nodes`, the root case of
`rtSigLN_nodes_fwd` needing `r.nodes = []` (`linOf_nodes`), `w^k = αx + β` from `linOf_val`, the
factor `(k/α) w^{k−1}` (`rtFacL`), `hw1` and the generation of `x = (wᵏ − β)/α` as in
`tDecideRtL_spec`. CLI: after `resTrig` in the trigonometric block of `refTextE`. New decisions
(all modes, < 0.2 s): `cos(√(2x+3)) log x`, `sin(√(x+1)) log(x+1)/√(x+1)`, `sin(√(3x+2)) eˣ`,
`x cos(√(x+2)) log(x+2)`, `tan(√(x+1)) log x`. Still out: `exp(√(x+2)) cos(√(x+2)) log x` (an
exponential, a sine and a logarithm over `ℚ(w)`: `tDecideEP` does not take the logarithm), f018
`tanh(sin √(−2x−3))…` (after the reading `(1 − tanh(sin w)²) cos w`, which `--ref` does not decide
either; the default mode finds its antiderivative).

**Not reached, and why** (survey161 inputs):

* g082 `√(2x+4) e^{√x} e^{√(2x+3)}`: three square roots of distinct linear polynomials, two under
  exponentials. `uDecideRtX` takes one root of `x` as the variable; after `w = √x` the other two
  are `√(2w²+3)`, `√(2w²+4)` — a genus-1 field (two conics) under exponentials, which no route of
  the chain decides.
* f007 `√(x²+1) asinh(x−3)`: `asinh(x−3) = log(x − 3 + √(x²−6x+10))`, two different conics; a160's
  `L = sinh t` reading needs the conic of the asinh only.
* g003, g017: a cube root of `eˣ + log(√x+1) + 2` beside two square roots (g003), a cube root over
  `exp(√x) eˣ` (g017): nested radicals over a height-2 mixed tower; no reading.
* g025 (E, no radical: `exp(x)` over two logarithms) is decided only after more than 16 s
  (default) / 25 s (`--ref`): speed of the tower search, not a missing route.
* `√(x + √(x²+1)) eˣ`: decided by the default mode (Euler reading, `conicDecide1_spec` after the
  change of variable, and `uRun` on the input with a line certificate); `--ref` has no route that
  proposes the line certificate of the nested root.
* c005 `sin(e^{eˣ}) cos x`, f036 `log x · tanh(sin x)`: two independent trigonometric arguments
  of which one is not linear, and `exp(2 sin x)` under a logarithm: no reading.

**`where` curves (cluster 8).** The CLI does reach the pipeline: `algTextR` tries
`linCurveText`, then `radCurveText` (`y = root(p, n)`, `radDecideD_spec`), then `swapCurveText`,
`monicCurveText`, and only then `algText` (`algDecide`, the general-curves decider of
`decideTotal_decides`). f021 `1/(x y)`, `y³ = −x³ + 2x² − 2x + 2`, is a radical curve: the
reading `1/(x ∛(…))` is decided N by `uDecideS` in 30 s (both modes; the survey's 25 s limit cut
it). Profile (`sample` at 12–20 s): `CPoly.integrateRational`/`hermite` and `Kron.basisL`
multiplications inside `Sup.hypMobFront` (`mobData`, the Möbius front end) and `Sup.torsSearch`
(`supPrincipalC`, `colsNF`). f002 `1/((x+2)(y+1))`, `y² = 3x⁴ + …`: `radCurveParts` runs more
than 10 min (killed); `--witness` (which runs `algText` first) ran more than 3 min on both before
it was stopped, so routing these to `algDecide` would not help. What is missing is speed of the
torsion search on genus-1 curves over number fields (degree 4 for f002's poles), not wiring.
f040 `y·exp(x)/y`, f059 `y·log(x)/y` are generator artefacts (not rational in x, y; refused as
unsupported, as documented).

## a167: two different radicals, asin/acos beside another radical, two conics, roots beside a sine

### Proved readings

* `Mixed/MonoFresh.lean` (namespace `Uni.MF`). `fl` splits a product into a rest and a list of
  `((n, a), k)` (`root(n, a)^k`); `N = lcmL`, `contr`/`grp` gather the exponents `k N/n` per
  radicand, `radA = ∏ a^{C mod N}`, `corr = ∏ a^{C div N}`, `fresh = root(N, radA)`. `mfBase e =
  rest · corr · fresh`, `mfRun D e = D (cl (mfBase e))` when `fresh ∉ e.nodes` and the roots are
  removed (`zOK`). `mfRun_spec`: for `UOK D` the answer is the decision for `e`: the value of the
  fresh node is `prodR ρ L · corr⁻¹`, an `N`-th root of `radA` (`prodR_pow`), set with
  `Function.update`; `realizes_congr`/`gen_congr` move the semantics, `zsum_spec` removes the old
  roots. No branch hypothesis (the fresh node is not in the input).
* `Mixed/EulerG.lean`: `eulerRead c a₀ e` (the checks of `uDecideEuler`), `eulerG D c a₀ e =
  (eulerRead c a₀ e).bind D`, `eulerG_ok : UOK D → UOK (eulerG D c a₀)` (the proof of
  `uDecideEuler_spec` with `D` in place of the fixed decider).
* `Uni.SH.shD_ok` (a160) was already proved for any `D`; the CLI now passes the chain.
* All: `[propext, Classical.choice, Quot.sound]` (axioms.txt).

### CLI routes (`CLI/Parse.lean`)

* `a167Early` (before a162's early readings): `a167MonoText p true` — purely algebraic, at least
  three radicands, `N = 2`, `deg radA ≤ 6`.
* `a167Late` (after a164Late, only when no decision): `a167MonoText p false` (≥ 2 radicands, no
  trig, `deg ≤ 6`), `a167EulerText` (`root(2, x² + c)` inside another node), `a167SinhText`
  (`p.a160Asinh`, ≤ 3 exponential nodes, `Uni.SH.cands`/`ok`, then the chain on `newE`),
  `a167TrigSplitText` (trig arguments, ≥ 2 radicand groups, 2..40 terms, every group decided
  elementary, numeric agreement at 6 points), `a167KumText`.
* `a167KumProp`: `a167UExp` multiplies out, `a167Term N` gives (class key = radicands with
  `C mod N`, coefficient `R · corr` as `RF`, `y`, `A`); per class `a167RischZ N A r` solves
  `NA(P′d − Pd′) + A′Pd = NA·n·d` for `deg P ≤ deg n + deg d + 1` (`CPoly.linSolve`).

### Not decided, and why

* r106 `(3x + 2)^{3/2}/(7x + 5)^{7/6}`: the fresh radical `y⁶ = (3x+2)³(7x+5)⁵` (genus 0 after
  `t = (3x+2)/(7x+5)`: `t^{3/2}(3 − 7t)^{-7/3}` is decided N in 11 ms) — the chain's Chebyshev
  case 3 for non-coprime orders runs > 25 s on the untransformed radical. Missing: a proved
  Möbius change of variable `t = (ax+b)/(cx+d)` for two linear radicands followed by
  `uSearchAns`.
* g080 `(2x² + 3x − 1)^{1/5} (x³ + x² + x + 1)^{1/4}`: the fresh radical `root(20, A⁴B⁵)` (degree
  23) is "outside" the radical-curve deciders in 7 s; no proposal (likely N, a curve of high genus).
  Missing: a fast non-torsion certificate for superelliptic `y²⁰ = …` of that degree.
* r504 `√7 √x/(3 acos 5x + 2)`: after `x = cos(u)/5`, `√x = √(cos u)/√5` is not rational in
  `sin u, cos u`; the integrand is `√(cos u) sin u/(3u + 2)`, a log over the genus-1 curve
  `w² = cos u` (in `e^{iu}`: `w² = (T² + 1)/(2T)`). Missing: a decider for a logarithm-type
  monomial (`1/(3u+2)`) over a non-conic radical of `e^{iu}`.
* r507 `(3x+2)² atan(3x+2)/(9x²+12x+5)^{1/3}`: `L = 3x+2`, `∛(1 + L²)`; `L = tan u` gives
  `∛(cos u)^{-2}`, a cube root over the trig field (genus 1 in `T = e^{iu}`); same missing
  decider (cube roots, `KV` over the tangent level).
* g082 `√(2x+4) e^{√x} e^{√(2x+3)}`: after `w = √x`, `√(2w² + 3)`, `√(2w² + 4)` under `exp`: a
  genus-1 field (two conics) under two exponentials; the default mode times out (16 s), `--ref`
  is "outside". Missing: Risch for exponentials over a genus-1 base.
* f007 was decided (sinh reading + chain, N).
* `((x³ + 2)^{1/3} + x)/√(x² + 3)` differentiated: `a167KumText` finds and checks the
  antiderivative in 0.1 s, but only after the chain, which runs > 25 s (`--ref`) on it. Placing the
  proposal before the chain (tried) changes the certificate line of 28 existing vectors such as
  `√x/(3(x+1)^{2/3}) + (x+1)^{1/3}/(2√x)` (uDecideKA's full certificate replaced by the
  proposal check) and, under `--nocert`, their answers; so it stays last and the vector was not
  added. Missing: a cheap test telling which radical sums the chain answers quickly.

## Rerun after round a162–a169 (5514 vectors, 2026-12-18)

Rerun of the same 305 survey inputs × 4 modes (25 s limit, two jobs at a time on the Mac mini) on
the merged tree with `a162`–`a169` (`survey_merged.jsonl`). **No wrong answer, no mode disagreement
between E and N.**

| mode | E | N | decided / 305 | outside (`O`) | no answer (`U`) | timeout 25 s (`T`) | median | 90th pct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| default | 168 | 118 | **286** (a161: 261) | — | 18 | 1 | 0.13 s | 1.38 s |
| `--ref` | 167 | 117 | **284** (a161: 261) | 12 | 5 | 4 | 0.05 s | 0.58 s |
| `--total` | 167 | 118 | **285** (a161: 260) | 13 | 6 | 1 | 0.12 s | 1.63 s |
| `--nocert` | 165 | 118 | **283** (a161: 261) | 13 | 2 | 7 | 0.04 s | 0.42 s |

25 of a161's 44 default non-answers are now decided across the modes:
* `r500`, `r502`, `r506`, `r508`, `r509`, `r701` (`L = tan u` / `sinh t`, a163);
* `r702`, `r704`, `r705`, `r707`, `r709` (`atanh(tanh u) = u`, a163);
* `r110`, `r123`, `f051` (perfect-power / branch / exp-offset readings, a162);
* `r101` (`prodCheb`, a164);
* `f025`, `f044`, `f063`, `f082` (`asech`/`acsch` denominator reading, a168);
* `f018` (`exp(−u) = 1/exp(u)` beside sines, a169);
* `f007`, `g044`, `r124`, `r501` (`MonoFresh`, `sinh` + chain, `a167KumText`, a167);
* `f021` (`1/(x y) where y³ = −x³ + 2x² − 2x + 2`, N in 11.8 s, a166).

### The 19 remaining default-mode non-answers (17 genuine + 2 generator artefacts), ranked

1. **Genus ≥ 1 / high-index algebraic curves and `where` curves (4):** `c002` (cube root of quartic,
   16 s limit; `--ref` budget refusal 0.7 s), `g018` (fourth root of quartic, 16 s; `--ref` 0.6 s),
   `g040` (fourth root of sextic, 16 s / 25 s), `f002` (`1/((x+2)(y+1)) where y² = 3x⁴ + 2x² − x + 3`,
   25 s timeout).
2. **Empty real open domain — conflicting real radical / `acosh` domains (3):** `r111`
   `1/(√(2−2x²) √(x²−1))` (real only at `x = ±1`), `r700` `√(3−12x²)/acosh(2x)^{3/2}` and `r706`
   `1/((3−12x²)^{5/2} acosh(2x)^{3/2})` (real only at `x = 1/2`).
3. **Mixed height-3 towers / exponentials over a genus-1 base (4):** `g003`, `g017` (cube root over
   height-2 exp/log/radical tower), `g082` (`√(2x+4) e^{√x} e^{√(2x+3)}`), `g025` (speed of
   `GPoly.hermiteLoop` over height-2 log tower, 16 s / 25 s).
4. **Inverse trig beside a radical not rational in `sin u, cos u` (2):** `r504`
   `√7 √x/(3 acos 5x + 2)` (reduces via `5x = cos u` to `KX` over `T = e^{iu}` over `ℚ(i)(u)`),
   `r507` `(3x+2)² atan(3x+2)/(9x²+12x+5)^{1/3}` (reduces via `3x+2 = tan u` to `KR` over
   `T = e^{iu}` over `ℚ(i)(u)`).
5. **Two radicals of different orders (2):** `r106` `(3x+2)^{3/2}/(7x+5)^{7/6}` (16 s / 25 s;
   reduces via `w = √(3x+2)` in `uDecideMobG` to a degree-2 Chebyshev binomial), `g080`
   `(2x²+3x−1)^{1/5}(x³+x²+x+1)^{1/4}` (order-20 superelliptic curve of degree 23).
6. **Trigonometric functions of non-linear arguments (2):** `c005` `sin(e^{eˣ}) cos x`, `f036`
   `log(x) tanh(sin x)`.
7. **Generator artefacts, not rational in `x, y` (2):** `f040` `y exp(x)/y where …`, `f059`
   `y log(x)/y where …` (refused in 0.0 s as documented).
