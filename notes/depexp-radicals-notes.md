# Dependent exponentials with constant offsets; several radicals (a129)

Clusters 9 and 8 of `notes/survey120.md`. Binary before: the clone at main 861cdc9 (3542 vectors);
the survey inputs from `~/a120-survey/survey_in.txt` (Mac), run again on this binary (the survey
itself was run on an older one: 11 of the 99 cluster-8 inputs are decided by now).

## Cluster 9: exponentials of polynomials with constant offsets

### Diagnosis

`exp(2x − 1)` beside `exp(1 − 2x)`, `exp(x + 1)` beside `eˣ`, `exp(2x + 3)` beside `exp(3x)` and
`exp(2x/3 + 1/3)`: under `Realizes` each node is *any* solution of its equation, so the nodes are
`κᵢ ∏ exp(b_l)^{K_il}` with unknown nonzero constants `κᵢ`. The pow reading (`UP`, `pRun_spec`)
only takes integer multiples of one argument without offsets; `normDep` (default mode) works in
the function semantics and leaves the constant `e` as a node that the deciders refuse inside a
sum; `--ref` refused all of them ("outside the class"), the default mode said "no answer at
this bound". Even `exp(x + 1)/(eˣ + 1)` was refused in all four modes.

### What was there

`Mixed/UnifiedDepExpF.lean` (2198 lines) is in the workstation HEAD 861cdc9 but **not imported
anywhere, not hooked into the CLI, and absent from the Mac clones**. It builds unchanged on the
clone (12 000 linter warnings, no error, axioms `propext, Classical.choice, Quot.sound`). Its
pieces used here:

* `NodeMapPlan.sound`, `AffSplitPlan`, **`affSplitRun_ok`** (`UOK D → UOK (affSplitRun D P)`):
  `exp(aᵢ) ↦ exp(qᵢ) ∏ exp(b_l)^{K_il}` with fresh constant nodes, `U K = I` checked, in every
  realization `κᵢ = exp(aᵢ)/∏ v_l^{K_il}` is a nonzero constant;
* **`cstRootLiftList_ok`**: `L`-th roots of constant nodes adjoined in a finite extension of
  the constants (`AdjoinRoot`, `isElementaryExtension_of_finiteDimensional`);
* `ExpConstRel`, `ExpConstPlan`, **`expConstRun_spec`**, `uDecideDepExpCG_spec`: the constants
  read as integer powers of one transcendental `κ = exp(c₀)`, represented by a fresh node
  `log(q)` (transcendental under `Realizes`), towers over `ℚ(λ)` (`lamTowerDecide`).

Its own planners failed on most inputs (rational coefficients such as `2x/3 + 1/3` not
recognised, one constant per node even for the base, `cfPlan` unable to rescale `v⁻²`), and its
downstream chain (`cfChain` without the readings of the reference chain) was too weak or slow
(`cfChain` took 37 s on `1/(e^{−2x} ∛(e^{−2x} + 3))`, which `uDecideKFME` decides in 0.2 s).

### What is new (`Mixed/UnifiedDepAff.lean`, 416 lines)

* `daLatPlans`: the bases `b_l` are a `ℤ`-basis of the lattice spanned by the non-constant parts
  of the polynomial arguments (integer echelon form with its unimodular transformation: `U K = I`
  by construction, checked anyway by `AffSplitPlan.ok`), any number of directions, rational
  coefficients, both orientations; `daBest` orders them by the number of inverted exponentials
  inside roots and logarithms (a polynomial radicand in the base first).
* `daCfPlan`: the scalings of `ConstFactor.cfPlan`, solved also when the unknown scaling has a
  coefficient `k ≠ ±1` and the rest is divisible by `k`; `daLift` solves the same constraints
  over `ℚ` and returns the order `L` of the roots of the constants that makes them integral
  (`√(κ v⁻² − 3)`: `L = 2`). Both untrusted (`cfRun_ok` holds for every plan).
* `daBig` (**`daBig_ok`**): `uDecideKFME`, `uDecideSQ`, `uDecideRelXEWK`, `uDecideKapRel`,
  `uDecideRelB`, `uDecideRelX`, `twrRead uDecideKFM`, `cfChain`, `chainC` — the fast readings first.
* **`daDecide_ok : UOK (daDecide search cert)`**, `daDecide_spec`: no hypothesis beyond
  `Realizes` (the answer holds for every value of the constants).
* `daConstPlan?` (rational coefficients, `c₀` the rational gcd of the offsets) and
  **`daDecideH_spec`** (under `ExpConstRel c₀`: Hermite–Lindemann for `exp(c₀)`), used only when
  `daDecide` has no answer (the answer depends on the constants: `log(eˣ+1)/(e^{−x−1}+2)` is
  elementary for `κ = 2`).
* CLI: `a129Text` (route definition), last in the reference chain after `a126Text`, gated by
  `daGate` (two exponentials of polynomials, one with a nonzero constant term) and by the absence
  of sines/cosines. All four modes reach it (`--total` and the default through `refOr`).

### Survey cluster 9 (11 inputs), before → after (`--ref` / default, seconds)

| id | input | expected | before | after |
|---|---|---|---|---|
| 0721 | `log(log(x+2))/(eˣ e^{3/2−9x/2}+1)` | N | outside 0.2 / no answer at bound 1.4 | **N** 0.7 / N 1.0 (`daDecide`) |
| 0756 | `eˣ e^{x²−3x+1} exp(−e^{x²−2x})` | N | outside 0.1 / no answer 0.5 | **N** 0.2 / N 0.4 (two bases `x`, `x²−2x`) |
| 0771 | `(e^{3x}+e^{2x+3}) log(e^{2x/3+1/3}+3)` | E | outside 0.5 / no answer 1.2 | **E** 2.3 / E 4.9 (`daDecideH`, c₀ = 1/3) |
| 0958 | `log(eˣ+1)/(e^{−x−1}+2)` | N | outside 0.1 / no answer 0.6 | **N** 1.8 / N 2.7 (`daDecideH`, c₀ = 1) |
| 1238 | `e^{2x−1}/∛(e^{1−2x}+3)` | E | outside 1.2 / no answer 1.4 | **E** 1.1 / E 1.9 |
| 1271 | `e^{2x+1}/√(e^{−2x−1}+3)` | E | outside 0.4 / no answer 0.4 | **E** 0.3 / E 0.7 |
| 1287 | `√(e^{2−2x}−3) eˣ` | E | outside 0.2 / no answer 0.4 | **E** 0.3 / E 0.4 (roots of the constants, `L = 2`) |
| 0113 | derivative with `e^{x²+x+1}, e^{2x}, e^{3x²−2x−2}, e^{−x}` | E | outside / no answer | unchanged: two directions, the constants stay inside sums (no uniform decider; `ExpConstPlan` has one base) |
| 0340 | `√3 (…) √(x²) …exp(√(x+2)) log(log x+3)` | E | outside / refused | unchanged (√(x²), exp of a radical, log of log) |
| 0539 | `(√2(−2x−1)(sinh(x−2)+1) + 4√(−x²−x+1) cosh(x−2))/(2(sinh(x−2)+1)√(−x²−x+1))` | E | outside / refused | unchanged: needs the split of the fraction **with the cancellation of `sinh(x−2)+1`** (a nonzero test); the two cancelled terms are decided separately already |
| 1074 | `√2 √x cosh(eˣ)` | N | outside / refused | unchanged: `√x cosh(eˣ)` itself is outside `--ref` (reading `x = u²` with dependent `exp(±eˣ)`) |

7 of 11 closed in all four modes (the other 13 survey inputs with such exponentials keep their
answers: `survey` run `after_gate.jsonl`, 20 inputs, no answer changed; 0442 now refuses in 4 s
instead of 0.7 s).

### 41 generated inputs (`gen9.py`, `vec9.txt`; 26 E, 15 N)

Before: `--ref` 23/41, default 28/41 (`(eˣ+e^{x+1})/x`, `x eˣ/(e^{x−2}+1)` … were already decided;
`exp(x+1)/(eˣ+1)`, `x e^{x+1}/(eˣ+1)`, `x/(eˣ+e^{x+1}+2)`, `e^{3x}/(e^{x+2}+1)`,
`e^{x/3+1}/(e^{x/3}+2)` … were not). After: 41/41 in each of the four modes, slowest 3.7 s
(`--total`, 0771's twin). E checks: sympy derivatives, or an antiderivative checked numerically
(`verify9b.py`), or a substitution to a binomial differential (Chebyshev). N arguments: the
Risch equation `y′ + y = c/x` (Ei), residues depending on `x` (dilogarithms), `y′ + 2x y = 1`
(erf), in `gen9.py`; where the answer depends on a constant (`(eˣ + e^{x+1})/x` vanishes for
`κ = −1`) the vector is about the real functions and the tool answers through `daDecideH`.

### Still open (cluster 9)

* Constants inside sums in the `Realizes` semantics (`cosh(x+1)/(eˣ+1)`): decided only under
  `ExpConstRel`; a uniform decider would need the answer for every value of the constants
  (a decider over `ℚ(κ)` plus the finitely many special values).
* Several directions with offsets (0113): `ExpConstPlan` with several bases.
* `√2` inside a sum with other radicals (0539, 0340, 1074): the fraction split with
  cancellation (a nonzero test of the cancelled factor in every realization), `√(x²)`, and the
  reading `x = u²` beside dependent `exp(±eˣ)` in `--ref`.

## Cluster 8: several different radicals

### The normalisations to one radical are already in the library

On 43 textbook shapes (`gen8.py`, `vec8.txt`: `1/(√(x+1)+√x)`, `1/(√(x+2)+√(x−1))`, `√x+√(x+1)`,
`∛x√x`, `√(x+1)∛(x+1)`, `x√(x+1)√(x−1)`, `1/(√x√(x+1))`, `√x/(1+∛x)`, `1/(√x+∜x)`,
`√(1+√x)`, `√(x+√(x²+1))`, `√x/√(x³+1)`, `√x√(x³+1)`, `∛x+∜x`, three square roots, `√(2x+1)√(8x+4)`,
derivatives of products of two radicals; N: Chebyshev binomials `√x∛(x+1)`, `∛x√(x²+1)`,
`√x(x+1)^{1/5}`, …, `√x√(x+1)√(x+2)`, `√x+√(x³+1)`, `√(x³+1)√(x³+2)`, `1/(√(x³+1)+√(x³+2))`)
the binary before this work already answers **43/43 in `--ref` and the default mode** (41 of them
under 1.5 s): products of radicals of one order (`pSig`, `uDecideProd_spec`), radicals of one
radicand as powers of one root of index `lcm` ("radicals of one radicand read as powers of one
root"), coprime indices merged, the conjugate of `1/(√p+√q)` and independent square roots split
by conjugation (`KumBiquad.biquad_spec`, `hasElementaryIntegral_quadratic_split`), radical
normalisation (`UnifiedRadNorm`), proportional radicands with both signs (`rootSgnQ_spec`),
nested radicals over a parametrisable conic. So no new normalisation closes any of the 99
survey inputs; none was added.

### The 99 survey inputs, classified (binary before; no change after)

| group | n | before (`--ref`/default) | what it needs |
|---|---|---|---|
| A `1/(√p + √q)`, `deg q ≥ 3` | 13 | 13 timeouts | the conjugate split exists; the part `√q/(p − q)` is a curve of genus ≥ 1 with poles at the roots of `p − q` (degree 3–6): the torsion test in that number field (cluster 3 speed) |
| B `√p √q`, same index | 5 | 4 timeouts, 1 outside | merged by `pSig` into one radical of degree 6–8: cluster 3 speed; 1222 has a square factor in one radicand (merge after the radical normalisation) |
| C coprime indices, degrees ≥ 2 | 8 | 5 refused, 2 timeouts, 1 N | one root of index 6 of a radicand of degree ≥ 12: refused by size; a Trager step on that superelliptic curve |
| D one radical (not several) | 19 | 12 timeouts, 7 N | cluster 3 (random coefficients, degree 4–6) |
| E nested `√(a + √q)` over `ℚ(x)` | 21 | 21 refused | inner curve of genus ≥ 1 (cubic/quartic) or a conic without rational point: the field is one curve `(w² − a)² = q` of degree 4 in `w` — Trager on a plane curve (`algDecide`; the `where` front end takes > 20 s on `(y² − x)² = x³ + 1`), or Euler with `√a` (cluster 10) |
| F two algebraic levels over `exp`/`log` | 16 | 16 refused | towers with two algebraic levels over transcendental ones |
| G derivatives with several radicals (E) | 14 | 13 refused, 1 E | the E side by an antiderivative proposal on the compositum (`towerProp` + check), several algebraic constants (`3^{1/5}`, `2^{1/3}`) |
| H other | 3 | 2 N, 1 refused | `asinh(asin(quadratic))` |

Genuinely two independent algebraic generators (`√(x³+1)√(x³+2)` is merged; `√(x³+1) + √(x³+2)`
splits by conjugation; but `√(x+√(x³+1))`, `√p ∛q` with large degrees, a radical over another
radical over `log x`) need Trager's algorithm on the compositum: a primitive element `w` with its
minimal polynomial `F(x, w)` (checked), an integral basis of `ℚ(x)[w]` at the finite places and at
infinity, the Hermite reduction on that basis and the residue/torsion test on the curve `F = 0`
(genus ≥ 1, divisors over a number field). Not attempted.

## Files

`gen9.py`, `vec9.txt`, `gen8.py`, `vec8.txt`, `verify9b.py`; runs `before.jsonl` (99 + 11 survey
inputs, binary before), `before9new.jsonl`, `before8new.jsonl` (generated inputs, binary before),
`after9b.jsonl`, `after8new.jsonl`, `after_gate.jsonl` (binary after, four modes).
