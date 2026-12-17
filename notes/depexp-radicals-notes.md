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

## Cluster 8 continued: a root over a conic, two square roots with poles (a137)

### What was missing

* **Nested roots over a conic** (group E, inner radicand quadratic): `√(x + √(2x² − 3x − 3))`,
  `√(√(−x² − 2) + 3)` were *outside the class* (several different radicals). The conic
  `y² = q` has no rational point in these inputs, so the conic routes (`conPDecide`, Euler) do
  not apply, and the Euler route `uDecideEuler` takes only `q = x² + c`.
* **Two square roots with poles** (group A, `1/(√p + √q)`; group B, `√p √q`): the split over the
  three quadratic subfields existed (`biquad_specG`), but its parts were decided only by Kummer
  certificates (`biquad_spec`, `uRun (.biquad …)`), which do not exist for a part of genus ≥ 1 with
  poles; the rest of the chain then spent 20 s (the torsion oracle over the field of the poles).
  The parts alone are often fast for `uDecideORX`: `√(−x³ + 3x² + 2x + 3)/(x³ − 2x² − 5x − 6)` is
  *not elementary* in 0.15 s.

### What is new

* `Mixed/UnifiedNestQ.lean` (859 lines). For `y = √q`, `q = a₂x² + a₁x + a₀` (`a₂ ≠ 0`) and
  `w = ⁿ√(ℓ₀ + ℓ₁x + c y)` (`n ≥ 2`, `c ≠ 0`; the radicand recognised as `P(x) + C(x) y` by `linY`,
  `linY_val`), the curve `(wⁿ − ℓ₀ − ℓ₁x)² = c²q(x)` is **of degree two in `x`**:
  `A x² − B(w) x + C(w) = 0`, `A = ℓ₁² − c²a₂`, `B = 2ℓ₁(wⁿ − ℓ₀) + c²a₁`, `C = (wⁿ − ℓ₀)² − c²a₀`.
  - `A ≠ 0`: `s = 2Ax − B(w)` has `s² = Δ(w) = B² − 4AC` (degree `2n`), `x = (B + s)/(2A)`,
    `y = (wⁿ − ℓ₀ − ℓ₁x)/c`; the integrand (any rational expression in `x`, `y`, `w`; no other
    node) is read in `w` (`nqSig`, `nqSig_val`, `nqSig_nodes`), times
    `dx/dw = 2n wⁿ⁻¹ y/(2ℓ₁y + c q′(x))`, the derivation rescaled (`hasElementaryIntegral_rescale_iff`)
    and handed to any `UOK` decider: **`nqRun_ok`**. `y ≠ 0`, `w ≠ 0`, `2ℓ₁y + c q′(x) ≠ 0` from
    `x′ = 1`: a quadratic polynomial with a nonzero coefficient does not vanish at `x`
    (`quad_ne`, `quad_ne'`, differentiate twice).
  - `A = 0` (`√(x + √(x² + 3x + 3))`, `∛(2x + √(4x² − 1) − 1)/x`): `x = C(w)/B(w)`, the field is
    `ℚ(w)` (**`nqRun0_ok`**; the non-vanishing of `w`, `B(w)`, `dx/dw` checked on the rational
    coefficients, `nqChk0`, `nz3`: `B(w) = 0` would give `c⁴ disc q = 0`).
  - **`nqDecide_ok : UOK D → UOK (nqDecide D)`** (candidates by `nqFind`, untrusted).
* `Mixed/UnifiedBiquadU.lean` (269 lines). `eeU` (a tree in `x`, `y` read as a unified
  expression with `y = √p`), `rawU D` (plus `0 · √p`, for the generation; a syntactically zero part,
  `eeZero`, is elementary: the third part of `1/(√p + √q)` is zero, and the one-radical deciders
  ran 20 s on `0 · √(pq)`), **`rawU_sound : UOK D → RawSound (rawU D)`**, **`runBiquadU_ok`**
  (`biquad_specG` with the three parts by `rawU D`); `uDecideKA_ok` (the `UOK` form of
  `uDecideKA_spec`), `bqPartD = uDecideKA, then uDecideORX`, **`bqPartD_ok`**.
* `CLI/Parse.lean`: `nestQText` (`D = bqPartD`, then `chainC` on an expression without nodes, the
  `A = 0` case, `gateD`), `biquadUText` (`runBiquadU bqPartD`; gate: two square roots of
  polynomials and no other node, and after the rationalisation (`norm4`) a denominator with
  roots, or the product part alone — elsewhere the routes below are faster on elementary parts:
  `bqPartD` took 4–20 s on three derivatives that `uDecideS` decides in 0.1 s), `a137Text`, called
  right after `relPE` in `refTextE` (the gates are syntactic and cheap).
* Axioms (after the last rebuild): `nqRun_ok`, `nqRun0_ok`, `nqDecide_ok`, `quad_ne'`,
  `linY_val`, `rawU_sound`, `runBiquadU_ok`, `bqPartD_ok`, `uDecideKA_ok`, `eeZero_val`:
  `[propext, Classical.choice, Quot.sound]`.

### Survey cluster 8 (99 inputs), before → after (`--ref` and default identical)

| group | n | before | after |
|---|---|---|---|
| A `1/(√p + √q)` | 13 | 13 timeouts | **5 N** (1151, 1154, 1163, 1185, 1223, 0.2–0.5 s); 8 timeouts |
| B `√p √q` | 5 | 4 timeouts, 1 outside | **3 N** (1168, 1188, 1195, 0.1–0.2 s); 1144 timeout, 1222 outside |
| E nested over `ℚ(x)` | 21 | 21 refused | **2 N** (0804, 1218, 0.07 s); 19 refused |
| others | 60 | 12 decided | unchanged |

Total 12 → 22 decided, no answer changed. Left:

* **A (8), B (1144)**: a part `√q/(p − q)` with `q` of degree 4–6 and poles at the roots of a
  quartic or quintic `p − q`: `uDecideKA` finds no antiderivative and `uDecideORX` runs > 20 s
  (the decision over the field of the poles, degree 4–5, times the field of the branch values).
  Needs the cluster-3 speed of the torsion test with poles in a number field, not a new reading.
* **E with a cubic or quartic inner radicand** (0820, 0864, 1173, 1192, 1204, 1211, 1212, 1227,
  1230): the curve `(w² − L)² = q(x)` is of degree `deg q ≥ 3` in `x`: no reading as one radical.
  This is Trager on a plane curve of degree 4 in `w` (genus ≥ 2): a primitive element is already
  there (`w`), so what is needed is the integral basis of `ℚ(x)[w]` at the finite places
  (`w⁴ − 2Lw² + L² − q`, ramified over the roots of `q` and of `L² − q`) and at infinity, Hermite
  reduction on it, and the residue/torsion test on that curve (divisors over a number field).
* **E over a conic with poles in `w`** (1179 `√(x + √(2x² + 3x − 3))/x`): the reading works, the
  pole `x = 0` becomes two places `w⁴ = −3`-type over a quartic field, where `uDecideORX` and
  `uDecideKA` give no answer; 1225 (`√(−x²)` with `disc = 0`) is outside the gate.
  nq07 (`d/dx[√(2 − x + √(1 + 2x − 2x²)) √(1 + 2x − 2x²)]`) is read but not decided in `--ref`
  (the default mode decides it).
* **C (coprime indices), D, F, G, H**: unchanged (see the table of a129); `nestXCertN` on the 12
  derivatives of group G finds no certificate (0.1–1.8 s each).
* **Genuinely independent generators of genus ≥ 1** (`√(x + √(x³ + 1))`): Trager's algorithm on
  the compositum: a primitive element with its minimal polynomial `F(x, w)` (checked), an integral
  basis at the finite places and at infinity, Hermite reduction on that basis, then the
  residue/torsion test on `F = 0`. (`√(x³+1)√(x³+2)`, `√(x³+1) + √(x³+2)`,
  `1/(√(x³+1) + √(x³+2))` are not of this kind: the biquadratic split decides them, 2–4 ms.)

### 119 generated inputs (`gen/gennq.py`, `gen/genbq.py`; 71 E, 48 N)

* 69 nested (index 2 and 3; `A ≠ 0` and `A = 0`; 45 E as derivatives or genus 0, 24 N: the
  `w`-reading pole-free with `Δ(w)` even, squarefree, the Hermite remainder `c₀ + c₁w + c₂w²` with
  `(c₀, c₂) ≠ (0, 0)`): before 12/69 (`--ref`), 57/69 (default); after 69/69 in both, ≤ 0.3 s in
  `--ref`.
* 50 two square roots (26 E derivatives, 24 N: `R√p + P√q` with `q` a squarefree cubic and a
  nonzero Hermite remainder; `1/(√(q + c) + √q)`; `√p √q` with `pq` a squarefree cubic): all
  decided before; after, 29 by the new route in `--ref`, `--ref` total time 22.5 s → 10.6 s
  (slowest 8.2 s → 1.9 s).
* Independent checks (`gen/verify.py`): E by sympy differentiation at random complex points; N by
  the stated reductions, the `w`-reading itself checked numerically (`s² = Δ(w)` and
  `G(w) = f(x) dx/dw` at a random point).

* Dropped from the test file: `x√(x³ − 2x − 1) + √(3x − 2)/2` and `x√(2x³ + x² + 2x) + √(2 − 3x)`
  (both N, 0.08 s in `--ref`, ≤ 4 s default): **no answer in 60 s with `--nocert`** although each
  term alone takes 0.04 s. The a137 routes do not see them (no quadratic radicand; the biquadratic
  gate wants a denominator with roots or the product alone), so this is a gap of the `--nocert`
  chain for sums `f(√p) + g(√q)` (term-wise splitting is reached only through the certificate
  search). Likely fix, not done: let `biquadUText` accept constant denominators when
  `search = false` (the split decides each part), then re-run the four modes.
* The `--ref` timings above (22.5 s → 10.6 s) include these two.

### Benchmarks (final binary, `tests/integrals.txt` + the 121 a137 vectors before the two were dropped)

* default: ok 4148, wrong 0, timeout 0; no status or answer changed vs `baseline.txt`; new
  vectors max 4.07 s.
* `--total`: ok 4147, wrong 0, timeout 1: the vector in flight while the run was paused under
  load 30+ (`SIGSTOP`), re-run alone: N in 5.08 s (baseline 5.37 s); nothing else changed.
* `--ref`: ok 4148, wrong 0, timeout 0; no change vs `baseline-ref.txt`; new vectors max 1.22 s.
* `--nocert 60`: ok 4146, wrong 0, timeout 2 (the two dropped vectors above); no change vs
  `baseline-nocert.txt`.

### Files (a137 scratch)

`UnifiedNestQ.lean`, `UnifiedBiquadU.lean`, `Parse.lean`, `RischTragerBronstein.lean`, `a137.diff`,
`orig/`, `gen/` (`nqlib.py`, `gennq.py`, `genbq.py`, `verify.py`, `vecnq.txt`, `vecbq.txt`),
`newvectors.txt`, `newvectors-checks.tsv`, `allin.txt` (survey + generated), `runs_*.jsonl`
(before: the main binary; after2: the final binary), `b_*.out`, `axioms.txt`.

## Sums `f(√p) + g(√q)` without certificates (a142)

### The gap

a137 dropped `x√(x³ − 2x − 1) + √(3x − 2)/2` and `x√(2x³ + x² + 2x) + √(2 − 3x)` from the test file:
N in 0.08 s with `--ref`, ≤ 4 s in the default mode, no answer in 60 s with `--nocert`, although
each term alone takes 0.04 s (`uDecideORX` on the elliptic part, `uDecideMob` on `√(3x − 2)`).
The cause is the order in `refTextP` (a127): the parts of a sum are tried first only when their
kinds of nodes differ (`kindSig`); for two groups of radicals (`[[2], [2]]`) the whole expression
goes first, and its fast decision in the other modes comes from the certificate search
(`uDecideS` with the tool's search). Under `--nocert` (`refText s false false`) the whole runs
through the total deciders, which do not finish on the compositum of the two square roots.

### The change (`CLI/Parse.lean`, `refTextP`, one line)

```
if sigs.any (· != sigs.headD []) || (!cert && sigs.all (· == [2])) then  -- parts first
```

Without certificate data, a sum whose groups (`termGroups`: terms without common nodes) all have
only radicals is decided part by part first (`termwiseRef`: elementary when every part is, not
elementary when exactly one part is not; `termwise_not`, `termwise_el`, `hei_iff_steps`), and the
whole only when the parts give no answer (two non-elementary parts, a part without answer).
The other modes are unchanged (the whole first, where the certificate search makes it fast).
a137's suggestion (a constant denominator in `biquadUText`) was not needed: the split of
`termwiseRef` is finer (any number of parts, any decider of the chain on each part) and proved.

### Measurements (`--nocert`, 60 s; 20 generated sums, `gen/gen1.py`: 10 E derivatives
`d/dx[r₁√p] + d/dx[r₂√q]`, 10 N `r√p + P√q`, `p` linear, `q` a squarefree cubic with a nonzero
Hermite remainder of `P√q`)

| | before (main binary) | after |
|---|---|---|
| 10 E | E, 25–74 ms | E, 5–11 ms |
| 10 N | 4 N (9 ms – 1.6 s), **6 timeouts** | 10 N, 1–3 ms |
| a137's two | 2 timeouts | N, 2 ms each |

`--ref` and the default mode are unchanged on these (`--ref`: E 25–72 ms, N 11 ms – 1.6 s).
Independent checks: E by sympy differentiation of the stated antiderivative at random points
(`gen/verify.py`); N: the part `P√q` on the elliptic curve `y² = q` has a nonzero Hermite
remainder `c₀ + c₁x` over `y` (a nonzero class of the first and second kind, no residues), so it
is not elementary, while the part in `√p` (`p` linear) is: exactly one part is not elementary.

Left: sums with two non-elementary parts in different radicals (`√(x³ + 1) + √(x³ + 2)`: the parts
give no answer, the whole goes to the total deciders); sums whose radicals share a node.

Benchmarks: see §25e of `notes/tangent-level-design.md` (the four modes, 4517 vectors, all ok, no
change against the baselines; `--nocert`: no baseline vector slower by more than 1 s with the
parts tried first).

## a143: the radical leftovers of a137 and a135 — an ansatz on the compositum, a quartic part with a rational point

### What was missing

* **Group G** (derivatives with several radicals, 12 survey inputs) and the elementary half of
  **group E** (nested radicals): *outside the class*. No decider takes nested radicals with a
  non-conic inner radicand or several algebraic constants; the tool's tower search (`towerProp`,
  products of all generator factors, truncated at 250/600) loses the needed term, and its
  proposal is not used in `--nocert`.
* **Group A** (`1/(√p + √q)`, `q` quartic or quintic): the part `√q/(p − q)` (genus 1 or 2) has
  poles at the roots of the quartic `p − q`, over a field of degree 4 (8 with ordinates); the
  full decision (`uDecideQ4E`, torsion over that field) does not end in 20 s.

### What is new

* `Mixed/UnifiedAntiProp.lean` (namespace `Uni.AP`, untrusted search; `Uni.apDecide`). The ansatz
  `F = ∑ cₖ m xʲ/(Dₙ Dₖ)`, `L = ∑ cⱼ log Dⱼ`:
  - monomials `m` in the nodes: exponents in `{−1, 0, 1}` with at most two nonzero (`monosA`),
    `0/1` subsets (`monosC`), the full radical basis `∏ rᵢ^{kᵢ}`, `0 ≤ kᵢ < nᵢ` (`monosB`);
  - `Dₙ`: the polynomial denominators of `e` with multiplicities lowered by one (`dn1`) or as is
    (`dn2`); `Dₖ`: a repeated non-polynomial denominator (`dfs`, e.g. `(√(x²+3x+3) + 3)`);
  - stages of growing size (`stages`: `A × [1]`, `A × x^{0..3}`, `A × xʲ/Dₙ`, `C × xʲ/Dₙ × Dₖ`,
    `B × xʲ/Dₙ`), at most `maxU = 320` unknowns, at most 8 nodes;
  - values at random points modulo a prime (`nodeTab`: a root of the value of the radicand,
    `rootP` — gcd with a random root of unity, else powers and Tonelli–Shanks `tsSqrt`; the
    derivative of a root `w a′/(n a)` by dual numbers `D2`); the prime `primeFor`: `p = K t + 1`
    with `K` the lcm of the indices of the constant radicals (so `∛2`, `⁵√3` have all their
    conjugates mod p and the columns stay independent) and their radicands residues; when too few
    points have values (`√(−x²)` needs `−1` a square), the second prime `P1 ≡ 1 mod 8`;
  - 48·(n + 8) tries for n unknowns (0271: `⁵√x` has a value at one point in five);
    `gauss`, rational reconstruction (`ratRec`, bound 30000).
  - **`apDecide_ok : UOK apDecide`**: each proposal is checked by `RTX.rtDecidePR`
    (`rtDecidePR_ok`); *elementary* only.
* `Mixed/OneRadPt.lean`: `OneRad.ptsQ` (rational points `(s₀, β)` of `y² = q` with
  `s₀ ∈ {n/d : |n| ≤ 6, d ≤ 4}`, roots first), **`quartPtD_ok : UOK quartPtD`** (a squarefree
  quartic radicand: `quartAtRun uDecideSHP s₀` for at most three points; `quartAtRun_ok`,
  `SHP_ok`), `bqPartP = orD uDecideKA (orD quartPtD uDecideORX)`, **`bqPartP_ok`** (a first
  version with `quartPtD` before `uDecideKA` took a derivative with `√(x² − x) √(x² − 2x + 2)`
  from 0.16 s to minutes in `--ref`: `quartPtD` is slow on that elementary part).
* `CLI/Parse.lean`: `a143Text` (gate: a root among at most 8 nodes; `apDecide`), last in
  `refTextE` (after `a135Text`); `biquadUText` and `nestQText` use `bqPartP` instead of `bqPartD`.
* Axioms (after the last rebuild): `apDecide_ok`, `quartPtD_ok`, `bqPartP_ok`:
  `[propext, Classical.choice, Quot.sound]`.

### Survey cluster 8 (99 inputs), before (a137 final) → after, `--ref` and default

22 → 35 decided. G: 0208, 0232, 0245, 0258, 0271, 0292, 0323, 0514 E (0.1–1.5 s `--ref`, up to
4 s default); 0823 N (the sum: `√(−x³ + 3x)` not elementary, the nested term elementary by
`apDecide`); E: 1225 E (`√(x + √2 √(−x²))/x`, 0.06 s); A: 1153, 1214, 1228 N (0.1–0.4 s, were
20 s timeouts).

### Generated inputs (`gen/genG.py`, `gen/genE.py`, `gen/genA.py`; final binary, `--ref`)

* 35 derivatives with several radicals: 21 newly E (0.04–0.3 s), 12 already E, 2 time out in
  earlier routes before and after (g16 `√q₂ ∛q₃ + r(x)`, g24 `√5 √(A/B)/(2(√s + 3))`).
* 8 nested square roots, inner radicand a constant times a square: 5 E, 3 outside (an
  antiderivative with an arctangent/logarithm of a non-denominator: e02, e03; e06 not found).
* 30 `1/(√p + √q)`, `q` a quartic with a rational root, `deg p ≤ 2`: 28 N (0.14–0.95 s), 2 time
  out (a13, a22; `uDecideSHP` gives no answer); all 30 timed out before. Independent evidence for
  N: the loop integral `L` of `√q dx/(q − p)` around two roots of `q` (trapezoid rule, the branch
  followed, two step counts agreeing to 30 digits) has no integer relation with the residues
  (PSLQ, 60 digits, coefficients ≤ 10⁶; `gen/periodN.py`; positive control `gen/control.py`:
  `dlog(y + x²)` gives integers).

### Benchmarks (final binary, `tests/integrals.txt` + the 65 a143 vectors: 4509 vectors)

Loaded Mac (three other agents), one mode at a time, load below 14 at each start:
default 1830.2 s, `--total` 1942.1 s, `--ref` 1024.5 s, `--nocert` (60 s) 958.1 s; all
`ok 4509, wrong 0, timeout 0, no answer/rejected 0`; no status change against `tests/baseline*.txt`;
the slowest `⁶√(2x⁶ + 1)` (6.7–7.2 s); the a143 vectors at most 4.04 s (default, `--total`: the
4 s antiderivative search of the default path), 0.84 s (`--ref`, `--nocert`).

### Open (precise leftovers)

* **Group A** still timing out: 1141 (`q` quintic, genus 2: no cubic model), 1146 (the twist
  `kapNRun` + `quartAtRun` gives the cubic model, `uDecideSHP` no answer at cap 8 or 16), 1187
  (`quartPtD` decides its genus-1 part *not elementary* in milliseconds, but the other radicand
  `x⁴ − 3x² − 2x = x(x + 1)²(x − 2)` is not squarefree, so `biquadRunG` refuses the split: taking
  the square factor out first, `(x + 1)√(x(x − 2))`, would decide it; a139's `PE.simpRad` does that reading), 1203, 1208 (not examined); 1179
  (poles in `w`, the same problem over the quartic field). Why `uDecideSHP` gives no answer on
  1146 and on a13/a22 was not analysed.
* **Group E, not elementary side**: reading the outer root as one radical over the inner curve
  (KB base curve when `q` has a rational parametrisation) is *not* implemented; `apDecide` covers
  only the elementary inputs whose antiderivative lies in the field of the nodes (plus logarithms
  of denominators).
* **Group G** not decided: 0378 (`F = √((eˣ + 3)^{1/3} √(log x + 2) + 2)`) and 0387
  (`∛((√(log x + 3) + 3 log(x + 3) + 6)/(log(x + 3) + 2))`): the right `F` is proposed but the
  checker refuses: `dnf F` / `nf4 e` fail (a radicand in transcendental atoms has no nonzero
  certificate: `nzE` is derivative-based; a norm certificate `P·Z ≡ Q` would do); 0402, 0442,
  0464 (trigonometric / dependent exponentials: `e^{2x}`, `eˣ` take independent values in the
  evaluation; `rtDecidePRD` with `normDep` first would be the route).
* **Item 4** (`atan(exp(x))/√x`, `x^{1/4} atan(eˣ)`, `e^{−√x} atan(eˣ)`): not started.
* Antiderivatives are not printed by `a143Text` (`rtDecidePR` gives the decision; a
  `[certified antiderivative: …]` line would need a theorem `rtCheckE` ⇒ `F′ = e − L`).

## a146: the printed antiderivative of a143's ansatz, dependent exponentials, genus-2 parts; what is left of cluster 8

### 1. The antiderivative of a checked proposal (`Mixed/UnifiedAntiPrint.lean`)

`apDecide` (a143) answered *elementary* only. Its checker `rtCheckE e F 0 0 Ls` verifies
`e − L = q F′` in normal forms (`L = ∑ c D′/D`, `lgUE`), `q ∈ ℚ` the ratio of the cross
multiplication of `propG`. New:

* `RTX.propQ`, `RTX.propG_valQ`: that ratio, explicit;
* `RTX.axQG nz fl e F : Option ℚ` (the check of `axCheckE` with `R = T = 0`, for any nonzero test
  `nz` and atom list `fl` with soundness `NZSound nz`, `FLSound fl`), **`RTX.axQG_eq`**:
  `e = (q F)′`; `RTX.lgUE_val`: `val L = ∑ c D′ D⁻¹`;
* `RTX.rtQG nz fl e F Ls`, **`RTX.rtQG_eq`**: `e = (q F)′ + ∑ c D′ D⁻¹`; `RTX.rtQG_hei`;
  with `nz = nzE`, `fl = fListD · 1` the computation is that of `rtCheckE` (`nzE_sound`,
  `fListD1_sound`);
* `apAntiOf`, `apRun` (the stages, proposals and order of `apDecide`; a proposal passes as in
  `rtDecidePR`: `rtQG nzE`, else `rtDecidePN`): **`apRun_ok : UOK (apRun · |>.map (·.1))`**,
  **`apRun_anti`**: `apRun e = some (b, some (q, F, Ls))` ⇒ `val e = (q val F)′ + ∑ c (val D)′ (val D)⁻¹`
  for every `E` (field, characteristic 0, differential), `x′ = 1`, `Realizes x ρ e` (any choice of
  the roots).
* `CLI/Parse.lean`, `a143Text`: `apRun`; the antiderivative `q F + ∑ c log(D)` printed
  (`elementary; antiderivative:`, `[certified antiderivative: apRun_anti …]`).

On a143's 33 elementary vectors (default mode): 31 pass `rtQG nzE` (antiderivative available),
2 (the radicals of a rational radicand, `√((−8x² − 3x + 4)/(−x² − x + 1))`) only after
`rtDecidePN` (decision only: the proposal is checked on the normalized expression with the new
node `√(P H)`; the relation to the input's node lies inside `RNG.rnRun_ok`). In the default mode
the answer printed is the first complete one: 18 of the 33 now show apRun's antiderivative, 9 a
`Lev.spec` antiderivative of the full integrator, 4 the term-by-term decision (`refTextP` parts,
no antiderivative), 2 the `rtDecidePN` decision. Independent check of the printed antiderivatives
(`gen/checkanti.py`: `F′` at random complex points, principal branches on both sides, 40 digits):
18 + 5 (generated) checked, no mismatch.

### 2. Group G leftovers

* **0402** `(exp(x eˣ asinh eˣ))′` (and 0442, 0464): `asinh(eˣ) = log(eˣ + √(eˣ·eˣ + 1))` beside the
  input's `√(exp(2x) + 1)`: two forms of one radical; `normDep`'s plan check (`DepPlan.ok`, the
  last conjunct: kept nodes sent injectively) refuses them (`depOK = false`; the other planners:
  `gdepPlan?` none, `depAffPlans` 5–54 s). New: `PE.sqExp` (`exp(a)·exp(a)` read as `exp(2a)`, the
  same function), then `apDepRun = normDepRun apRun` (**`apDepRun_okF : UOKF apDepRun`**), when
  `apRun` gives no answer and there is an exponential node: **0402 E** in 1.2 s (`--ref`), 2.1 s
  (default). 0442 (`exp(3x − 2)` beside `eˣ`: an offset, not handled by `normDep`) and 0464 (nine
  nodes, over the gate of eight) remain.
* **0378, 0387** (a radicand in transcendental atoms): a **norm certificate** is proved
  (`RTX.conjZ`: the product of the other conjugates in one radical — `A − B y`, the adjugate row
  for a cube root, the odd powers negated for an even index; untrusted —, `RTX.normNZ`: `P Z`
  reduced known nonzero ⇒ `P ≠ 0`, at most two rounds; `RTX.nzN = nzE || normNZ`, `nzN_sound`;
  `RTX.fListN` radicals with a radicand known nonzero by `nzN`, `fListN_sound`;
  `RTX.rtDecideG`, `RTX.rtDecidePNG` (`UOK`)), **not wired**: on 0378 it reduces
  `(eˣ + 3)^{1/3} √(log x + 2) + 2 ≠ 0` to `64 − (log x + 2)³ (eˣ + 3)² ≠ 0` (checked by
  evaluation), and neither `nzE` nor `nzD` at depth 3 proves that polynomial nonzero (it needs the
  algebraic independence of `x`, `log x`, `eˣ`: two derivatives eliminate `log x`, then a
  polynomial identity in `x` alone; `nzT`'s eliminants `kls` do not find it); `apRun` with the
  certificate ran 98 s on 0378 (and > 115 s on 0387) without an answer. What would close them: a
  nonzero test for polynomials in `x`, `log a`, `exp b` (the structure theorem, or an elimination
  certificate `K P′ + L P` iterated to a polynomial in `x`).

### 3. Group A: genus 2 and the elliptic part over a field of degree 10

The part `√q/(q − p)` of `1/(√p + √q)` (`q` quintic, `deg p ≤ 2`) has its poles at the roots `α`
of the quintic `q − p` with ordinates `√p(α)`: the point lies over `ℚ(α, √p(α))`, degree 10.
a104's `uDecideSHP` (one pole at a time: the point's field `≤ 8`, a certificate prime below 5000
where `q − p` splits and `p` is a non-square at exactly one root, the torsion oracle over the
point's field) returns *none* at once (field too big), and the residues are not in `γ ℚ(α)`, so
a109's Mumford-pair route (`uDecideSHMu`, residues on one line) does not apply either. New:
`uDecideSHP10` (radicand of degree 3 or 5; field up to 10, certificate prime below 50000;
**`SHP10_ok`**), `bqPartQ = bqPartP, then uDecideSHP10` (**`bqPartQ_ok`**) in `biquadUText`:

| input | before | after (`--ref`, default) |
|---|---|---|
| 1141 `1/(√(−2x³+3x²+3x) + √(3x⁵−…+1))` | timeout | **N** 0.3 s / 0.5 s (the *elliptic* part `√p/(q − p)`, `p` cubic, decided first) |
| 1203 `1/(√(3−2x²) + √(2x⁵+3x⁴+3x²+x−3))` | timeout | **N** 1.6 s / 1.9 s |
| 1208 `1/(√(2−x²) + √(−x⁵+2x⁴+3x³−3x²−1))` | timeout | **N** 0.7 s / 0.9 s |
| 24 generated (`gen/genQ5.py`) | 24 timeouts (main binary, 25 s) | **22 N** 0.4–2.4 s; 2 timeouts (q10, q23) |

Independent evidence for N (`gen/periodN.py`, a143's loop period test: no integer relation
between the period of `√q dx/(q − p)` around two roots of `q` and the residues, PSLQ, 60 digits,
coefficients ≤ 10⁶): none for all 24 generated and for 1203, 1208 (`gen/periodQ5.out`).

Not decided: **1146** (`p` linear, `q` quartic without a small rational point: a143's twist +
cubic model, `uDecideSHP` no answer — not re-examined), **1144** (`√p √q`, cubic × quintic:
the product part is one radical of degree 8, genus 3), **1187** (a radicand with a square factor:
still a timeout in both modes), the Mumford-chain routes (a109/a111) were not needed for these:
they require residues on one line `γ ℚ(α)`.

### 4. Group E: the outer root over the inner curve

What exists: inner radicand quadratic (a conic): a137's `nestQ` reads `ⁿ√(ℓ₀ + ℓ₁x + c√q)` as one
radical over `ℚ(w)` (`Δ(w)` of degree `2n`); a143's `apRun` decides the *elementary* inputs whose
antiderivative is in the field of the nodes (plus logarithms of denominators). Inner radicand
cubic or quartic (0820, 0864, 1173, 1192, 1204, 1211, 1212, 1227, 1230): `y² = q` is of genus 1,
not rational, so there is no reading of `√(a + y)` as one radical over `ℚ(t)`; the compositum is
the plane curve `(w² − a)² = q(x)` of degree 4 in `w`, a double cover of `y² = q` branched at the
zeros of `a + y` of odd order and at the poles of odd order — for `q` cubic and `a = x` or a
constant: the three zeros of `a + y` and the point at infinity (pole of order 3), so genus
`2·1 − 1 + 4/2 = 3`. The KB machinery (`kzDecide_bc`, a new base curve at level 0) changes the base
curve for *transcendental* levels over it; with the outer root algebraic it makes the compositum
itself the base curve, and the decision is then the general-curve decision (`decideTotal`, the
`where` front end) on `w⁴ − 2a w² + a² − q = 0`: **no answer in 900 s** on 0820
(`y where (y^2 - 1)^2 = -2*x^3 + 2*x`, `--ref`, killed) and none in 60 s on 1192. So the precise
obstruction is the speed of the curve pipeline on genus-3 plane quartics (integral basis at the
ramified places — the roots of `q` and of `a² − q` —, Hermite reduction, residues over the field of
the poles, torsion of the residue divisor on a genus-3 Jacobian). 1179 (`√(x + √(2x² + 3x − 3))/x`,
a conic: the reading exists, poles at `x = 0` over a quartic field in `w`) is unchanged
(`bqPartP` no answer; `uDecideSHP10` is gated to radicands of degree 3 and 5).

### Survey cluster 8 (64 undecided after a143), after a146

Decided now: **0402 E, 1141 N, 1203 N, 1208 N** (35 → 39 of 99); the other 60 unchanged
(`work/surv_ref.tsv`, `work/surv_def.tsv`: `--ref` and default, 20 s).

### Generated inputs (54 vectors appended, `newvectors.txt`, checks `newvectors-checks.tsv`)

* 26 derivatives with several radicals (`gen/genG.py` seed 146) minus one (g03, no answer in 16 s
  in the default mode), and 9 dependent exponentials beside `asinh`/`asin` of `eˣ` (`gen/genD.py`)
  minus two (d02: 20 s timeout in `--ref`; d03: 9.8 s in the default mode): 32 E (F′ by construction; the
  antiderivatives printed by `apRun` checked numerically, `gen/checkanti.py`);
* 22 N `1/(√p + √q)`, `q` a squarefree quintic (above).
* Candidate runs (54 vectors): `--ref` ok 54 (max 2.4 s), `--nocert` ok 54 (max 2.1 s), `--total`
  ok 54 (max 2.2 s), default ok 54 (max 2.2 s).

### Benchmarks (final binary, `tests/integrals.txt` + 54 vectors)

Base commit fbd921b (a143 merged), `tests/integrals.txt` + the 54 vectors (4787), Mac, one mode at
a time (`b_default.out`, `b_total.out`, `b_ref.out`, `b_nocert.out`):

| mode | ok | complete / without antiderivative / change of variable | total time | old vectors gaining a printed antiderivative |
|---|---|---|---|---|
| default (20 s) | 4787 | 3762 / 900 / 66 (base 3700 / 911 / 63) | 1957.6 s | 22 |
| `--total` (20 s) | 4787 | 3779 / 1008 (base 3717 / 1016) | 2107.5 s | 22 |
| `--ref` (20 s) | 4787 | 2674 / 2113 (base 2606 / 2127) | 1177.1 s | 31 |
| `--nocert` (60 s) | 4787 | 2674 / 2113 (base 2606 / 2127) | 1046.5 s | 31 |

No status change against the fbd921b baselines in any mode; no new vector over 2.3 s; largest
slowdown of an old vector 0.9 s (noise level: `exp`-radical vectors with no a146 route on their
path). The first `--total` run was spoiled by memory pressure on the Mac (19 nested-radical
vectors at 20 s, each 0.1–0.7 s when rerun); the numbers above are from the clean rerun.

### Files (a146 scratch)

`UnifiedAntiPrint.lean`, `Parse.lean`, `RischTragerBronstein.lean`, `a146.diff`, `orig/`,
`gen/` (`genG.py`, `genD.py`, `genQ5.py`, `periodN.py`, `checkanti.py`, outputs), `work/`
(evaluation files, survey runs), `newvectors.txt`, `newvectors-checks.tsv`, `axioms.txt`,
`b_*.out`.

## a152: nonzero tests from the algebraic independence of x, log, exp; what is left of cluster 8

### 1. The obstruction (survey 0378, 0442, 0464)

a143's ansatz proposes the right `F` on all three; the check (`RTX.rtQG nzE`, a146) fails
because a denominator of the normal forms is not known nonzero:

* **0378** (`(√((eˣ + 3)^{1/3} √(log x + 2) + 2))′`, 5 nodes): after a146's norm certificate the
  test must prove `64 − (log x + 2)³ (eˣ + 3)² ≠ 0`; it is a nonzero polynomial in `log x`, `eˣ`,
  and these are algebraically independent over `ℚ(x)` — not something the derivative tests see.
* **0442** (`(exp(3x − 2)/(asin(eˣ) + 3))′`, read `exp(a)·exp(a) = exp(2a)`, `normDep`): the
  inverse of `atan(eˣ/√(1 − e²ˣ)) + 3` needs that atom to be transcendental; its derivative is
  `eˣ/√(1 − e²ˣ)` (nonzero), but no test used that. The constant offset `exp(3x − 2)` beside `eˣ`
  (a146's guess) is not the problem: `normDep` keeps both nodes, the ansatz finds `F`.
* **0464** (`(cosh(√x)/(atan(asinh(eˣ)) + 2))′`, 9 nodes, 7 after `normDep`): the same with
  `atan(log(eˣ + √(e²ˣ + 1))) + 2`; and the cost: `fListD e 1` tested each of the 56 entries of the
  node list (8 distinct nodes) — 10 s —, the failing nonzero tests and an unreduced cross
  multiplication another 11 s; and the routes of the chain before `a143Text` spend over a minute.

### 2. `Mixed/UnifiedIndepNZ.lean` (new)

* `IND.algInd1` (`a′ ≠ 0` ⇒ `a` transcendental over `ℚ`, the family `Option Empty`),
  `IND.algIndXL`, `IND.algIndXT`, **`IND.algIndXLT`**: `x`, `log(x − a)` (`a′ = 0`), `exp p(x)`
  (`p′ ≠ 0` in `PX x`) algebraically independent over `ℚ`, by
  `AlgebraicIndependent.option_iff_transcendental` and the transcendence over the intermediate
  fields `Fl x []`, `Fl x [L]` (`XB.transcendental_logBase`, `XB.transcendental_expBase`;
  `transcendental_exponential` over `C(x)(L)` with `XB.hom_logBase`), moved down to the
  `ℚ`-algebra of the earlier atoms (`IND.transc_adjoin`, `IND.transc_of_hom`).
* The glue: `IND.toMv ix P : MvPolynomial σ ℚ`, `IND.aeval_toMv` (`aeval w (toMv ix P) = pev (w ∘ ix) P`),
  `IND.pev_congr_only` (only the atoms `ok` occur), **`IND.nz_glue`**: `P` nonzero at a
  rational point (computed) and algebraically independent atoms ⇒ `pev g P ≠ 0`.
* The tests (computable): `IND.oneAt` (one atom, `x` or a derivative known nonzero), `IND.xltAt`
  (`x`, `log(c₀ + c₁x)`, `exp p(x)`; three rational points), `IND.indepT` (after `splitC`),
  `IND.nzT1` (`indepT`, `nzB`, `nzRootW`), `IND.normNZT` (a146's norm certificate for any test),
  `IND.nzT2`; `IND.dTab` (the derivatives of the distinct atoms, in order, each by `nzT1` with the
  table of the earlier ones: `dnzAt`, `dGo`); `IND.fRoundC`/`IND.fListC` (`nzA`, the table,
  radicals whose radicand `nzT2` proves nonzero; each distinct node once).
  Soundness: `IND.oneAt_ne`, `IND.xltAt_ne` (from `log_facts`: `L′(x − a₀) = 1`,
  `a₀ = −c₀/c₁`; `exp_facts`: `T′ = lv T`, `lv = P x p′ ∈ PX x`, `lv ≠ 0` as `x` is
  transcendental), `IND.nzT2_ne`, `IND.dTab_ok`, **`IND.fListC_sound`** (`FLSound`).
* The check: `IND.axQC e F` (`axQG` with `fListC`, `dTab` computed once per check, and
  `IND.propG2`: the two cross products reduced once, their difference cleaned by `rl0`;
  `IND.propG2_valQ`), **`IND.axQC_eq`** (`e = (q F)′`), `IND.rtQC`, **`IND.rtQC_eq`**,
  `IND.rtQC_hei`.
* `apRunC` (the stages and proposals of `apRun`, each checked by `rtQC`, *elementary* only):
  **`apRunCD_ok`** (`UOK`), **`apRunC_anti`** (the printed `q F + ∑ c log D` is an
  antiderivative in every differential field realizing the nodes, any choice of the roots);
  `apDepRunC = normDepRun apRunCD`, **`apDepRunC_okF`** (`UOKF`).

All theorems: `propext`, `Classical.choice`, `Quot.sound` (`axioms.txt`).

### 3. `CLI/Parse.lean`

* `a143Text`: when `apRun` gives none, `apRunC` (antiderivative printed, `a152AntiLines`); when
  `apDepRun` gives none on the reading `exp(a)·exp(a) = exp(2a)`, `apDepRunC` (`a152DepLines`).
  The answers of `apRun`/`apDepRun` are unchanged (tried first).
* `a152EarlyText`, early in `refTextE` (after `a137Text`): more than eight nodes with a root and
  an exponential, a product `exp(a)·exp(a)` in the input, at most eight nodes after `normDep`:
  `apDepRunC`. Cheap gates (the input's nodes, `PE.sqExp`).

### 4. Measurements (Mac, the clone's binary; 60 s limit)

| input | before `--ref` | after `--ref` | before default | after default |
|---|---|---|---|---|
| 0378 | outside 3.0 s | **E 3.7 s** (antiderivative) | unsupported 8.1 s | **E 5.6 s** |
| 0387 | outside 3.8 s | outside 5.0 s | unsupported 8.1 s | unsupported 8.1 s |
| 0402 | E 1.5 s | E 2.4 s | E 2.5 s | E 3.6 s |
| 0442 | outside 5.6 s | **E 6.6 s** | unsupported 8.1 s | **E 9.2 s** |
| 0464 | no answer (40 s) | **E 0.9 s** | 16.1 s, no decision | **E 4.1 s** |

(0402: the same route as before; the extra second is machine load — the survey and the
benchmarks ran beside these measurements.) 0442's time is spent before `a143Text` (the chain gives
*outside* after 5.6 s on the main binary); the check itself takes 0.2 s. Its offset-free variant
`(exp(3x)/(asin(eˣ) + 5))′` stays undecided (*outside*; cause not investigated).

**0387** (`(… )^{2/3}` of a quotient over `log x`, `log(x + 3)`) is unchanged; two logarithms are
beyond `xltAt` (one logarithm of a linear polynomial); not investigated further.

### 5. Survey cluster 8 after a152

a146's 60 remaining inputs (`work/c8.tsv`), `--ref`, 20 s (`work/c8_ref.out`): **0378 E (with its
antiderivative), 0442 E, 0464 E** (a152), and 1222 N (already on main 133e4b9: the radical
`√(−3x³ − 3x² + 3x + 3)` read as `(1 + x)√(3 − 3x)`, an earlier merge); 40 *outside*, 16 timeouts.
Cluster 8: 39 (a146) → 40 (main 133e4b9) → **43 of 99** (a152).

### 6. Generated inputs (11 vectors, `newvectors.txt`, checks `newvectors-checks.tsv`)

`gen/genI.py` (seed 1527): `(√((e^{ax} + b)^{1/k} √(log(u) + d) + e))′` (8; i03 and i05 were
already decided by `apRun`, the other 6 are new vectors), `(exp(kx + c)/(asin(eˣ) + m))′`
(6; decided in 6–10 s, all spent before `a143Text`: not added), `(cosh/sinh(√x)/(atan(asinh(eˣ)) + m))′`
(4, added) and `(√((log x + a)(e^{bx} + c) + d))′` (3; *no answer* from an earlier route that stops
the chain: not added); plus survey 0464 itself. E by construction (sympy); the 8 printed
antiderivatives of the first family differentiated numerically (`gen/checkanti152.py`, relative
error below 1e-40 at four points). Candidate runs: `--ref` max 3.4 s, `--nocert` max 2.8 s,
`--total` and default max 4.1 s (the default and `--total` modes take a certified *elementary*
of the reference thread from 4 s, `RTB_MSE`).

### 7. Benchmarks

Main 133e4b9 + this diff, `tests/integrals.txt` + the 11 vectors (4901), Mac, two modes at a time
(default with `--total`, then `--ref` with `--nocert`) beside the survey (one `rtb` at nice 15) and
other agents' builds (`b_default.out`, `b_total.out`, `b_ref.out`, `b_nocert.out`):

| mode | ok | wrong | timeout | complete / without antiderivative (baseline, 4890 vectors) | slowest new vector |
|---|---|---|---|---|---|
| default (20 s) | 4901 | 0 | 0 | 3849 / 929 / 63 change of variable (3842 / 923 / 66) | 4.37 s |
| `--total` (20 s) | 4901 | 0 | 0 | 3863 / 1038 (3859 / 1031) | 4.06 s |
| `--ref` (20 s) | 4901 | 0 | 0 | 2750 / 2151 (2744 / 2146) | 3.4 s |
| `--nocert` (60 s) | 4901 | 0 | 0 | 2755 / 2146 (2749 / 2141) | 2.8 s |

No status change against `tests/baseline*.txt` in any mode (`work/cmpbase.py`). In `--ref` and
`--nocert` the counts rise by exactly the new vectors (6 with an antiderivative, 5 decision only).
The total times (default 2696 s against 1931 s for the baseline) are inflated by the load: the
vectors with the largest slowdowns (`(eˣ + e^{x+2})/((eˣ + e^{x+2})² + 1)` 0.2 → 6.4 s, `x(eˣ +
3)^{1/3} log x` 2.4 → 8.3 s in `--total`, …) take the same time on the main binary and on this one
when rerun side by side (`work/slow8.tsv`, `work/slowT.tsv`: within ±0.4 s).

### Files (a152 scratch)

`lean/UnifiedIndepNZ.lean`, `new/` (the three changed or new files), `orig/` (originals),
`a152.diff`, `axioms.txt`, `newvectors.txt`, `newvectors-checks.tsv`, `gen/genI.py`,
`gen/checkanti152.py`, `work/` (evaluation files, `targets.tsv`, measurement scripts), `b_*.out`.
