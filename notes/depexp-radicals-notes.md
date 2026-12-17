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
