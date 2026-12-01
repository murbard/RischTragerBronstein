# a56: "not elementary" for sines and cosines over towers: the tangent level

## Summary

* **The finding.** A tangent level `t = tan(b/2)` over a field `K` (`t′ = (b′/2)(1 + t²)`) is,
  once `i` is adjoined, the exponential level `τ = exp(i b) = (1 + i t)/(1 − i t)` over `K(i)`.
  Bronstein's coupled system for the special part, `β′ − 2mηγ = b₁`, `γ′ + 2mηβ = b₂`
  (`η = b′/2`), is the scalar Risch equation `y′ − 2miη y = b₂ + i b₁` (`y = γ + iβ`) over `K(i)`,
  and the polynomial part `a t + c` becomes the coefficient of `τ⁰`. So the two levels decide the
  same thing; the question is only which constant field the codes run over.
* The MT deciders (`elM`, `prdeC`, `decideTotal`, `LC`/`LO`) are over `ℚ` (a55 is right about
  that). But the library has a second, generic tower framework, `Computable/Integrate3.lean`,
  `Tree3.lean`, `Tree3All.lean`: `Tower.decide3 (s : Tower3Spec R)` decides **both ways** in
  `R(x)(t₁)(t₂)` for any computable constant field `R` with `HasNatTest` and `HasRatRoots`. Those
  instances exist for number fields (`Algebraic/NFInstances.lean`), and `ℚ(i) = NFC.NF [1, 0, 1]`
  already runs `trigPrimDecide`, `trigLogDecide`, `kkDecide` and `expPrimKFor`. The shape
  `expArgExp a₁ a` (`t₁ = exp a₁(x)`, `t₂ = exp a`, `a ∈ R(x)[t₁]`, `a′` of positive degree in
  `t₁`) over `ℚ(i)` with `a = i b` *is* the tangent level over `ℚ(x)(exp a₁)`. No change to
  `LC`/`LO` (option a) is needed, and for heights ≤ 2 no new level kind (option b) is needed.
* **The increment (done, verified).** New file `Mixed/UnifiedTrigArg.lean`:
  * `Tower.argCodeW` compiles the code of `b ∈ R(x)[t₁]` from an expression tree.
  * `Tower.arg_w₃` matches the derivative of the code to the derivative of the value of the
    tree, for any first level `t₁′ = w(t₁)`.
  * `Tower.decide3_expArgExp_code` and `Tower.decide3_expArgPrim_code` (both sorry-free) are
    `decide3` of the shapes `expArgExp` and `expArgPrim`.
  * `Uni.aeDecide_spec` is in the `uDecideS_spec` shape.
  * `Uni.tDecideAE_spec` runs `runTrigG aeDecide`, with the reading through `exp(i b)` inside the
    theorem.
  * CLI: `tDecideAE` in `trigV` (`--ref`, `--nocert`, both answers) and `trigArgDecide`
    (default and `--total`, NumEval guards on the tree of the integrand and on the tree of `b`).
    `trigArgDecide` is used only for "not elementary" answers: an elementary answer is left to
    the reference fallback, whose `nestXDecideN` reading shows `F` (and which reaches
    `tDecideAE` itself otherwise).
  * Results, exponential `t₁`: `(4x + eˣ) cos(4x² + eˣ + 2)`, `x eˣ cos(eˣ/(x+2))/(x+1)²`,
    `x cos(eˣ)`, `cos(x² + eˣ)`, `cos(x eˣ)`, `sin(eˣ)/x`, `eˣ sin(eˣ + x)` and `tan(x + eˣ)`.
  * Results, primitive `t₁`: `x cos(x log x)`, `cos(x log x)`, `sin(log² x)`, `cos(log² x + x)`,
    `sin(x log(x+1))/x`, `cos(x atan x)` and `tan(x log x)`.
  * All of these are now **not elementary** in all four modes. They were "unsupported" or
    "outside the class" before. sympy's `risch_integrate` independently gives NonElementary
    for eleven of them.
* **Route (b) proper** (a `tan` kind of MT level) is still what is needed beyond height 2, for
  example `exp(2x) cos x cos(x² + x)`, which needs `x`, `e^{2x}`, `e^{ix}`, `e^{ix²}`, or for
  tangents over curves and over the n-level MT towers. The design is below; it is a multi-session
  project.

## 1. How a tangent level fits the existing interfaces

### 1a. Heights ≤ 2: reuse `Tower3Spec` over `ℚ(i)` (implemented)

`Tower3Spec R` shapes whose top generator is an exponential: `expPrim`, `expExp`, `expArgPrim`,
`expArgExp`, `expHexp`, `hexpPrim`, `hexpHexp`, `expArgHexp`. With `R = ℚ(i)` and the top
argument `i b`, each one is a tangent level `tan(b/2)` over the level below. The pieces a
tangent-level decider needs all exist and are proved complete in `R(x)(t₁)(t₂)`:

* Hermite reduction at `τ`: `GPoly.hermite (ops₂e a₁) (expWArgE a₁ a)`.
* The residue test: `residueCheck`.
* The non-cancellation Risch equation `rdeNCExpB` for each power `τʲ`, `j ≠ 0`. This is the
  coupled `(β, γ)` system of the tangent case, solved over `K(i)`.
* `integrateExp a₁` for the coefficient of `τ⁰`, which is the polynomial part `a t + c` of the
  tangent case.

Transcendence and constants (the "tan transcendence lemma") come from `tr_of_certs`,
`tr3_expArg` and `exists_towerReal`. The certificate is only "`a′` has positive degree in
`t₁`" (`exp_arg_no_new_constants`).

What the bridge needs, and what `UnifiedTrigArg.lean` proves:
* the realization `ι : ℚ(i) → E(i)` (`nfHom`, `i ↦` the node `root(−1, 2)`);
* the tree of the integrand (`toMEkp`);
* the code of the argument, which is the one new piece: `decide3_spec` wants
  `t₂′ = liftT₂(val₂(expEtaE a₁ a)) t₂` for every pair of embeddings `inj₁`, `inj₂`.
  `arg_w₃` proves it from `t₂′ = v′ t₂` (`v` the value of the tree with code `a`) via:
  * `sem_comp` in the model `ModelE.cf` of `R(x)(exp a₁)`;
  * `ME.map_ev` through `liftT₂`;
  * `toPoly_derivT` and `toPoly_expW_In` (the code derivative is `implicitDeriv (C a₁′ X)`);
  * `deriv_eval₂`, `liftT_deriv`.

`arg_w₃` is generic in the first level's derivative code `w`. `expArgPrim` uses it with
`w = [(En₁, Ed₁)]` (done), and `expArgHexp` would use `hexpW Hn Hd`.

### 1b. Heights > 2 and curves: a `tan` kind in MT (route b, design only)

`MT.KindC m` has `prim η | exp a`. `wKC` gives the derivative polynomial, and
`MO m + 1 = (MO m).monomial (wKC …)`. The code operations `COps.monomial w` are generic in `w`, so
a third constructor `| tan (η : LC m)` with `wKC (.tan η) = [η, O.zero, η]`
(`t′ = η + η t²`) gives the field operations of the level for free.

What does **not** carry over is everything that uses the shape of `w`:
* `normal_prim`/`normal_exp`: the special polynomials are `t` for exp and none for prim. For tan
  the special part is the powers of `1 + t²`, and `t` is normal.
* `hermite_value`, `mix_structure` (the structure theorem), `lrel`/`nullBasis` (the
  linear-relation certificates for transcendence), the RDE files `MTRde*` (bounds use
  `deg w ≤ 1`), and `MTLimE`/`MTLimP`.

A `tan` kind is a nonlinear monomial (`deg w = 2`), so the RDE degree bound is the
non-cancellation one (`δ(t) = 2`). It is simpler than the exp case at the top, but needs the
coupled system one level down.

Because of this, an MT `tan` kind should be its own step module rather than a third case
threaded through every `MT*` lemma: `MTStepT.lean`, `MTRdeT.lean`, `MTElemT.lean`, consumed by
`elM` as a new `KindC` branch. The bottom levels and the code stack are shared.

## 2. Statements needed (Lean-style), route (b)

Context: `K = T.F m` (the level-`m` field, constants `Cc`), `η : K`, `t : L`, `t′ = η (1 + t²)`,
`F = K⟮t⟯`.

```lean
/-- Transcendence and constants: the homogeneous coupled systems have only the zero solution. -/
theorem tan_monomial (hη : η ≠ 0)
    (hsys : ∀ n : ℕ, 0 < n → ∀ u v : K, u′ = -(2 * n * η * v) → v′ = 2 * n * η * u →
      u = 0 ∧ v = 0)
    (ht : t′ = η * (1 + t ^ 2)) (hconst : ∀ z : L, z′ = 0 → z ∈ range (algebraMap Cc L)) :
    Transcendental K t
-- proof: if t is algebraic, w = (1 + i t)/(1 − i t) is algebraic over K(i) with w′ = 2iη w, so
-- wᴺ ∈ K(i) (Kolchin/Rosenlicht: an algebraic element with log-derivative in K(i));
-- y = wᴺ = u + i v contradicts hsys with n = N. `exp_no_new_constants`-style argument.

/-- Hermite: the special part of the denominator is a power of 1 + t². -/
theorem tan_hermite (f : F) : ∃ g h r, f = g′ + h + r ∧ SimpleNormal h ∧
    r ∈ K[t, (1 + t²)⁻¹]

/-- Residue criterion: only at normal irreducible factors; 1 + t² never gives a residue
condition (log(t ± i) has derivative η (t ∓ i), a polynomial). -/
theorem tan_residue (h : F) (hs : SimpleNormal h) (hel : HasElementaryIntegral (h + r)) :
    ∀ z, resultant_t (d, a − z d′) z = 0 → z′ = 0

/-- Special part, order m ≥ 1: the coefficient (b₁ t + b₂)/(1 + t²)ᵐ must be matched exactly
by v′. -/
theorem tan_special (m : ℕ) (hm : 1 ≤ m) (b₁ b₂ : K) :
    HasElementaryIntegral (f) → ∃ β γ : K, β′ - 2 * m * η * γ = b₁ ∧ γ′ + 2 * m * η * β = b₂

/-- Polynomial part: p ∈ K[t] reduces (polynomial reduction, δ = 2) to a t + c;
elementary iff a / η is a constant and c has an elementary integral over K. -/
theorem tan_poly (a c : K) :
    HasElementaryIntegral (a * t + c) ↔ (a / η)′ = 0 ∧ HasElementaryIntegral c
```

The last one is because `D log(1 + t²) = 2ηt`, `D(c·g) = 2cη`, and `deg(v′) = deg v + 1` for
`deg v ≥ 1`, so `v` has degree 0. The `iη(c₁ − c₂)` part is the derivative of the constant
multiple `(c₁ − c₂) i g/2` of an element of `K(c̄)`.

The decision procedure is `tan_hermite`, then `tan_residue` (Rothstein–Trager on the normal
part, as `residueCheck`), then `tan_special` for `m = M, …, 1` (each failure means not
elementary; each success subtracts `((βt + γ)/(1 + t²)ᵐ)′`), then `tan_poly` (a constant test,
then the recursive decider one level down on `c`, as the `τ⁰` coefficient in `integrateExpArgExp`).

## 3. What the existing coupled-system solvers give

* `primSysC` and `primSysV` (`SysPrim*.lean`) solve `Y′ + (A₀/q) Y = ∑ cₗ G₀ₗ/h` at a
  **primitive** level, in the case `deg B_W < deg a`.
* `expSysC`, `expSysV` and `expSysB` (`SysExp*.lean`) work at an **exponential** level,
  requiring `A₀(0) = 0` and `deg A₀ < deg q`, that is, the matrix vanishes at infinity.
* `SysGauge` gives constant gauges `Z = C Y`.
* The tangent special system is `Y′ + η J Y = (b₁, b₂)` with `J = [[0, −2m], [2m, 0]]`. When `η`
  has positive degree at the level below (as `b′ = 8x + eˣ`), the matrix does **not** vanish at
  infinity, so `expSysC`/`primSysC` refuse it (`none`). It is the non-cancellation case: the
  leading matrix `lc(η) J` is invertible over `ℚ`, `deg Y = deg rhs − deg η`, and the top-down
  elimination inverts `lc(η) J` at each degree (the real form of `rdeNCExp`). The gauge that
  diagonalizes `J` is `[[1, i], [1, −i]]`, not rational, so `SysGauge` cannot bring it to two
  scalar equations over `ℚ`.
* Over `ℚ(i)` the system is the scalar non-cancellation RDE that `Tower.rdeNCExpB` already
  solves. That is the reason the implemented route goes through `ℚ(i)`.
* For route (b) over MT the missing solver is `tanSysNC` (non-cancellation, `~300` lines plus
  soundness/completeness). The cancellation case (`deg η ≤ 0` relative to the level below, for
  example a constant `b′`) is the linear-argument case `UnifiedHalf` already handles by the
  `tan(x/2)` substitution, so it can be excluded at first.

## 4. Ordered work plan

1. **Done (this session, ~500 lines).**
   * `UnifiedTrigArg.lean`: `argCodeW`, `arg_w₃`, `decide3_expArgExp_code`,
     `decide3_expArgPrim_code`, and `aeFor`/`apFor`/`aeDecide`/`tDecideAE` with their specs.
   * CLI: `trigArgDecide` (default/total) and `tDecideAE` in `trigV` (ref/nocert).
2. **Small, ~150 lines each.** The same bridge for the other `Tower3Spec` shapes over `ℚ(i)`:
   * `expArgHexp`: `arg_w₃` with `w = hexpW Hn Hd`;
   * `expHexp`/`hexpPrim` with `i` (`cos(x) e^{atan x}`);
   * integer multiples `cos(k b)` (`kT` with `k ≠ 1`, `mePZ`);
   * `exp(k a₁)` nodes merged into powers of `exp a₁` (`e^{−x} cos(eˣ)` is refused today:
     `exp(−x)` and `exp(x)` are two atoms; `pRun_spec`-style reading `exp(k a) = exp(a)ᵏ`).
3. **Medium (~400 lines).** Sums `∑ cₖ exp(pₖ)` of exponentials of polynomials over `ℚ(i)` with
   not-elementary answers, for `exp(2x) cos x cos(x² + x)`. The structure theorem splits the
   integral by monomials, and each `∫ c e^{p}` is a polynomial RDE. `UnifiedExpPoly` today only
   answers *elementary*.
4. **Large (multi-session, ~3000 lines).** MT `tan` kind:
   * `tan_monomial` (≈ `exp_no_new_constants` with the 2×2 system);
   * `MTStepT`: Hermite with special `1 + t²`, `tan_residue` via the existing
     `residueCheck`/`hermite_value` machinery with the normal/special split;
   * `tanSysNC` (§3);
   * `tan_poly` with the level-below elementary decider;
   * hook into `elM`/`decideTotal`;
   * proofs mirroring `MTStepE`/`MTRdeE*` (size: comparable to `MTStepE` + `MTRdeE` +
     `MTRdeED` ≈ 1500 lines, plus the system solver and its completeness).
5. Alternative to 4: ℚ(i) in `LC 0` (option a) is ruled out (low-level rebuild).

## 5. a62: the route to height 3, and what was built

### 5a. What the deciders over `ℚ(i)` reach

* `Tower.decide3` is a decider for **two** levels over `R(x)`; there is no `decide4`, and no
  generic n-level tower over a number field (`elM`, `prdeC`, `decideTotal` are over `ℚ`). So a
  field with three independent transcendentals over `ℚ(i)(x)` is not reached directly.
* Two shapes of `Tower3Spec` were not bridged to the unified layer at all: `expHexp`
  (`t₁′ = (Hn/Hd) t₁`, `t₂ = exp a(x)`) and `hexpHexp`. Over `ℚ(i)` the hyperexponential
  `t₁′ = (c/v) t₁` is the power `vᶜ`, `c ∉ ℚ` (certificate `hyperexpMonomialCheck` with
  `μ = z − c`; a rational `c` is refused, rightly: `v^{1/2}` is algebraic).
* **Hence the route for `cos(eˣ) cos x`, `eˣ cos(eˣ) sin x`.** The field is
  `ℚ(i)(x)(eˣ)(e^{ix})(exp(i eˣ))`, but `x` occurs only inside the exponentials. With `v = eˣ`
  and the derivation `v⁻¹ d/dx`: `N = C(v, w, τ)`, `w = e^{ix} = vⁱ` (`w′ = (i/v) w`),
  `τ = exp(i v)`: the shape `expHexp` over `ℚ(i)(v)`. The whole field is `N(x)`, `x′ = v′/v` a
  logarithm over `N`, an elementary extension, so the decision in `N` is the decision in the
  field. Height 3 in `x` is height 2 in `v` plus a logarithm on top that the integrand does not
  contain. No tangent kind is needed for this family.
* This does **not** reach `e^{2x} cos x cos(x² + x)`: `e^{2x}`, `e^{ix}`, `e^{ix²}` are three
  independent exponentials of polynomials and no change of variable removes one. That input
  needs item 3 of §4 (sums `∑ qₖ exp(pₖ)` over `ℚ(i)`, each term a polynomial Risch equation,
  with a splitting theorem for independent exponents) or a real n-level decider over `ℚ(i)`.

### 5b. Built (`Mixed/UnifiedTrigHexp.lean`)

* `Tower.decide3_expHexp_nat`: `decide3` of `expHexp` in natural form.
* `Tower.decide3_expHexp_log`: the same decision in a field with one more generator
  `θ′ = 1/x` (subfield `N = Kc(x, t₁, t₂)`, `DerivClosed`, `decide3` in `N`,
  `hasElementaryIntegral_elementary_iff`).
* `Uni.ehFor`, `ehDecide` (`ehFor_spec`, `ehDecide_spec`, `ehDecide_ok : UOK ehDecide`): nodes
  `i`, `exp x`, `exp(c₀ + c x)`, `exp(a(exp x))`; `polyKv`, `toMEv` read the expression in `v`.
* `Uni.tDecideEH` (`tDecideEH_spec`) = `runTrigN ehDecide` under the gate `invOK`.
* `Uni.negExpD` (`negExp_core`, `negExpD_ok`): `exp(−a) · g` decided as `g / exp a`; the product
  `exp(−a) exp(a)` is a nonzero constant of unknown value, harmless for a single factor
  (`HasElementaryIntegral.const_mul`). This is the sound form of "merge `exp(k a₁)` into
  powers" for `k = −1` and a homogeneous integrand.
* `Uni.tDecideNA` (`tDecideNA_spec`) = `runTrigN aeDecideX` under the gate `invOKa`: the
  multiples `cos(k b)` of one argument `b ∈ ℚ(x)[t₁]`.

### 5c. Limits found

* **Speed.** `decide3` of `expHexp` over `ℚ(i)` does not finish (> 6 min) when a sum of sines
  and cosines stands in a denominator (`cos x/(2 + cos eˣ)`); `expArgExp` takes 0.5 s for a
  denominator of degree 2 in `exp(i b)` and does not finish in 40 s at degree 4
  (`1/(2 + cos 2eˣ + sin eˣ)`). Hence the gates `invOK`, `invOKa`. The existing `tDecideAE`
  (one argument, no multiple) has no such gate.
* **Dependent exponentials.** `exp(2x)` beside `exp(x)` (`cos(e^{2x} + eˣ) sin 3x`), and a
  non-homogeneous occurrence of `exp(−x)` (`e⁻ˣ sin(eˣ) − cos(eˣ)`, elementary), are refused:
  the constant `exp(k a)/exp(a)ᵏ` is arbitrary in the differential-field statement, and the
  answer can depend on it. Under `RealizesF` (`exp(m a) = exp(a)ᵐ`, `normDep`) they would be
  decided; that is the statement to use next.
* `x` outside the exponentials (`x cos(eˣ) cos x`) is a true height-3 field: tangent kind or
  `decide4`.

### 5d. Next steps, in order

1. `normDep` + `RealizesF` in front of `ehDecide`/`aeDecide` (dependent exponentials).
2. `hexpHexp` with the same subfield argument (`cos(e⁻ˣ) cos x`: `τ′ = −i v⁻² τ`), and
   `v = e^{αx}`, `w = exp(c x)` with `c/α ∉ ℚ` (a rescaling of `ehFor`).
3. The speed of the residue step of `integrateExpHexp` over a number field, to lift `invOK`.
4. Sums of exponentials of polynomials over `ℚ(i)` for `e^{2x} cos x cos(x² + x)`.
5. The MT tangent kind (§4 item 4) for `x` outside the exponentials and for curves.
