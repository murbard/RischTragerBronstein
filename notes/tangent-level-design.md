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

## 6. a67: sums of exponentials of polynomials, and the variable `v = e^{αx}`

### 6a. The splitting theorem (item 3 of §4, item 4 of §5d: done)

`e^{2x} cos x cos(x² + x)` read through `exp(i b)` is a Laurent polynomial in `e^{2x}`, `e^{ix}`,
`e^{i(x² + x)}` with coefficients in `ℚ(i)(x)`. No decider for three levels over `ℚ(i)(x)` is
needed: the integral of such a sum splits.

* `Mixed/ExpPolySum.lean` (namespace `Differential.XP`), the generalization of
  `Mixed/ExpLaurent.lean` from constant logarithmic derivatives to polynomial ones:
  * setting: `x′ = 1`, generators `tᵢ ≠ 0`, `tᵢ′ = lᵢ tᵢ`, `lᵢ = pᵢ′` with `lᵢ`, `pᵢ` polynomials
    in `x` with constant coefficients (`GenP`, `PX`), the field generated by `x`, the `tᵢ` and
    its constants;
  * `hom_zero'`: in `C(x)(tₙ)…(t₁)`, `e′ = μ e` with `μ ∈ C[x]` outside the `ℤ`-span of the `lᵢ`
    forces `e = 0` (so each `tᵢ` is transcendental over the level below);
  * `rde_split`: `z′ + g z = ∑ₖ aₖ t^{eₖ}` (distinct `eₖ`, `aₖ ∈ C(x)`) forces, for every `k`,
    `y ∈ C(x)` with `y′ + (g + eₖ · l) y = aₖ`;
  * `liou_split`: a Liouville relation `∑ₖ aₖ t^{eₖ} = ∑ cᵢ uᵢ′/uᵢ + v′` in the tower forces
    `y ∈ C(x)` with `y′ + (eₖ · l) y = aₖ` for every `eₖ ≠ 0`. Induction on the tower: the
    Laurent step `rde_step_exponential_laurent` at the top generator gives a Risch equation
    for the top exponents `j ≠ 0` (then `rde_split`) and, for `j = 0`, a relation of the same
    shape one level down; the extra term `(∑ cᵢ mᵢ) lₙ` is the derivative of
    `(∑ cᵢ mᵢ) pₙ ∈ C[x]`, which is why `GenP` carries the antiderivative `pₙ`;
  * **`hasElementaryIntegral_term_of_sum`**: if `∑ₖ aₖ t^{eₖ}` (distinct `eₖ`, the `lᵢ` without
    integer relation) has an elementary integral, so has every term with `eₖ ≠ 0` (indeed
    `aₖ t^{eₖ} = (y t^{eₖ})′` in the elementary extension).
* `Mixed/ExpPolyDep.lean`: the same for **dependent generators**.
  * **`hasElementaryIntegral_term_of_sum'`**: no hypothesis on the generators; the terms have
    pairwise distinct *characters* `eₖ · l` (the logarithmic derivative of `t^{eₖ}`), and the
    conclusion is for the terms of non-zero character. Proof: the group generated by the `lᵢ`
    is finitely generated and torsion-free, hence free (Mathlib,
    `Module.free_of_finite_type_torsion_free'`); a basis `bⱼ = Bⱼ · l`, the monomials
    `Tⱼ = t^{Bⱼ}` are independent generators, and every monomial in the `tᵢ` is a constant
    multiple of a monomial in the `Tⱼ` (`ratio_const`). This is the statement "the `pₖ` differ
    pairwise by non-constants".
  * `exists_class_groups`: the terms of one character added on one of their monomials (they
    differ by constant factors); a term alone in its class is kept.

### 6b. The decider (`Mixed/UnifiedExpPolySum.lean`)

* `Tower.decideExp_exps`: `Tower.decideExp` over a computable constant field decides
  `a(x) exp(q(x))` in the field of `x` and `t = exp q`; the whole field is that one with
  further exponentials of polynomials adjoined, an elementary extension
  (`hasElementaryIntegral_elementary_iff`), as `decide3_expHexp_log`.
* `xpar` reads the expression as a Laurent polynomial in its exponential nodes; the
  coefficients stay expressions in `x` and `i` (`toMEc`: no normal form is needed, the tree
  goes to `decideExp`); `grpX` merges equal exponent vectors.
* **`xpDecide`** (`xpDecide_spec`, `xpDecide_ok : UOK xpDecide`), nodes `i` and `exp(pⱼ)`,
  `pⱼ ∈ ℚ(i)[x]`: *elementary* when every term is (`decideExp` for the term, or for its
  coefficient alone when the monomial is a constant); *not elementary* when a term that is
  alone with its character is not. Two terms of the same character differ by a constant
  factor that the realization does not determine (`e^{i(x² + 1)} / e^{ix²}`): no answer then,
  unless all are elementary. So `cos x cos x² cos(x² + x)` (dependent nodes) and
  `cos x² cos(x² + 1)` are decided, without any hypothesis on constants.
* **`tDecideXP`** (`tDecideXP_spec`) = `runTrigN xpDecide` under the gate `xcount ≤ 256` (the
  number of monomials of the expansion: the time is proportional to it, about 10 ms a
  monomial, because the coefficient trees are not normalized).
* CLI: `trigXPn` after `trigEHn` (answers "not elementary"), `trigXPe` at the end of the chain
  of `refTextE`. Failing inputs fail before any expansion (`polys`: a node that is not the
  exponential of a polynomial; `xpar`: a denominator that is not a monomial or a rational
  function of `x`).

### 6c. The variable `v = e^{αx}` (`Mixed/UnifiedTrigHexpA.lean`; item 2 of §5d)

`cos(e^{−x}) cos x` does not need the shape `hexpHexp`: in the variable `v = e^{−x}` the
argument is the variable itself, `e^{ix} = v^{−i}` is again a hyperexponential and `exp(i v)`
an exponential of a polynomial, the shape `expHexp` of §5. `ehForA av a1 b` is `ehFor` with the
variable `v = exp(av)`, `av = β + α x`, `α` rational, not zero: derivation `(α v)⁻¹ d/dx`,
`w′ = ((c/α)/v) w`, the integrand `e/(α v)`, and `α x` the logarithm of `v` over the field
(`decide3_expHexp_log` unchanged). `ehDecideA` tries the three exponential nodes in every
order; `tDecideEHA` (`tDecideEHA_spec`) is `runTrigN ehDecideA` under the gate `invOKA`.
`cos(e^{−x}) cos x`, `e^{−x} cos(e^{−x}) sin x`, `cos(e^{2x}) sin 3x`, `cos(e^{x/2}) cos x`,
`cos(e^{−x}) cos x/(1 + e^{−x})` are not elementary in the four modes.

### 6d. Limits

* `xpDecide` gives no answer when a class of terms of one character has several members and
  one of them is not elementary (the answer could depend on the constant factors). Under the
  function semantics (`RealizesF`, `exp(a + b) = exp a exp b`) the factors are known; this
  would need the constants `e^{iβ}` as in `tDecideSN` (transcendence hypotheses).
* Coefficients are rational functions of `x` over `ℚ(i)`; a logarithm or a radical of `x`
  beside the exponentials is refused (`toMEc`).
* The speed of `tDecideXP` on high powers (`cos⁶ x sin x² cos x³`: 2 s): normalizing the
  constant coefficients in `ℚ(i)` before `decideExp` would remove the factor.
* `hexpHexp` proper (`τ′ = (Hn/Hd) τ` with a pole, e.g. `cos(1/x) x^i`-like towers in a
  variable where neither argument is a polynomial) is still not bridged; no input of the test
  families needs it once `v = e^{αx}` is available.
* Dependent exponentials inside one argument (`cos(e^{2x} + eˣ) sin 3x`: nodes `e^{2x}`, `eˣ`)
  are still refused: item 1 of §5d (`normDep` under `RealizesF`) is not done. Written with
  powers (`cos((eˣ)² + eˣ) sin 3x`) the input is decided by `tDecideEH`/`tDecideEHA`.

### 6e. Next steps, in order

1. `normDep` + `RealizesF` in front of `ehDecideA`/`aeDecide`: needs a version of
   `runTrigN_spec` whose hypothesis on `D` is correctness under `RealizesF` (the reading
   `e.read bs` satisfies `ExpRel` when the expression does), then `normDep_spec`.
2. Normal form of the constant coefficients in `xpar` (speed), and coefficients in
   `ℚ(i)(x)(log x)` for sums `∑ aₖ exp(pₖ)` over a primitive (the splitting theorem with
   `C(x)` replaced by a field where the Risch equation is decided).
3. The speed of the residue step of `integrateExpHexp` over a number field (gates `invOK`,
   `invOKA`).
4. The MT tangent kind (§4 item 4) for `x` outside the exponentials (`x cos(eˣ) cos x`) and
   for curves.

## 7. a70: dependent exponentials under the function semantics, classes of one character, `x` outside the exponentials

### 7a. Dependent exponentials beside sines and cosines (item 1 of §5d and of §6e: done)

`Mixed/UnifiedTrigDep.lean`. The statement announced in §6e (a `runTrigN_spec` whose decider is
correct under `RealizesF`, the reading satisfying `ExpRel`) is not the one that was built: the
reading has the nodes `exp(i bⱼ)` beside the exponentials of the input, and `ExpRel` of the
reading would relate them (`m · i bⱼ = n · a` is possible when the field of the input contains a
square root of `−1`, e.g. through `root(−4, 4)`), so the hypothesis would have to speak of the
sines, the cosines and the exponentials together.

Instead the normalization is done **before** the reading, on the expression of `UTN`:

* `UTN.mapU f` applies `f` to the parts without sine and cosine; with `D = depPlan (e.shadow bs)`
  the normal form is `(bs.map D.sub, e.mapU D.sub)`, and its shadow is `D.sub (e.shadow bs)`
  (`shadow_mapU`: `DepPlan.sub` is a homomorphism of the constructors);
* `TOK T`: a decision function `T : List UE → UTN → Option Bool` is correct in the statement of
  `runTrigN_spec` (`tDecideEH_tok`, `tDecideNA_tok`, `tDecideEHA_tok`, `tDecideXP_tok`,
  `tDecideXPC_tok`);
* `trigDep T bs e` = `T` on the normal form when `depOK (e.shadow bs)` (the plan passes
  `DepPlan.ok` and rewrites something; otherwise `none` at once);
* **`trigDep_spec`**: for `T` correct, an answer of `trigDep T` is the decision in every
  differential field with `RealizesF x ρ (e.shadow bs)` — the hypothesis is about the
  exponentials and the roots of the input only. Proof: `ρ′ = D.rho`, `DepPlan.realizes_sub`,
  `DepPlan.val_sub` for the arguments (so `Sⱼ′ = bⱼ′ Cⱼ` is unchanged) and for the parts, and
  `DepPlan.gen_sub` applied over the base field `Kc(Sⱼ, Cⱼ)` (`adjoin_adjoin_left`), which gives
  the generation with the sines and the cosines without reproving it.

CLI: `trigDn` after `trigXPn` (not elementary), `trigDe` at the end of the chain; the four
deciders `tDecideEH`, `tDecideNA`, `tDecideEHA`, `tDecideXPC` in this order on the normal form.
Decided now: `cos(e^{2x} + eˣ) sin 3x`, `e^{2x} cos(eˣ) sin x`, `cos(eˣ + e^{x/2}) cos x`
(base `e^{x/2}`, then `tDecideEHA`), `e^{−2x} cos(e^{−x}) sin x`, `sin(e^{3x} − eˣ) cos 2x`, and
the non-homogeneous `e⁻ˣ sin(eˣ) − cos(eˣ)` (elementary, `tDecideNA` after `e⁻ˣ = 1/eˣ`), which
`negExpD` could not read.

Not reached by this: two arguments that become equal after the normalization
(`cos(e^{2x}) cos((eˣ)²)`: `runTrigN` wants distinct arguments; the indices would have to be
merged), and `cos(e^{2x}) cos(eˣ) sin x` (after the normalization three exponentials
`exp(i v²)`, `exp(i v)`, `vⁱ`: not the shape `expHexp`; it is a sum of four terms of that shape
with different `a(v)`, so it needs the splitting theorem of §7c over `ℚ(i)(v)(vⁱ)` or over
`ℚ(i)(x)(eˣ)`).

### 7b. Several terms of one character (`Mixed/UnifiedExpPolyClass.lean`)

Two terms `a₁ m₁`, `a₂ m₂` with the same character have `m₁ = K m₂`, `K` a constant that the
equations do not fix — but `K ≠ 0`. The class is `(K a₁ + a₂) m₂`; the set of `(c₁, c₂)` for
which `(c₁ a₁ + c₂ a₂) m₂` is elementary is a subspace of `C²`. If exactly one term of a class is
not elementary, the subspace is the line of the other terms and the class is not elementary
**for every nonzero `K`**. So:

* **`xpDecideC`** (`xpDecideC_spec`, `xpDecideC_ok`): as `xpDecide`, and *not elementary* when
  a term of non-zero character is not elementary while every other term of its character is.
  Proof: the other terms of the class are removed from the sum (their sum is elementary,
  `HasElementaryIntegral.sub`), then the term is alone with its character and the argument of
  `xpDecide_spec` applies (`exists_class_groups`, `hasElementaryIntegral_term_of_sum'`). The
  decisions of the terms are computed once.
* `tDecideXPC` (`tDecideXPC_spec`) replaces `tDecideXP` in the CLI.
* `cos x² + x cos(x² + 1)`, `sin(x² + 1) − 2x cos x²`, `x cos(x² + 2) + sin x² + x sin(x² − 1)`
  are not elementary **without** the transcendence of `cos 1` (they were answered by
  `tDecideSN` under that hypothesis).
* Merging by normalization: terms that differ by `exp(k a)/exp(a)ᵏ` are merged by `trigDep`
  (§7a) under `RealizesF`, where the constant is `1` (`e^{2x} sin x² − x (eˣ)² cos x²`).
* What is left without answer: two terms of one character that are both not elementary
  (`cos x² + cos(x² + 1) = Re((1 + e^{i}) e^{ix²})`): the answer depends on the constant
  (`e^{i} ≠ −1`), which no equation of the differential field gives. `ExpRel` does not give it
  either (`exp(a + c) = exp(c) exp(a)` is not an integer relation between two nodes); writing
  `e^{i(x²+1)} = μ e^{ix²}` with a node `μ = e^{i}` and deciding over `ℚ(i)(μ)` needs `μ`
  transcendental (a combination `a₁ μ + a₂` must not vanish), which is the hypothesis of
  `tDecideSN`. To go further without it one would need the *parametric* Risch equation
  (the subspace above, not only the yes/no of `decideExp`): the class is not elementary for
  every nonzero value of the constants iff the subspace meets no point with all coordinates
  nonzero.

### 7c. Order (`trigXPs`)

`tDecideXPC` is asked before `trigS` on the inputs of `trigS` (at least two arguments, all
polynomials): `cos(x + 1) cos x`, `x sin(x + 1) cos(x − 2)`, `x cos(x² + 1) + x cos x²` are now
answered without the transcendence hypothesis. The route is computed once (`Thunk`) for its
three places in the chain.

### 7d. `x` outside the exponentials: `x cos(eˣ) cos x` (assessment)

Neither the tangent kind of MT nor a `decide4` is needed for this family; the right tool is the
splitting theorem of §6a over a larger base field.

* In the variable `v = eˣ` the field is `C(v)(log v)(vⁱ)(exp(i v))`: three levels above `C(v)`,
  outside `Tower.decide3` (two levels) whatever the order. So no shape of `Tower3Spec` reaches
  the whole field.
* But the integrand is a **sum of four terms** `(x/4) θ`, `θ = exp(± i x ± i eˣ)`, with
  coefficients in `F₀ = C(x)(eˣ)` and monomials in the exponentials `w = e^{ix}`,
  `τ = exp(i eˣ)`, whose logarithmic derivatives `i`, `i eˣ` are derivatives of elements of
  `F₀` (`i x`, `i eˣ`). This is the setting of `ExpPolySum`/`ExpPolyDep` with `C(x)` replaced by
  `F₀`:
  * **one term** is already decided: `(x/4) θ` lives in `C(x)(eˣ)(θ)`, `θ = exp(q)`,
    `q ∈ ℚ(i)[x][eˣ]`: the shape `expArgExp` (`aeFor_spec`, `decide3_expArgExp_code`), and the
    whole field is that one with `w` adjoined, an elementary extension
    (`hasElementaryIntegral_elementary_iff`, as `decideExp_exps`);
  * **the splitting** needs `hasElementaryIntegral_term_of_sum'` over `F₀`: in the proof,
    `PX`, `RX` become `F₀` (a differential subfield that contains the constants of the
    elementary extension, as `Fl x [eˣ]`); `GenP` asks `lᵢ = pᵢ′` with `pᵢ ∈ F₀` (true);
    `rde_split`, `liou_split` use the Laurent step at the top generator and are not specific
    to `C(x)`; the only place where `C(x)` is used is the base case `hom_base'`
    (`y′ = μ y`, `y ∈ C(x)`, `μ` a nonzero polynomial ⟹ `y = 0`). Over `F₀ = C(x)(eˣ)` the
    statement needed is: `y ∈ C(x)(v)`, `y′ = μ y`, `μ ∈ C[x][v]` ⟹ `y = 0` or `μ ∈ ℤ`
    (the polynomial part in `v` of a logarithmic derivative in `C(x)(v)` is an integer: the
    order of `y` at `v = 0`/`∞`; the other factors give proper fractions). The characters
    here are `i (c₁ + c₂ v)`, `c ∈ ℤ²`, never a nonzero integer, so the hypothesis `Out` holds.
    This lemma must be proved for an arbitrary field of constants (the constants grow in the
    elementary extension), so by hand (valuations at `v`, as in `ExpLaurentPole`), not by a
    certificate over `ℚ(i)`.
  * the Risch equation of a term, `y′ + i(±1 ± eˣ) y = x/4` in `C(x)(eˣ)`, has no solution
    (a Laurent solution in `eˣ` would have top degree `−1` and no lowest term), so
    `x cos(eˣ) cos x` is not elementary, as expected.
* Size: the generalization of `ExpPolySum.lean` + `ExpPolyDep.lean` to a base `C(x)(t₁)`,
  `t₁` an exponential of a polynomial (≈ 1000 lines, mostly a port), the base lemma (≈ 300),
  and a decider `xpar` with coefficients in `ℚ(i)(x, t₁)` and term decision by `expArgExp`
  (≈ 600, on the model of `UnifiedExpPolySum.lean`). The same theorem with `t₁` a primitive
  (`log x`: base lemma `y′ = μ y` in `C(x)(log x)` ⟹ `μ = 0`) gives item 2 of §6e
  (`∑ aₖ(x, log x) exp(pₖ)`), and with base `ℚ(i)(v)(vⁱ)` it gives `cos(e^{2x}) cos(eˣ) sin x`
  (§7a).
* What still needs the tangent kind (or a general n-level decider over `ℚ(i)`): sums of sines
  and cosines in a **denominator** over a field of height ≥ 2 (`x/(2 + cos(eˣ) cos x)`), where
  the integrand is not a Laurent polynomial in the exponentials, and curves.

### 7e. Next steps, in order

1. The splitting theorem over `C(x)(t₁)` (§7d) and its decider: `x cos(eˣ) cos x`,
   `cos(e^{2x}) cos(eˣ) sin x`, `∑ aₖ(x, log x) exp(pₖ)`.
2. The parametric form of the term decision (§7b) for classes with several terms that are not
   elementary.
3. Merging the indices of arguments that coincide after `normDep` (§7a).
4. Normal form of the constant coefficients in `xpar` (speed), the speed of the residue step
   of `integrateExpHexp` (gates `invOK`, `invOKA`), unchanged from §6e.
5. The MT tangent kind, now only for denominators and curves.

## 8. a73: the splitting theorem over a base field, and the base `C(x)(eˣ)`

### 8a. The abstract theorem (`Mixed/ExpSumBase.lean`, namespace `Differential.XB`)

Item 1 of §7e. `ExpPolySum.lean` + `ExpPolyDep.lean` are ported to a **base field**
`B = Fl x bs = C(x)(b₁)…(b_r)` inside the elementary extension `E` (`C = Const E`); the tower of the
generators is `Fl x (gs.map Prod.fst ++ bs)`, so `Fl`, `lin`, `mono`, `Ind`, `Out`, `stepCore`,
`rde_step_exponential_laurent`, `lpoly`, `peelL'`, `peelT'` are reused unchanged.

* `BaseOK x bs A` (`A : AddSubgroup E`, the admissible logarithmic derivatives):
  `closed : DerivClosed (Fl x bs)`, `sub : A ⊆ Fl x bs`, and
  `hom : μ ∈ A, μ ≠ 0, e ∈ B, e′ = μ e ⟹ e = 0`. This replaces `PX x` and `hom_base'`. A subgroup is
  enough: in the proofs of `hom_zero'`, `rde_split`, `liou_split` every `μ`, `g` is an integer
  combination of the `lᵢ`.
* `GenB x bs A gs`: `t ≠ 0`, `t′ = l t`, `l ∈ A`, `l = p′` with `p ∈ B` (the antiderivative is used in
  the step of `liou_split` with top exponent `0`, as in §6a).
* `hom_zero_b`, `rde_split_b`, `liou_split_b`: the three inductions, same proofs.
* **`liou_split_dep`**: the reduction of `ExpPolyDep` to independent generators, done **in `E`** on the
  Liouville relation (not in the field of the integrand, where `BaseOK` has no meaning): a basis of
  `Vsp gs`, the monomials `Tⱼ`, `Fl x (gs ++ bs) ≤ Fl x (gs' ++ bs)` (`Fl_le_of_mem`), and the solution
  `y` divided by the constant `K = t^e / T^{e'}`.

### 8b. The base `C(x)(v)`, `v = exp p(x)` (`Mixed/ExpSumBaseExp.lean`)

* `transcendental_expBase`: `v` transcendental over `C(x)` (`hom_base'`).
* **`hom_expBase`**: `μ ∈ PXV x v` (polynomials in `v` over `PX x`), `μ ≠ n · lv` for every integer `n`
  (`lv = v′/v`), `e ∈ C(x)(v)`, `e′ = μ e` ⟹ `e = 0`. The proof is shorter than the one planned in §7d
  (no valuation at `v`): write `μ = Q(v)`, `Q ∈ PX[X]`. If `deg Q = 0`, `μ ∈ PX` and `hom_zero'` for the
  tower `[v]` applies (`Out [(v, lv)] μ` is the hypothesis). If `deg Q ≥ 1`: `e = P(v)/D(v)`,
  `P′ D − P D′ = Q P D` in `C(x)[X]` and `deg P′ ≤ deg P` for the derivation `X′ = lv X`, so `P = 0`.
* **`hasElementaryIntegral_term_of_sum_expBase`** (in the field `L` of the integrand): `v′ = lv v`,
  `lv = p′ ≠ 0`, `p ∈ PX`; generators with `lᵢ ∈ PXV`, `lᵢ = pᵢ′`, `pᵢ ∈ RXV x v`; **`hspan`**:
  `lin gs c = n · lv ⟹ n = 0`; coefficients in `RXV x v`; distinct characters. Proof: `A = Vsp` of the
  images of the generators in `E`, `BaseOK` from `hom_expBase`, `liouville_strong`, `liou_split_dep`.
  `hspan` cannot be dropped: `∏ tᵢ^{cᵢ} = K vⁿ` would be in the base; the right statement without it
  takes the characters modulo `ℤ · lv` (not done).

### 8c. The decider (`Mixed/UnifiedExpSumBase.lean`)

* `Tower.decide3_expArgExp_exps`, `Tower.decide3_expExp_exps`, `Tower.decideExp_chain`: the decision in
  the subfield `Kc(x, t₁, t₂)` (resp. `Kc(x, t)`) is the decision in the field (further exponentials of
  values of trees over `x`, `t₁`; an `ExpChain`), by `hasElementaryIntegral_elementary_iff`.
* `Tower.chZero` (`chZero_spec`): `(∑ vⱼ qⱼ)′ = 0` decided on the code `GPoly.derivT (expW a₁) a`
  (`arg_w₃`, the model `M₁In`, `GPoly.isZero_iff`); it needs the injectivity of the second level
  (`exp_inj₂`, from `transcendental_expBase`). Characters are compared by `chZero` of differences
  (`lin_sub`), so no normal form of bivariate polynomials is implemented.
* `hspan` is proved from a syntactic gate, without computation: every node other than the base is
  `exp(i · r)` with `r` a polynomial in `x` and the base with rational coefficients (`gateN`,
  `kfreeP`), `a₁` a polynomial in `x` with rational coefficients. Then `lin gs c = i · s`,
  `s ∈ SQ {x, v}` (`lin_kappa`, `SQ_deriv`), and `kappa_span`: `i s = n lv` gives
  `P² + (n P_l)² = 0` in `ℚ[X][X]` (`ev2_inj`), impossible for `n ≠ 0` by the leading coefficients.
* `xparB` (`xparB_spec`, `grpXB_spec`): `xpar` with coefficients over `x`, `i` and the base
  (`toMEb`, `toMEb_RXV`). `exists_class_groups_S`: `exists_class_groups` for any subfield containing the
  constants.
* One term `c · m`, `m = t^v` (`decTB`): `chZero` of the exponent; if the monomial is a constant,
  `zDecB` decides `c` in the field of `x`, `v` and one exponential (the first unit vector for which a
  shape has its certificates); otherwise `termDecA` (`expArgExp`: needs the character of degree `≥ 1`
  in `v`), `termDecE` (`expExp`: exponent in `ℚ(i)[x]` independent of `a₁` over `ℚ(i)`), `termDecX`
  (`decideExp`: coefficient and exponent free of `v`, e.g. `(x/2) e^{ix}` in `x cos²(eˣ) cos x`).
* `xbDecide` = `xbFor a₁` for the unique node `exp(a₁)`, `a₁ ∈ ℚ[x]` (`baseNodes`); `tDecideXB` =
  `runTrigN xbDecide` under `xcount ≤ 256`. CLI: `trigXBn` after `trigXPn`, `trigXBe` after `trigXPe`,
  and `trigDep tDecideXB` as the fifth decider of `trigD0` (`cos(e^{2x}) cos(eˣ) sin x`: after
  `normDep` the nodes are `exp(i v²)`, `exp(i v)`, `exp(i x)` over the base `v`).
* Times: 0.1–0.3 s for 4–8 terms (about 25 ms a term: `decide3` once per term), 1.8 s for
  `D(x sin(eˣ + x)/(1 + eˣ))` expanded.

### 8d. Limits

* **Several terms of one character**, one of them not elementary: no answer (as `xpDecide`; the
  argument of `xpDecideC`, §7b, is not ported).
* **`a(x, v) e^{q(x)}` with `v` in the coefficient and `q′ ∈ ℚ(i) · a₁′ \ ℤ · a₁′`**
  (`x eˣ cos²(eˣ) cos x`: the term `x v e^{ix}`): the field is `C(x)(v)(vⁱ)`; `expExp` and `expHexp`
  refuse it (their independence certificates are over the constants `ℚ(i)`), and `ehFor` (§5) needs
  `x` absent. It needs `decide3` of a hyperexponential over `C(v)` with the logarithm `x = log v`
  inside the field (shape `hexpPrim` in the variable `v`: `t₁ = log v`, `t₂ = vⁱ`), with coefficients
  in `C(v, log v)`: a reading in the variable `v`, not done.
* **An exponent free of `v` obtained by cancellation** (`x sin(x + eˣ) sin(eˣ)`: `exp(i(x + v))/exp(i v)`):
  `termDecE`/`termDecX` take the polynomial from the nodes one by one (`polysO`, `qcombO`); the
  polynomial should be read from the code `argCode` of the combination instead (a lemma for the value
  of the code, which `arg_w₃` proves internally but does not export).
* **A coefficient that vanishes identically after `grpX`** is not recognized when it contains `v` and
  the exponent is free of `v` (`D(x sin(2eˣ + x))` written with `sin²(eˣ)`): a zero test of trees over
  `x`, `v` is missing (the same exported lemma would give it).
* **Real exponentials beside the base** (`e^{x²} x cos(eˣ) cos x`), nodes that are not `exp(i r)`:
  `kappa_span` is only the case "all characters in `i · ℚ[x, v]`". The general test is: `a₁′` is not
  in the `ℚ`-span of the characters, e.g. by a `ℚ`-linear functional (a coordinate of `ℚ(i)[x][v]`).
* **Characters that differ by `n · lv`**, and generators algebraic over the base
  (`exp(i eˣ + x/2)`): `hspan` fails; terms should be grouped modulo `ℤ · lv`, the monomial `vⁿ` moved
  into the coefficient.
* **The base `C(x)(log x)`** (`∑ aₖ(x, log x) exp(pₖ)`, item 2 of §6e): `ExpSumBase.lean` covers it as
  it stands (`bs = [log x]`); missing are (i) `BaseOK`: `e′ = μ e`, `μ ∈ C[x]`, `μ ≠ 0` has no solution
  in `C(x)(log x)` (a logarithmic derivative in a primitive extension has no polynomial part in
  `log x` and its part in `C(x)` is a logarithmic derivative there, then `hom_base'`), (ii) a copy
  of `xbFor` with `apFor`/`decide3_expArgPrim_code` for the term. Estimated 500 lines.
* The base `ℚ(i)(v)(vⁱ)` of §7d was not needed for `cos(e^{2x}) cos(eˣ) sin x`: the base `C(x)(v)`
  with the generators `exp(i v²)`, `exp(i v)`, `exp(i x)` decides it.

### 8e. Next steps, in order

1. Export from `arg_w₃` the value of the code of a tree (`eval₂ φ₁ t₁ (toPoly a) = tA.ev …`): it gives
   the zero test of coefficients and the polynomial of an exponent free of `v` (two limits of §8d).
2. The class argument of `xpDecideC` over the base.
3. The base `C(x)(log x)`.
4. The term `a(x, v) e^{c x}`, `c ∉ ℚ`, in the variable `v` (shape `hexpPrim` over `C(v)`).
5. `hspan` by a linear functional (real exponentials beside the base) and characters modulo `ℤ · lv`.
6. Unchanged from §7e: the parametric term decision, merging indices after `normDep`, the speed of
   `xpar`, the tangent kind for denominators and curves.

## 9. a75: the base `C(x)(log x)`, classes of one character over any base, the parametric equation

### 9a. The base `C(x)(v)`, `v = log(x − a)` (`Mixed/ExpSumBaseLog.lean`; item 3 of §8e)

`ExpSumBase.lean` is used as it stands with `bs = [v]`, `v′ (x − a) = 1`, `a` a constant, and the
group `A` of the characters inside the polynomials in `x`. The two missing facts are proved for an
arbitrary field of constants (the constants grow in the elementary extension, so no certificate over
`ℚ(i)` can be used):

* `no_prim_inv`: no `b ∈ C(x)` has `b′ (x − a) = 1`. With `b = P/D`:
  `(x − a)(P′ D − P D′) = D²`; `(x − a) P′` has degree `≤ deg P` and coefficient `deg P · lc P` there, so
  the coefficient of degree `deg P + deg D` of the left side is `(deg P − deg D) lc P lc D`: if
  `deg P ≠ deg D` the degrees `deg P + deg D` and `2 deg D` differ, if `deg P = deg D` the coefficient
  vanishes while `lc D² ≠ 0`. (The order at infinity; no factorization, no residue.)
* `transcendental_logBase` (`transcendental_primitive`), and **`hom_logBase`**: `e′ = μ e`, `μ ≠ 0` a
  polynomial in `x`, `e ∈ C(x)(v)` ⟹ `e = 0`. Not the proof sketched in §8d (polynomial part of a
  logarithmic derivative): `e = P(v)/D(v)`, `D P′ − P D′ = μ P D` in `C(x)[X]` with `X′ = 1/(x − a)`;
  the derivation does not raise the degree and the coefficient of degree `deg P + deg D` gives
  `d p′ − p d′ = μ p d` for the leading coefficients, i.e. `(p/d)′ = μ (p/d)` in `C(x)`: `hom_base'`.
* **`hasElementaryIntegral_term_of_sum_logBase`**: the copy of the theorem of §8b; no hypothesis
  `hspan` (the generators are exponentials of polynomials in `x`, `GenP`).

Not covered: exponents in `C[x][v]` (`x^x = exp(x log x)` beside sines: `e′ = μ e` then has the solutions
`(x − a)ⁿ`, the characters must be taken modulo `ℤ/(x − a)`, as `ℤ · lv` in §8d), and other primitives
(`atan x`, `log` of a polynomial of degree `≥ 2`: `no_prim_inv` is the affine case; in general the
statement is "`u′/u` is not a derivative in `C(x)`" for every constant field, a residue argument).

### 9b. The decider (`Mixed/UnifiedExpSumLog.lean`)

* `Tower.decide3_expPrim_exps`: the shape `expPrim` (`t₁′ = En/Ed`, `t₂ = exp a(x)`) decided in the
  subfield `Kc(x, t₁, t₂)` is the decision in the field with further exponentials of polynomials
  (`hasElementaryIntegral_elementary_iff`), as `decide3_expExp_exps`.
* `toMEn base`, `xparN`, `XOKN`, `grpXN_spec`: `toMEb`/`xparB` of §8c with a base node that is an
  exponential **or a logarithm**.
* `gDecL` (a tree over `x`, `v`, `t^c`, `t^c = exp(∑ cⱼ pⱼ)`): `decide3` of `expPrim` with the
  certificates; `termDecL` for a term of non-zero character, `zDecL` for a coefficient alone (the first
  unit vector with certificates), `decTL`; `clsAns` is the class rule of §7b.
* `xlFor u e`: nodes `i`, `log u`, exponentials of polynomials over `ℚ(i)`; `primChk` gives
  `(log u)′ = En/Ed`, `affChk` wants `En/Ed = c/(b + c x)` (so `u = αx + β` up to a rational factor) and
  the proof takes `a = −b/c`. `xlDecide` = `xlFor` for the unique primitive node; `tDecideXL` =
  `runTrigN xlDecide` under `xcount ≤ 256`.
* Times measured on the test inputs (`rtb --ref --time`): 26–141 ms, 4–8 terms.

### 9c. Classes of one character over any base (`Mixed/ExpSumClass.lean`; item 2 of §8e)

**`hei_term_of_class`**: for a subfield `S` of coefficients containing the constants and a splitting
theorem given as a hypothesis (`split`: in a list with pairwise distinct characters and coefficients in
`S`, a term of non-zero character is elementary when the sum is), a list `T` with pairwise distinct
exponent vectors, `s ∈ T` of non-zero character such that every other term of `T` with the character of
`s` is elementary: `HasElementaryIntegral (∑ T) → HasElementaryIntegral s`. The proof of `xpDecideC_spec`
(`HasElementaryIntegral.sub`, `exists_class_groups_S`) stated once; it is used by `xlFor_spec` and by
**`xbForC_spec`** (`Mixed/UnifiedExpSumBaseClass.lean`: `xbFor` with `clsAnsB`, the characters compared
by `chZero` of differences; `xbDecideC`, `tDecideXBC` replace `xbDecide`, `tDecideXB` in the tool, also
under `trigDep`). `x cos(eˣ + 1) cos x + eˣ sin(eˣ) cos x + cos(eˣ) sin x` is not elementary without a
hypothesis on `e^{i}`.

### 9d. Two terms of one character that are both not elementary: the parametric form (item 2 of §7e)

The subspace `V = {(K₁, …, K_m) : (∑ Kⱼ aⱼ) m₁ elementary}` of §7b, for `m = 2` and the base `C(x)`:

* `exists_rde_of_sum_poly` (`Mixed/ExpSumParam.lean`): `liou_split_dep` with the empty base
  (`BaseOK x [] A` from `hom_base'`), kept in its Risch form: in an extension `E` of the field there is
  `y ∈ C_E(x)` with `y′ + χ y = a_w`.
* **`rde_of_class2`**: two terms `s`, `s'` of one non-zero character, the other terms of that character
  elementary; `K = m_{s'}/m_s` is a constant, the two terms are merged into `(a_s + K a_{s'}) m_s`, the
  other terms of the class removed, the classes grouped: `y′ + χ y = a_s + k a_{s'}` with `k` a constant
  of `E`.
* **`no_rde_of_prde`**: `CPoly.prdeRationalG χ 1 A₀ A₁ D = none` excludes
  `y′ + χ y = A₀/D + k A₁/D`, `y ∈ C_E(x)`, for **every** constant `k` of `E`
  (`prdeRationalG_complete` is stated over an extension `S` of the constants; here
  `S = constants E`, `K = C_E(x) = Frac(S[X])` inside `E`, as in `hom_base'`).
* `xpPar` (`Mixed/UnifiedExpPolyParam.lean`): `frK` (a coefficient as a quotient of polynomials over
  `ℚ(i)`), `noComb`, `pairN`; *not elementary* when a term `s` of non-zero character is not elementary,
  some other term `t` has its character, the parametric equation of `(s, t)` has no solution, and the
  remaining terms of the class are elementary. So `V ∩ {K_s ≠ 0} = ∅` is proved **without any
  hypothesis on the constants**. `xpDecideP` = `xpDecideC` then `xpPar`; `tDecideXPP`, `xpDecideRP`.
* Decided now without the transcendence of `cos 1`: `cos x² + cos(x² + 1)/x`,
  `cos x³ + x cos(x³ + 1)`, `sin(x²)/x + cos(x² + 1)/x²`, `cos x cos(x²)/x + cos x cos(x² + 1)`.
* When the solver returns `(c, y)`: `V` is the line `K_{s'}/K_s = −c` (it is not `C²`, the terms being
  not elementary), and the class is elementary iff the constant `m_{s'}/m_s` **is** `−c`
  (`cos x² + cos(x² + 1)`: `c = 1`, `e^{i} = −1`?; `cos x² + x² cos(x² + 1)`: `e^{i} = 2i`?). In the
  abstract semantics (`Realizes`) both cases occur, so there is no answer; under the function semantics
  the constant is `e^{iη}` and the statement needed is only `e^{iη} ≠ −c` for the explicit
  `c ∈ ℚ(i)` — a per-instance hypothesis much weaker than the transcendence used by `tDecideSN`. It was
  not added: the hypothesis is about the realization of the *reading* (`ρ′` of `runTrigN_spec`), so it
  needs a `runTrigN_spec` whose decider is correct under a predicate of `ρ′` and the translation of the
  predicate to `S`, `C` (`K = (C₂ + i S₂)(C₁ − i S₁)`); `tDecideSN` keeps answering these inputs.

### 9e. Inputs without sine and cosine (`Mixed/UnifiedSumReal.lean`)

`xpDecide*`, `xlDecide` want the node `i`. `runReal D e = runTrigN D [0] (e + 0 · cos 0)`:
`runTrigN_spec` with `S = 0`, `C = 1` for the argument `0` (`runReal_spec`, for every `UOK D`); the
reading has the extra node `exp(i · 0)` of character zero and terms with the coefficient `0`. `xlDecideR`,
`xpDecideRP` at the end of the chain of `refTextE` (`sumX`): `exp(x²) + x exp(x² + 1)`,
`exp(x²) + exp(x² + 1)/x`, `log x exp(x²) + 2x log x exp(x² + 1) + exp(x² + 1)/x`.

### 9f. Limits

* The parametric rule is for **two** terms and the base `C(x)`: `prdeRationalG` has one parameter and
  rational-function coefficients. Classes with three terms that are not elementary need the
  `m`-parameter solver (the linear system of `prdeSolveGen` with `m` columns and its completeness over an
  extension of the constants); over the bases `C(x)(eˣ)`, `C(x)(log x)` the parametric equation lives
  inside `integrateExpArgExp`/`integrateExpPrim` and is not exported.
* Conditional answers on the value of the constants (§9d, last item) for the bases with `x` outside:
  `log x cos x² + log x cos(x² + 1)` and `x cos(eˣ) cos x + x cos(eˣ + 1) cos x` have no answer
  (`tDecideSN` reads one polynomial base and decides over `ℚ(i)(μ)(x)` with at most two exponentials).
* Items 3–5 of §8d are unchanged (`x eˣ cos²(eˣ) cos x`; `x sin(x + eˣ) sin(eˣ)`; the zero test of a
  coefficient with `v`).
* `xlFor`: one logarithm of an affine function; exponents free of the logarithm.

### 9g. Next steps, in order

1. `runTrigN_spec` with a predicate on the realization of the reading, then the hypothesis
   `m_{s'}/m_s ≠ −c` for classes whose parametric equation has a solution (§9d), over the three bases.
2. The `m`-parameter form of `prdeRationalG` (`V` for classes of any size: not elementary for every
   constant iff `V` lies in a coordinate hyperplane).
3. The parametric equation over `C(x)(log x)` and `C(x)(eˣ)` (a parametric `decide3`).
4. Unchanged from §8e: the value of the code of a tree exported from `arg_w₃` (items 4, 5 of §8d), the
   term `a(x, v) e^{cx}`, `c ∉ ℚ`, in the variable `v`, `hspan` by a linear functional, characters modulo
   `ℤ · lv` (also needed for `exp(x log x)` over the logarithm), merging indices after `normDep`, the
   tangent kind for denominators and curves.

## 10. a78: the parametric rule over the bases, answers where the constants decide, the value of the code

### 10a. The merged class, for any base (`Mixed/ExpSumPair.lean`, `UnifiedPairCore.lean`)

Items 1 and 3 of §9g start from one statement. **`class2_merge`**: for a subfield `S` of coefficients
containing the constants and a splitting theorem with an arbitrary conclusion `Q` (`split`: in a list
with pairwise distinct characters and coefficients in `S`, a term of non-zero character satisfies `Q`
when the sum is elementary), two terms `s`, `s'` of one non-zero character whose other class-mates are
elementary: if the sum is elementary there is a constant `K` with `K m_s = m_{s'}` and
`Q (a_s + K a_{s'}) m_s`. It is the proof of `rde_of_class2` (§9d) with `RX x` and the Risch conclusion
abstracted.

`pairFind nz same diff dT cand unc ns l` (`pairFind_spec`) works on the decisions of the terms:

* gate of a pair `(s, t)`: distinct exponent vectors, `nz s`, `same t s`, every other term is `s`, `t`,
  of another character (`diff`) or elementary; nothing is computed (no term is decided) when no two
  terms have one non-zero character;
* **`some none`** (*not elementary*, no hypothesis) when `unc s t`: the base proves that
  `(a_s + K a_t) m_s` is not elementary for every constant `K` (hypothesis `hunc` of the spec);
* **`some (some w)`** (*not elementary* when `w ≠ 0`), `w = m_t/m_s + c` as an expression (`monoU`,
  `cstU`): `t` is decided not elementary and `(a_s − c a_t) m_s` elementary, for a `c ∈ ℚ(i)` of the
  list `cand s t`. **`not_hei_pair_const`**: the class is `(a_s − c a_t) m_s + (K + c) a_t m_s`.

`cand` is only a proposal (the decision of the term `(s.1, a_s − c a_t)` checks it): the constant of
`prdeRationalG` over `C(x)` (`candP`), the quotient `a_s/a_t` at `x = 2`, `v = 3` (`candE`, `evQi`), the
constant of the parametric equation of the top coefficients over the logarithm (`candL`). The deciders
propose a `c` only when the exponents of the two monomials differ by a **nonzero** constant
(`trim (q_t − q_s)` of length `1`; `etaB` over `eˣ`), so that the hypothesis is true for the functions.

### 10b. The hypothesis on the realization of the reading (`Mixed/UnifiedTrigNK.lean`; item 1 of §9g)

`UOKN D`: an answer `some r` of `D : UE → Option (Option UE)` means *not elementary* in every
realization in which `UE.val x ρ w ≠ 0` when `r = some w`. **`runTrigNK_spec`** is `runTrigN_spec` for
such a `D` (the proof is the same up to the call of `D`): the hypothesis of the theorem is

    ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' κ = i → (∀ j < n, ρ' (exp(κ bⱼ)) = φ (C j) + i * φ (S j)) →
        (∀ s ∈ nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0

i.e. `w` does not vanish in any realization of the reading that extends the given one. For
`cos x² + cos(x² + 1)`: `w = exp(κ(x² + 1))/exp(κ x²) + 1`, i.e. `(C₂ + i S₂)(C₁ − i S₁) + 1 ≠ 0`
for both square roots `i` of `−1`: `e^{±i} ≠ −1`. The predicate is not translated to `S`, `C` by the
tool; the certificate line prints `W` and the reason why it holds for the functions (`m_t/m_s = e^h`,
`h ∈ ℚ(i)` nonzero: Lindemann–Weierstrass). The hypothesis is weaker than the one of `tDecideSN`
(`cos h` transcendental): one non-vanishing per answer. Like `tDecideSN`, the route is part of
`refTextE` (`trigPK`, just before `trigS`), so the three modes give the answer with its hypothesis.

`runRealK D e = runTrigNK D [0] (e + 0 · cos 0)` (`runRealK_spec`, `UnifiedPairPoly.lean`) is `runReal`
(§9e) for `UOKN`: `exp(x²) + exp(x² + 1)`, `log x exp(x²) + log x exp(x² + 1)` (`sumXK`, at the end of
the chain; the hypothesis is asked for `ρ′ κ = i`, `ρ′ (exp(κ · 0)) = 1`, `ρ′ = φ ∘ ρ` on the nodes).

### 10c. Necessary conditions for `y′ + χ y = a` in `C(x)(v)` (`Mixed/ExpSumRde.lean`; item 3 of §9g)

A parametric `decide3` was not needed. The splitting theorems are restated with the Risch equation kept
(`exists_rde_of_sum_expBase`, `exists_rde_of_sum_logBase`: the last lines of the proofs of §8b, §9a), and
two necessary conditions are proved for an arbitrary field of constants; both are *linear* in the
right-hand side, which is what the parameter needs.

* **`rde_top_logBase`** (`v = log(x − a)`, `μ ≠ 0` a polynomial in `x`): if `y′ + μ y = ∑_{k ≤ n} cₖ vᵏ`
  (`cₖ ∈ C(x)`) has a solution `y ∈ C(x)(v)`, then `z′ + μ z = cₙ` has a solution `z ∈ C(x)`. Proof:
  `y = P(v)/D(v)`, `D P′ − P D′ + μ P D = A D²`; the coefficient of degree `deg P + deg D` of the left
  side is `d² (z′ + μ z)`, `z = lc P / lc D`, non-zero by `hom_base'`; so `deg P − deg D = deg A` and
  `z′ + μ z = lc A` (if `deg A < n`, `cₙ = 0` and `z = 0`). No normality argument (the proof of
  `hom_logBase` with a right-hand side).
* **`rde_window_exp`** (`t′ = η t` transcendental over `F`, `G ∈ F[t]`, `e′ + (G₀ + r η) e ≠ 0` for
  `e ≠ 0`, `r ∈ ℤ`): if `y′ + G(t) y = B(t)` has a solution in `F(t)` and two monomials of `B` are always
  less than `deg G` apart, then `B = 0`. Proof: `y tᴺ` is a polynomial `Y` (`rde_regularAt_of_normal`
  at the primes other than `X`, any `N` beyond the order at `X`; `exists_polynomial_of_regularAt`);
  `Y′ − N η Y + G Y = B tᴺ`; the coefficient at the trailing degree `o` of `Y` is
  `Y_o′ + (G₀ + (o − N) η) Y_o ≠ 0` and the one at `deg Y + deg G` is `lc G · lc Y ≠ 0`.
  `rde_window_expBase` is the statement in `C(x)(v)` with lists of coefficients (`hsum`,
  `exists_poly_of_list`).

The deciders:

* `uncL` (`UnifiedPairLog.lean`): `rdV` of the two coefficients, the top numerators `N_s`, `N_t`, and
  `prdeRationalG χ 1 (N_s D_t) (N_t D_s) (D_s D_t)`: `none` ⟹ no `K` (`no_rde_of_prde`); `some (c, z)`
  with `prdeRationalG χ 1 (N_t D_s) 0 (D_s D_t) = none` ⟹ `K = −c` (`rde_of_prde`,
  `prde_const_unique`, `Mixed/ExpSumPrde.lean`), and then the decision *not elementary* of the term
  `(a_s − c a_t) m_s` closes the case (`log x cos x² + x² log x cos(x² + 1)`: `c = −2i`).
* `uncB` (`UnifiedPairExp.lean`): the exponent `Q = ∑ cⱼ aⱼ` (`qcV`, `rdP` of the arguments), the
  character `S = dVx a₁′ 0 Q` (`evV_dVx`: `(∑ qₖ vᵏ)′ = ∑ (qₖ′ + k a₁′ qₖ) vᵏ`), `d = |S| − 1` with
  `S_d ≠ 0`, `notIntMul S₀ a₁′` (a coefficient `j` with `a₁′ⱼ = 0 ≠ S₀ⱼ`, or with `S₀ⱼ/a₁′ⱼ` and its
  opposite not natural numbers, `HasNatTest`), `winOK d` (the degrees in `v` with a nonzero numerator in
  `a_s` or `a_t`), `nonProp` (a nonzero `2 × 2` minor of the coefficients of `D_t N_s`, `D_s N_t`: from
  `a_s + K a_t = 0`, `coef_lin_zero` gives `u + K w = 0` for every pair of coefficients).
  `x cos(eˣ) cos x + cos(eˣ + 1) cos x`: `χ = i(±1 ± v)`, `d = 1`, both coefficients of degree `0`.

### 10d. The value of the code (`Mixed/UnifiedPairV.lean`; item 1 of §8e) and `xbDecideC2`

`rdP base e` reads a polynomial tree over `x`, `i`, the base node (inverses of rational constants
allowed) as a list of `CPoly (NF)` — the coefficients of the powers of the base —, `rdV base e` a tree
with inverses of subtrees free of the base as (numerators, denominator in `x`); `rdP_val`, `rdV_val`:
the value of the tree is `evV` of the code. These are independent of `arg_w₃` (lists of `CPoly`, not
`GPoly (GFrac R)`), 500 lines with `addV`, `mulV`, `dVx`, `lcomb`.

`UnifiedExpSumBase2.lean`: `decTB2 = zeroC`, then `decTB`, then `qDec`:

* `zeroC`: the numerators of `rdV` of the coefficient are zero polynomials ⟹ the term is `0`;
* `qDec`: `Q = qcV` of the exponent vector, `qOfV Q = some q` (the coefficients of positive degree in
  `v` vanish) ⟹ the character is `q′(x)` (`qcV_lin`, `qOfV_val`) and the term is decided by
  `Tower.decide3` of the shape `expExp` (`termDecEq`) or by `Tower.decideExp` (`termDecXq`), with the
  theorems `decide3_expExp_exps`, `decideExp_chain` of §8c — whatever the nodes are one by one
  (`exp(i(x + v))/exp(i v)`).

`xbForC2_spec` is `xbForC_spec` with `hT` extended; `xbDecideC2`, `tDecideXBC2` replace `xbDecideC`,
`tDecideXBC` in the tool (also under `trigDep`), and `xbPair` uses `decTB2`. Items 4 and 5 of §8d are
closed: `x sin(x + eˣ) sin(eˣ)`, `x cos(eˣ) cos x cos(eˣ + x)` (not elementary),
`x (cos(x + eˣ) cos(eˣ) + sin(x + eˣ) sin(eˣ))` (`= x cos x`: one coefficient vanishes, the other
exponent is `±ix` after cancellation), the derivative of `x sin(2eˣ + x)` written with `sin²(eˣ)`.

### 10e. Times

`rtb --ref --time` on the Mac under load: 60–120 ms for the pairs over `C(x)`, 110–330 ms over the
logarithm, 0.6–1.3 s over `eˣ` (the terms are decided once by `tDecideXBC2`, once by the pair route:
8 terms, `decide3` each). The pair routes are computed once for their two places in the chain
(`pairT`).

### 10f. Limits

* **Three or more terms of one character that are not elementary** (`cos x² + cos(x² + 1) + sin(x² + 2)`
  is still answered by `tDecideSN`): `pairFind` asks every other class-mate to be elementary. Needs
  `class_merge` for a list (same proof) and the `m`-parameter form of `prdeRationalG`; over the bases
  the two necessary conditions are already linear in any number of parameters.
* **Over `eˣ`, coefficients outside the window** (`x cos(eˣ) cos x + x eˣ cos(eˣ + 1) cos x`: degrees
  `0` and `1`, `d = 1`): the full parametric recursion on the Laurent coefficients of `Y` is needed
  (from the top: `χ_d Y_g = B_{g+d}`, …), i.e. the parametric form of `integrateExpArgExp`. Also
  `χ₀ ∈ ℤ a₁′` (`x cos(eˣ) + x cos(eˣ + 1)`: `χ = ± i v`, `χ₀ = 0`; `rde_window_exp` wants
  `G₀ + r η ≠ 0` for every `r`) and coefficients with denominators in `v`.
* **Over the logarithm, below the top coefficient**: when the equations of the top coefficients of
  `a_s` and of `a_t` are both solvable, the constraint is at a lower power of `v`; the recursion
  `y_j′ + χ y_j = a_j − (j + 1) y_{j+1}/(x − a)` with `y_{j+1}` affine in `K` is not implemented.
* **Conditional answers under `trigDep`** (a `TOK` for answers under a hypothesis) are not given, nor
  the unconditional pair rule there (`tDecideXLU_tok`, `tDecideXBU_tok` exist and are not hooked).
* **Item 3 of §8d** (`x eˣ cos²(eˣ) cos x`: the term `x v e^{ix}`, the field `C(x)(v)(vⁱ)`): not done;
  the reading in the variable `v` (shape `hexpPrim` over `C(v)`, `t₁ = log v`) is unchanged from §8e.
* **Three nodes with additive arguments** (`2 sin(x + eˣ) sin(eˣ) + cos(x + 2eˣ) = cos x`): the
  monomials `exp(i(x + v)) exp(i v)` and `exp(i(x + 2v))` differ by a constant that is `1` only for the
  functions; `normDep` merges powers of one node, not sums of arguments. With the conditional rule the
  class would be answered under `K ≠ −c` — false here (`K = 1 = −c`): the gate "the exponents differ by
  a nonzero constant" refuses it, correctly. Merging the indices (§7e item 3) is the fix.

### 10g. Next steps, in order

1. `class_merge` for `m` terms and the `m`-parameter solver over `C(x)`; the top/window conditions over
   the bases with `m` parameters.
2. The parametric Laurent recursion over `eˣ` and the lower coefficients over the logarithm (a
   parametric `integrateExpArgExp`/`integrateExpPrim`, or the recursion on the codes of §10d).
3. The pair rules under `trigDep` (`TOK` and its analogue for `UOKN`).
4. Unchanged: the term `a(x, v) e^{cx}`, `c ∉ ℚ`, in the variable `v`; `hspan` by a linear functional;
   characters modulo `ℤ · lv`; merging indices after `normDep` (now also for sums of arguments); the
   tangent kind for denominators and curves.

## 11. a80: classes of several terms of one character, the edge of the window over `eˣ`, the level below the top over the logarithm, the pair rules after `normDep`

### 11a. A class of any size (`Mixed/ExpSumClassK.lean`; item 1 of §10g)

`class2_merge` for a list. **`hei_class_sum`** (`Differential.XB`): for a splitting theorem over a
subfield `S` of coefficients containing the constants, a list `T` of terms with pairwise distinct
exponent vectors and a term `s` of non-zero character, if the sum is elementary so is the sum of the
class of `s` (the terms of `T` with the character of `s`). Proof: the class is one term
`(s.1, ∑ a_u m_u/m_s)` whose coefficient is in `S` (`m_u/m_s` is a constant), the other terms keep
their characters, and `exists_class_groups_S` plus `split` give the claim. **`not_hei_class`**: if
every class-mate `u` is `(c_u a_s + d_u b) m_s` up to an elementary term, `c_u`, `d_u` constants, and
no constant `K` makes `(a_s + K b) m_s` elementary, then the sum is not elementary unless
`∑ c_u = 0`: the class is `((∑ c_u) a_s + (∑ d_u) b) m_s` up to an elementary term (`sum_red2`).
`b = 0` is one pivot `s` that is not elementary; `b = a_t` two pivots.

### 11b. The finder (`Mixed/UnifiedClassCore.lean`)

`Finder` is the type of `pairFind` and `FindOK F` the statement of `pairFind_spec`
(`pairFind_ok : FindOK pairFind`), so that `xpPairG`, `xlPairG`, `xbPairG` (`UnifiedPairPoly`,
`UnifiedPairLog`, `UnifiedPairExp`: the old deciders with the finder as a parameter; `xpPair =
xpPairG pairFind` etc., the old theorems are corollaries) are proved once for every finder.
`classFind` (**`classFind_ok`**) is `pairFind` (both of its rules, unchanged) followed by the reduction of
the class on pivots:

* pivots: two terms `s`, `t` of one non-zero character with `unc s t` (at most 12 pairs are tried,
  `clsCands2`), then one term `s` decided *not elementary* (`clsCands1`);
* every other term `u` (`clsInfo`): of another character (`diff`), elementary (its decision), the
  second pivot, or reduced: `(a_u − c a_t) m_u` decided elementary (no part in `W`), or
  `(a_u − c a_s) m_u` decided elementary (part `c m_u/m_s` in `W`), `c ∈ ℚ(i)` from `cand u s`
  (`redOne`; the constant is only proposed — the decision of that term checks it);
* `W = 1 + ∑ c_u m_u/m_s` (`clsOut`, `sumU`): `some none` (no hypothesis) when no class-mate is reduced
  on `s`, otherwise `some (some W)`; `pickU` prefers an answer without hypothesis among the pivots.

`lwOK`: a `W` is given only when the exponents of its monomials differ pairwise by nonzero constants
(through `cand`, which proposes a constant only then — `trim (q_t − q_s)` of length 1, `etaB`), so that
`W = 1 + ∑ c_u e^{h_u}` with distinct nonzero `h_u ∈ ℚ(i)`, `c_u ∈ ℚ(i)^×`, is not zero by the
Lindemann–Weierstrass theorem. As in §10b the hypothesis is the argument `hw` of the theorems (`W ≠ 0`
in the realizations of the reading), printed in the certificate line, never an axiom.

Not done: the `m`-parameter Risch equation over `C(x)` itself. The reduction on pivots covers the
classes whose members are pairwise related by a constant of `ℚ(i)` or by an elementary difference
(every class of the inputs `∑ aⱼ cos(p + hⱼ)` with one `a`), which is where the constants of the input
live; a class `a₁ m₁ + a₂ m₂ + a₃ m₃` with three pairwise unrelated coefficients and no pair excluded by
`unc` is still refused.

`UnifiedClassDec.lean`: `xpClass`, `xlClass`, `xbClass` (`xpClass_ok`, … `: UOKN`); `tDecideXPCK`,
`tDecideXLCK`, `tDecideXBCK` (`runTrigNK` of these, under the gates of `tDecideXP`, `tDecideXL`,
`tDecideXB`: `xcount ≤ 256`) replace `tDecideXPK`, `tDecideXLK`, `tDecideXBK` in `pairT`; `runRealK xpClass`,
`runRealK xlClass` replace `xpPair`, `xlPair` in `sumXK`.

### 11c. Over `eˣ`: the edge of the window (`Mixed/ExpSumRdeEdge.lean`, `uncB`; item 2 of §10g)

**`rde_edge_exp`** (`t′ = η t` transcendental over `F`, `G ∈ F[t]` of degree `d ≥ 1`): the monomials
of `B` in degrees `lo ≤ k ≤ hi ≤ lo + d` and `e′ + (G₀ + r η) e ≠ 0` for `e ≠ 0` and **only the integers
`r ≤ hi − d`**; if `y′ + G(t) y = B(t)` has a solution in `F(t)`, there is `z ∈ F` with
`z′ + (G₀ + lo η) z = B_lo` and `lc(G) z = B_{lo+d}` (the solution is `z t^lo`). Proof as for
`rde_window_exp`: `Y = y tᴺ` is a polynomial; the top term gives `deg Y + d ≤ hi + N`, so the trailing
exponent `o − N ≤ hi − d` where the homogeneous equation is excluded; hence `o − N = lo` and
`deg Y = o`. `rde_edge_expBase` is the statement in `C(x)(v)` with lists; `edge_alg` turns the two
conditions for `B_s + K B_t` into one identity `U + K W = 0` between numerators. The decider `edgeB`
(`uncB` = the window rule of §10c **or** the edge): `S_d ≠ 0`, `hi ≤ lo + d`, nothing below `lo`,
`intOK S₀ a₁′ (hi − d)` (`S₀ + r a₁′ ≠ 0` for `r ≤ hi − d`: never an integer multiple, or `S₀ = −m a₁′`
with `m > hi − d`, `intCands`, `HasNatTest`), and `noK U W` (a coefficient of `U` where `W` vanishes, or
a nonzero minor). This covers both limits of §10f:

* coefficients outside the window: `x cos(eˣ) cos x + x eˣ cos(eˣ + 1) cos x` (degrees 0 and 1, `d = 1`);
* `χ₀ ∈ ℤ a₁′`: `x cos(eˣ) + cos(eˣ + 1)` (`χ = ±i v`, `χ₀ = 0`, `lo = hi = 0`, only `r ≤ −1` matters).

`candEd` (in `candB2`, under the gate of `candB`): the constant of the edge identity, `c = U_j/W_j` at
the first `j` with `W_j ≠ 0`, proposed for the rule "`(a_s − c a_t) m_s` elementary" of `pairFind` and
for the reductions of `classFind` (a proposal only: the decision of that term checks it, so nothing is
proved about it). `x eˣ cos(eˣ) + cos(eˣ + 1)`: the class `(x v + K)/2 · e^{iv}` is elementary only for
`K = −i` (`y = −i x/2 · e^{iv}`); the answer is *not elementary* under `W = e^{i(eˣ+1)}/e^{ieˣ} + i ≠ 0`
(`e^i ≠ −i`, Lindemann–Weierstrass); also `x eˣ cos(eˣ) + sin(eˣ + 1)` (`W = e^i − 1`),
`x eˣ sin(eˣ) + 2 cos(eˣ + 1)` (`W = e^i + 2`).

`rde_deg0_exp`, `rde_deg0_expBase`: a coefficient free of `t` (`d = 0`, `G = g ≠ r η`): the equation
decouples, `z_j′ + (g + j η) z_j = B_j` for every `j`. Used by `vDec` (`Mixed/UnifiedExpSumBaseV.lean`,
`vDec_spec`): the decision of a term `a(x, v) e^{q(x)}` level by level (`vLevel`: `prdeRationalG`, and
`solOK`/`solOK_val` for the solutions); built and proved, **not hooked** (it is the term decider that
item 3 of §8d needs inside `decTB2`; `hrde` is the restated splitting theorem).

### 11d. Over the logarithm: the level below the top (`rde_top2_logBase`, `uncLn`)

**`rde_top2_logBase`** (`v = log(x − a)`, `μ ≠ 0` polynomial): if `y′ + μ y = ∑_{k ≤ n+1} cₖ vᵏ` has a
solution in `C(x)(v)` and `z ∈ C(x)` solves the top equation `z′ + μ z = c_{n+1}`, then
`w′ + μ w = cₙ − (n + 1) z v′` has a solution in `C(x)` (`rde_top_logBase` for `y − z v^{n+1}`).
`uncLn` (`UnifiedPairLog.lean`): `parNo` (the old rule of `uncL`) on the top coefficients; or, when the
equations of the two top coefficients have solutions `Y_s/D_s`, `Y_t/D_t` (`prdeRationalG`, checked by
`solOK`; then `z = Y_s/D_s + K Y_t/D_t` by uniqueness, `μ` a nonzero polynomial), `parNo` on the
coefficients of `v^{n−1}` with right-hand sides `c_{n−1} − n (Y/D) v′`, `v′ = En/Ed`. `cand2L` proposes the
constant of that equation. `log²x · x cos x² + log x cos(x² + 1)` is now decided (no hypothesis).

### 11e. The pair and class rules after `normDep` (`UnifiedClassDec.lean`; item 3 of §10g)

`TOKN T`: the statement of `runTrigNK_spec` for a function on `UTN`. `trigDepK T` = `T` on the normal
form of `normDep` when `depOK`; **`trigDepK_spec`**: for a `TOKN T`, an answer `some r` means *not
elementary* in the function semantics (`RealizesF`), under the hypothesis on `W` for the realizations
of the reading of the **normal form** (`ρ′ = φ ∘ ρ₁` on its nodes, `ρ₁` the realization given by the
plan). `tDecideXPCK_tok`, `tDecideXLCK_tok`, `tDecideXBCK_tok`. In `refText`: `trigDPU` (no hypothesis)
just after `trigDn`, `trigDPK` (under `W ≠ 0`) just after `trigPK`, both from one thunk `depPairT`.
`noHypT`, `noHypT_tok : TOKN T → TOK (noHypT T)` are the answers without hypothesis as a `TOK` (not used
by the tool). `x cos(e²ˣ + eˣ) cos x + cos(e²ˣ + eˣ + 1) cos x` (no hypothesis),
`x cos(e²ˣ + eˣ) cos x + x cos(e²ˣ + eˣ + 1) cos x` (under `W ≠ 0`).

### 11f. Times and vectors

`rtb --time` on the Mac under load: classes over `C(x)` 50–210 ms, over the logarithm 110–420 ms, over
`eˣ` 0.25–1.5 s for two terms and 5–6 s for three terms beside `cos x` (each term is decided by
`decide3`, and each reduction `(a_u − c a_s) m_u` once more); `trigDepK` with three terms over
`e²ˣ + eˣ` takes 8.6 s (not a vector). 34 vectors (`tests/integrals.txt`, comment `# a80`), all
checked in the four modes (slowest 5.6 s); sympy's `risch_integrate` (sympy 1.14, on the input
rewritten with `exp`) agrees on the 26 that it handles; the 8 that mix `cos x` with `cos(eˣ)` (sympy:
"non-rational coefficients") were checked by hand on the Laurent recursion of each class (highest
term, then the lowest term, where `y_L′ + (L ± i) y_L = 0` has no rational solution).

### 11g. Limits

* The `m`-parameter Risch equation over `C(x)` and over the bases (11b): classes whose coefficients are
  not pairwise related.
* `x eˣ cos(eˣ) + x cos(eˣ + 1)` (not elementary for every constant `K`) and
  `x e²ˣ cos(eˣ) + cos(eˣ + 1)` (elementary only for `K = 1`: `y = (−i x v + 1 + x)/2`; not elementary
  for the functions, `e^i ≠ 1`): the edge rule needs `χ₀ + r a₁′ ≠ 0` for `r ≤ hi − d = 0`, and `r = 0` fails (`χ₀ = 0`); the full parametric
  Laurent recursion (from the top, then the levels down to the lowest one) is still missing. Refused
  (as before: "unsupported").
* Item 3 of §8d (`x eˣ cos²(eˣ) cos x`): `vDec` is ready; it must enter `decTB2` with the restated
  splitting theorem for the Risch equation of a term with `q′ ∉ ℚ a₁′`.
* Three nodes with additive arguments (§10f) unchanged.

### 11h. Next steps, in order

1. The parametric Laurent recursion over `eˣ` (all levels, `x eˣ cos(eˣ) + x cos(eˣ + 1)`).
2. Hook `vDec` in `decTB2` (item 3 of §8d).
3. The `m`-parameter solver (`prdeRationalG` with a list of right-hand sides) for classes with
   unrelated coefficients.
4. Unchanged: merging indices after `normDep` (also for sums of arguments); the tangent kind.

## 12. a82: `vDec` in the term decision over `eˣ`, the Laurent recursion over `eˣ`, classes with unrelated coefficients over `C(x)`

### 12a. A coefficient with the base and an exponent free of it (`UnifiedExpSumBase2.lean`; item 3 of §8d, item 2 of §11h)

`decTB2` = `zeroC`, `decTB`, `qDec`, then **`vDec`** (§11c). **`vDec_tvx`** is `vDec_spec` for a term `s`
of the reading: the Risch equation of the term alone, `hrde` of `vDec_spec`, comes from
`exists_rde_of_sum_expBase` with the one-term list `[(s.1, a_s)]` (the character `q′ ≠ 0` is the non-zero
character; `hgsB`, `hspan`, `gen` are those of the context). Both proofs that unfold `decTB2`
(`xbForC2_spec`, `xbPairForG_spec`) get a fourth branch `vDec_tvx …`; the old `qDec` branch is unchanged
under a `split`. So `tDecideXBC2`, the pair and class routes over `eˣ` and `trigDep tDecideXBC2` all use it.

* `x eˣ cos²(eˣ) cos x`: the terms `x v e^{±ix}/4` (`q′ = ±i`, `a₁′ = 1`, `vⁱ` — refused by `expExp`)
  are elementary by `vDec` (level `j = 1`: `z′ + (±i + 1) z = x/4`, a polynomial solution), and
  `x v e^{i(±x ± 2v)}/8`, alone in its class, is not (`expArgExp`): *not elementary*. Also
  `x eˣ cos x cos²(eˣ) + eˣ cos(eˣ)`, `x e²ˣ sin x cos²(eˣ)` (through `normDep`).
* `x eˣ cos x (sin²(eˣ) + cos²(eˣ))`, `x eˣ cos x cos²(eˣ) − x eˣ cos x cos(2eˣ)/2`: the coefficients of
  `e^{i(±x ± 2v)}` vanish (`zeroC`), the terms `x v e^{±ix}` are elementary by `vDec`: *elementary*.

### 12b. The Laurent recursion over `eˣ` (`ExpSumRdePoly.lean`, `UnifiedPairLau.lean`; item 1 of §11h)

* **`Differential.rde_poly_exp`** (`t′ = η t` transcendental over `F`, `deg G = d ≥ 1`,
  `e′ + (G₀ + r η) e ≠ 0` for `e ≠ 0` and **the negative integers `r` only**): a solution `y ∈ F(t)` of
  `y′ + G(t) y = B(t)`, `B` a polynomial, is a polynomial `Z(t)` with `Z_k = 0` when `deg B < k + d` and
  `Z_k′ + k η Z_k + (G Z)_k = B_k` for every `k`. Proof: `Y = y tᴺ` is a polynomial (as in
  `rde_window_exp`); at the trailing degree `o`, `o < N` would give the homogeneous equation at
  `o − N < 0`, so `tᴺ ∣ Y`; the leading coefficient `lc G · lc Y` gives `deg Z + d ≤ deg B`; the
  coefficients of `Y′ − N η Y + G Y = B tᴺ` at `k + N` give the equations.
  **`Differential.XB.rde_poly_expBase`**: the statement in `C(x)(v)` with lists, the convolution written
  `∑_{j ≤ d} [j ≤ k] S_j z_{k−j}` (`sum_range_ite_of_coeff`).
* The equations of the degrees `k ≥ d` give `z_{k−d} = (B_k − z_k′ − k a₁′ z_k − ∑_{j<d} S_j z_{k−j})/S_d`:
  the solution is determined by the right-hand side, affine in the constant `K` of `B = a_s + K a_t`. No
  Risch equation is solved at any level when `d ≥ 1` — only the equations of the degrees `k < d` remain,
  and they are linear identities in `K`. (For `d = 0` the levels decouple, `rde_deg0_expBase`; that is
  `vDec`, one parameter-free equation per level.)
* `lauL` computes `z_{c−1}, …, z₀` from the top (`c = max(|a_s|, |a_t|) − d`) as affine forms `a + K b` of
  rational functions over `ℚ(i)` (`RF`: numerator and denominator, no gcd; `AF`; the only division is by
  `S_d`), `lauR` is the equation of the degree `k` minus its right-hand side, `lauCons` the pairs
  `(U_k, W_k)` of cross-multiplied numerators for `k < d`. **`Uni.lauCons_spec`**: for every solution
  `y ∈ C(x)(v)` and constant `K`, `U_k + K W_k = 0` coefficient by coefficient (induction from the top:
  the computed forms evaluate to the coefficients of the solution, `evAF`, their denominators are
  nonzero by construction, `dnAF`).
* `uncB` (`UnifiedPairExp.lean`) is now **`lauOK`** or the window rule or the edge rule: `d ≥ 1`, `S_d ≠ 0`,
  `intOK S₀ a₁′ (−1)` (`S₀ + r a₁′ ≠ 0` for `r ≤ −1`), `c ≤ 3` (the denominators square at each level),
  and a pair `(U, W)` that no constant satisfies (`noK`). `candLau` (in `candB2`, under its gate): the
  constant `c = U_j/W_j` at the first `j` with `W_j ≠ 0`, a proposal for the conditional rule, checked by
  the decision of `(a_s − c a_t) m_s`.
* `x eˣ cos(eˣ) + x cos(eˣ + 1)`: `χ = i v`, `B = (x v + K x)/2`; the degree 1 gives `z₀ = −ix/2`, the
  degree 0 asks `z₀′ = K x/2`, impossible: *not elementary*, no hypothesis. Also `x eˣ sin(eˣ) + x sin(eˣ + 1)`,
  `x eˣ cos(eˣ) + x² cos(eˣ + 1)`, and with `d = 2` after `normDep` `x e²ˣ cos(e²ˣ) + x eˣ cos(e²ˣ + 1)`,
  `x cos(e²ˣ) + x eˣ cos(e²ˣ + 1)` (`χ₀ = 0`: the edge rule needs `χ₀ + 0 · a₁′ ≠ 0`). 
  `x e²ˣ cos(eˣ) + cos(eˣ + 1)`: `z₁ = −ix/2`, `z₀ = (1 + x)/2`, the degree 0 asks `K = 1`; `candLau` proposes
  `c = −1`, the term `(a_s + a_t) m_s` is decided elementary and `a_t m_t` not, and the answer is *not
  elementary* under `W = m_t/m_s − 1 ≠ 0` (`e^{i} ≠ 1`, Lindemann–Weierstrass), through `trigDepK`.

### 12c. Classes with unrelated coefficients over `C(x)` (`PrdeMulti.lean`, `UnifiedClassMulti.lean`; item 3 of §11h)

* `CPoly.prdeConsL` (**`prdeConsL_complete_map`**): `P₁ Y′ + P₀ Y = A₀ − ∑ cⱼ Aⱼ` for some constants? The
  loop `odeLoopGen` once per right-hand side; the residual of the combination is the combination of the
  residuals. This is proved from `odeLoopGen_prel` (one parameter) used twice — with the identity of `S`
  (`loop_lin`: the loop over `S` is linear) and with the extension `ι` (`loop_map`) — by induction on the
  list (`loop_lcomb`), so the step lemma is not redone for lists; then `linSolve` on the residuals (with
  the homogeneous track when there is one, `limitedCrit`), complete over every extension of the constants
  (`linSolve_complete_map`). `prdeConsFull`, **`prdeRationalM`** (`prdeRationalM_complete`) are
  `prdeSolveFull`, `prdeRationalG` with a list of right-hand sides (`degL`, `lcombS_mulD`).
* **`Differential.XB.no_rde_of_prdeM`**: `prdeRationalM χ 1 A₀ As D = false` excludes
  `y′ + χ y = A₀/D + ∑ Kⱼ Aⱼ/D` (`sumKA`), `y ∈ C_E(x)`, for all constants `Kⱼ` of `E`.
* **`Differential.XB.hei_class_red`**: `hei_class_sum` minus the class members that are elementary: the
  merged term `(∑ a_u m_u/m_s) m_s` over the remaining members is elementary when the sum is.
* `Uni.multiRule` (**`multiRule_spec`**, for any base; the context of `FindOK` and a test `uncM s R` that
  excludes `(a_s + ∑_{u ∈ R} K_u a_u) m_s` elementary for all constants `K_u`): a pivot `s` of non-zero
  character not decided elementary, every term `same` or `diff` of `s`, at least two other class-mates not
  decided elementary (`multiR`). `uncPM`: the coefficients over one denominator (`frAcc`, `frAcc_spec`)
  and `prdeRationalM` false. **`Uni.xpMulti`** (`xpMulti_spec`, `xpMulti_ok : UOK`; the reading of
  `xpPairG`, and the gate "three terms of one non-zero character" before any term is decided),
  `tDecideXPM` (`runTrigN`, `tDecideXPM_tok`), `xpMultiR` (`runReal`). CLI: `trigXPM` just after `trigPU`,
  `sumXM` after `sumX`, before the conditional `sumXK`.
* *Not elementary, no hypothesis*: `exp(x²) + exp(x² + 1)/x + exp(x² + 2)/(x + 1)`,
  `cos x² + cos(x² + 1)/x + cos(x² + 2)/(x + 1)` (before: `tDecideSN`, under the transcendence of `cos 1`),
  `sin x² + cos(x² + 1)/x + sin(x² + 2)/(x + 1)`, `exp(x²)/x + exp(x² + 1)/x² + exp(x² + 2)/(x − 1)`, and
  four terms `… + exp(x² + 3)/(x − 1)`. Modulo the image of `y ↦ y′ + 2x y`, `C(x)` has the classes of `1`,
  `1/x` and of the simple poles `1/(x − a)` (`1/x² ≡ 2`), so these coefficients are independent there.
  When they are dependent (`exp(x²) + exp(x² + 1)/x + exp(x² + 2)(1 + 1/x)`) `prdeRationalM` finds a
  solution and no answer is given (the class is elementary for one line of constants).

### 12d. Times and vectors

`rtb --time` on the Mac under the load of two benchmarks: `vDec` inputs 125–200 ms, the Laurent rule
0.2–0.45 s, the classes with several parameters 40–230 ms. 16 vectors (`# a82`), all checked in the four
modes; sympy's `risch_integrate` (on the input rewritten with `exp`) agrees on the 11 of §12b and §12c and
fails on the 5 that mix `cos x` with `cos(eˣ)` ("non-rational coefficients"); of those, the two elementary
ones are `x eˣ cos x` and `x eˣ cos x/2` (checked by sympy after `trigsimp`), and the three others were
checked by hand on the Laurent recursion of the class `e^{i(x+2v)}` (`z₀ = −ix/16`, `z₀′ + i z₀ ≠ 0`;
for `x e²ˣ sin x cos²(eˣ)`, `z₁`, then `z₀ ≠ 0` a polynomial with `z₀′ ± i z₀ ≠ 0`).

### 12e. Limits

* The rule with several parameters is over `C(x)` only. Over `C(x)(log)` and `C(x)(eˣ)` the conditions
  (`rde_top_logBase`, `lauCons`) are linear in any number of parameters, but `lauCons` carries one
  parameter and `uncL` uses the solver with one.
* A dependent class (`V` a line or more) has no answer: the conditional answer would need `W` for every
  point of `V`, a hypothesis on several numbers `e^h`.
* `lauOK`: at most three coefficients (fractions without gcd); the conditions `U_k + K W_k = 0` are
  tested one by one (`noK`), not as a system: two conditions each satisfiable by a different `K` are
  refused (no input of the tests has `d ≥ 2` with two live conditions).
* Item 4 of §11h, three nodes with additive arguments (`2 sin(x + eˣ) sin(eˣ) + cos(x + 2eˣ) = cos x`): not
  done — the relation `exp(i(x + 2v)) = exp(i(x + v)) exp(i v)` holds for the functions only and must be a
  `normDep` plan (linear relations between the arguments, not only multiples of one node).

### 12f. Next steps, in order

1. `lauCons` and the level below the top over the logarithm with a list of parameters (`prdeConsL` for the
   logarithm's levels), and `multiRule` over the two bases.
2. Merging the indices after `normDep` for arguments related by a `ℚ`-linear relation (item 4 of §11h).
3. Unchanged: `hspan` by a linear functional (real exponentials beside the base); characters modulo
   `ℤ · lv`; the tangent kind for denominators and curves. (Item 3 of §8d, the term `a(x, v) e^{q(x)}`
   with `q′ ∈ ℚ(i) a₁′`, is closed by §12a.)

## 13. a85: several constants over the logarithm and over `eˣ`, relations between the constants

### 13a. The rule with a relation (`Mixed/ClassMultiK.lean`; item 1 of §12f, item 2 of §12e)

The merged class of a pivot `s` is `(a_s + ∑_{u ∈ R} K_u a_u) m_s`, `R` the class-mates not decided
elementary, `K_u = m_u/m_s` constants. **`Uni.merged_hei`** is the core of `multiRule_spec` stated once: if
the sum is elementary, so is the merged class, the `K_u` are constants and the members of `R` are terms of
the list. A test of the base `relM s R` now returns a **relation** `(c₀, c_u)` over `ℚ(i)` (as pairs
`(p, q)`, `p + q i`) with the hypothesis (`hrel`): every choice of constants `K_u` that makes the merged
class elementary has `c₀ + ∑ c_u K_u = 0`. **`Uni.multiRuleK_spec`** (any base, the context of `FindOK`
plus `hnsv`): an answer `some r` means *not elementary* when `r = some W` does not vanish:

* `some none` (no hypothesis) when the relation is `c₀ = 0` with `c₀ ∈ ℚ^×`, or `c K_u = 0` with one
  `c ∈ ℚ^×` (the quotient of two monomials is not zero: `mono_ne_zero'`);
* `some (some W)`, `W = c₀ + ∑ c_u m_u/m_s` (`relW`, `relW_val`; the zero coefficients left out), under the
  gate `lw` of the base: the exponents of the monomials of `W` differ pairwise, and from the pivot, by
  nonzero constants of `ℚ(i)` (`lwP`: `trim (q_u − q_s)` of length one; `lwB`: `etaB` nonzero), so that `W`
  is a combination of `e^{h_u}`, `h_u ∈ ℚ(i)` distinct and nonzero, with coefficients in `ℚ(i)` — not zero
  by the Lindemann–Weierstrass theorem (the hypothesis of the theorem, printed by the tool).

`multiRuleK k` asks for at least `k` class-mates in `R` (`k = 2` over `C(x)` and the logarithm, where the
pair rules are complete for two terms; `k = 1` over `eˣ`, where the system test also helps pairs).

### 13b. Relations over `C(x)` (`ClassMultiK.lean`, `UnifiedMultiPoly.lean`; item 2 of §12e)

The constants `(K₀, …, K_m)` for which `y′ + χ y = ∑_j K_j A_j/D` has a solution `y ∈ C_E(x)` form a vector
space (the equation is linear in `(y, K)`). So a linear form `ℓ = ∑ c_j K_j` vanishes on it as soon as there
is no solution with `ℓ = 1`: **`Uni.relQ`** solves `ℓ = 1` for the first `K_{j*}` with `c_{j*} ≠ 0`
(`relSplit`) and asks `prdeRationalM` on `A_{j*}/c_{j*}` with the parameters `A_j − (c_j/c_{j*}) A_{j*}`;
**`rel_of_relQ`**: `false` there ⟹ `∑ c_j K_j = 0` for every solution (a solution with `ℓ = t ≠ 0` scaled by
`1/t` would contradict `no_rde_of_prdeM`). The candidate forms are the reduced rows of the residuals of the
elimination loop (`resRows`, `rrefAux`, `relCands`, untrusted: at most six are checked). **`relPar`**
(`relPar_spec`): `prdeRationalM` false — the relation `1 = 0` (no constants) — or the first checked
candidate, normalized to `c₀ = 1` when `c₀ ≠ 0` (`toQQ`). `xpMultiK` (`xpMultiK_spec : UOKN`) is `xpMulti`
with `multiRuleK` and `relPM` (`frAcc`, then `relPar`); `tDecideXPMK`, `runRealK xpMultiK`.

* `exp(x²) + exp(x² + 1)/x + exp(x² + 2)(1 + 1/x)`: modulo the image of `y ↦ y′ + 2xy` the classes of `1` and
  `1/x` are independent; on the pivot `exp(x² + 2)`, `(1 + K₁)[1] + (1 + K₂)[1/x] = 0`: the relation
  `1 + K₂ = 0` with `K₂ = e^{−1}`; *not elementary* under `W = 1 + e^{x²+1}/e^{x²+2} ≠ 0`.
* `cos x² + cos(x² + 1)/x + cos(x² + 2)(1 + 1/x)`: `W = 1 + e^{i} ≠ 0`.

### 13c. Several parameters over the logarithm (`UnifiedMultiLog.lean`; item 1 of §12f)

`accL` (`accL_spec`) puts a list of pairs `(N_j, D_j)` over one denominator; **`relND`** (`relND_spec`) is
`relPar` for `y′ + χ y = N₀/D₀ + ∑ K_j N_j/D_j`. **`relLM`**: `rdV` of the pivot and of the class-mates
(`mapO`), `n = degLM` (every list of length `≤ n + 1`), then

* the coefficients of `vⁿ` (`rde_top_logBase` applied to the merged coefficient list `csF`, the coefficients
  `c_{s,k} + ∑ K_u c_{u,k}` built by `lcomb` one class-mate at a time: `csF_hsum`, `csF_getD`);
* or, when every top equation has a solution `Y_j/D_j` (`solL`: `prdeRationalG`, checked by `solOK`), the
  coefficients of `v^{n−1}` with the right-hand sides `(N_{j,n−1} Ed − n Y_j En)/(D_j Ed)` (`lev2`):
  `z = Y_s/D_s + ∑ K_u Y_u/D_u` solves the merged top equation (`sum_deriv_lin`), and
  `rde_top2_logBase` gives the equation of the next level, again linear in the constants.

**`xlMultiK`** (`xlMultiForK_spec`, `xlMultiK_ok : UOKN`; the reading and the gates of `xlPairForG`),
`tDecideXLMK`, `runRealK xlMultiK`. `log x cos x² + cos(x² + 1)/x + log x cos(x² + 2)/(x + 1)`: the top
coefficients `1/2`, `0`, `1/(2(x + 1))`, no constants (no hypothesis).
`log x exp(x²) + log x exp(x² + 1)/x + log x exp(x² + 2)(1 + 1/x)`: under `W = 1 + e^{−1} ≠ 0`.

### 13d. The Laurent recursion with several constants (`UnifiedPairLauM.lean`, `UnifiedMultiExp.lean`)

`AFM` is a list of rational functions, one per constant (`K₀ = 1` the pivot), `evM ks a = ∑ K_j a_j`;
`afAddM`, `afSubM` (`zipWith`, `afZip_val`), `afMulM`, `afDivM`, `afDerM` (`afMap_val`, `afDerM_val`: the
constants have derivative `0`), `afSumNM`; `lauStepM`, `lauLM`, `lauRM` are `lauStep`, `lauL`, `lauR` on
these forms, the right-hand side `bAtM cols k = (N_{j,k}/δ_j)_j`. `rfCommon` puts the final form over one
denominator (`rfCommon_val`), and `coef_lin_zeroL` (`∑ K_j U_j(x) = 0` with constants `K_j` ⟹ coefficient by
coefficient; the polynomial `∑ C(K_j) U_j` over the constants vanishes at the transcendental `x`) gives
**`lauRowsM`**: one row `(U_{k,j,i})_j` per degree `k < d` and power `xⁱ`; **`Uni.lauRowsM_spec`**: every
solution and every choice of constants satisfies every row.

**`relRows`** (`relRows_spec`): a combination `λ` of the rows (`lamCands`: Gauss–Jordan elimination on the
rows `(r₁, …, r_m, r₀)` beside the identity, untrusted; the rows with a zero part in the constants and a
nonzero last entry first) is recomputed (`combRows`, `combRows_rel`: a combination of relations is a
relation) and read by `relOf` (`relOf_spec`: `c₀ = 0` alone gives `1 = 0`; otherwise the relation scaled so
that its first nonzero coefficient is `1`). **`relBM`**: `d ≥ 1`, `S_d ≠ 0`, `S₀ + r a₁′ ≠ 0` for `r ≤ −1`
(`intOK`), at most three coefficients of the solution (`lauC ≤ 3`). **`xbMultiK`** (`xbMultiForK_spec`,
`xbMultiK_ok : UOKN`; the reading and the gates of `xbPairForG`, `decTB2` for the terms), `tDecideXBMK`,
`trigDepK tDecideXBMK` (`tDecideXBMK_tok`).

* `x eˣ cos(eˣ) + x cos(eˣ + 1) + cos(eˣ + 2)/x`: `z₀ = −ix/2`, the degree `0` asks
  `−i/2 = (K₁ x + K₂/x)/2`, the row of `x` is `(−i, 0, 0)` after clearing denominators: no constants.
* `(x e²ˣ + eˣ) cos(e²ˣ) + (eˣ + 1) cos(e²ˣ + 1)` (after `normDep`, `χ = 2i v²`, `d = 2`): the degree `1`
  asks `K = −1`, the degree `0` asks `K = −i/2`; each condition alone is satisfiable (refused by `lauOK`,
  which tests them one by one), the system is not (item 3 of §12e, the test as a system).

### 13e. The tool, times, vectors

`refText`: `trigMU` (no hypothesis) after `trigDPU`, `trigDMU` (after `normDep`) after it; `trigMK`, `trigDMK`
(under `W ≠ 0`) after `trigDPK`; `sumXMU` after `sumXM`, `sumXMK` after `sumXK`. One thunk per family
(`multiKT`, `depMultiKT`, `sumMT`). `rtb --time` on the Mac under the load of two benchmarks: 0.07–0.35 s over
`C(x)`, 0.2–1.5 s over the logarithm, 2–3.1 s over `eˣ` (every term decided by `decide3`). 11 vectors (`# a85`),
all checked in the four modes (2010 of 2010: default 908 s, `--total` 997 s, `--ref` 522 s, `--nocert` 479 s,
slowest under 9.2 s, none of them new); sympy's `risch_integrate` (on the input rewritten with `exp`) agrees on
all 11.

### 13f. Limits

* The relations over the logarithm use the two highest powers of `v` only; a lower level needs the
  solutions of the top equations as linear forms in the constants (the recursion of §10f with several
  parameters).
* Over `eˣ`, at most three coefficients of the solution (`lauC ≤ 3`): the fractions are not reduced (no gcd),
  the denominators square at every level.
* A relation is proposed from the residuals (over `C(x)`) or from the rows (over `eˣ`) and the first one that
  checks is used; when the space of admissible constants is a point, any of its relations gives an answer,
  but the printed `W` depends on the pivot and on the row chosen.
* The pair and class rules with a relation are not used for the conditional answers of `classFind`
  (they remain separate routes, after them in the chain).
* Unchanged: two nodes whose arguments add up to a third (`2 sin(x + eˣ) sin(eˣ) + cos(x + 2eˣ) = cos x`), the
  term `a(x, v) e^{cx}`, `c ∉ ℚ`, `hspan` by a linear functional, the tangent kind.

### 13g. Next steps

1. Gcds in the Laurent recursion (`RF` reduced by `CPoly.gcd` with a checked division), so that `lauC` may
   exceed three.
2. The levels below `n − 1` over the logarithm with several parameters: the solutions of the top equations
   as linear forms (`prdeConsL` returns them), the recursion `y_j′ + χ y_j = a_j − (j + 1) y_{j+1} v′`.
3. Merging the indices after `normDep` for arguments related by a `ℚ`-linear relation (item 2 of §12f).

## 14. a87: integer relations between the arguments, real exponentials beside the base

### 14a. The function semantics of the sines and the cosines (`Mixed/UnifiedTrigLin.lean`)

`2 sin(x + eˣ) sin(eˣ) + cos(x + 2eˣ)` is `cos x` because `b₀ + b₁ = b₂` for the arguments
`b₀ = x + eˣ`, `b₁ = eˣ`, `b₂ = x + 2eˣ`. Under the equations alone (`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`,
`Sⱼ² + Cⱼ² = 1`) the quotient `exp(i b₂)/(exp(i b₀) exp(i b₁))` is an arbitrary constant of modulus 1 and
the answer depends on it (it was *outside*; `x sin(x + eˣ) cos(eˣ) − x sin(x + 2eˣ)` likewise). The real
functions satisfy

* **`TL.TrigRel x ρ bs S C`**: for every integer vector `β` with `∑ βⱼ val(bⱼ) = 0`,
  `∏ (Cⱼ + i Sⱼ)^{βⱼ} = 1` in `E[i] = QuadraticAlgebra E (−1) 0` (the product of the pairs, the conjugate
  for negative exponents, `TL.zp`; no field extension: `E[i]` is a ring even when `−1` is a square in
  `E`). It is the analogue of `ExpRel` for `exp(i b)`, stated about the sines and the cosines only.

Constants: a relation `∑ βⱼ bⱼ = c`, `c ∈ ℚ` nonzero, is **not** asked for. Arguments that differ by a
constant stay distinct arguments (`sin(x + eˣ + 1) sin(eˣ)` gives the arguments `x + 1`, `x + 2eˣ + 1`),
whose quotients `exp(i c)` the existing deciders already treat as constants of the field (the class rules,
or `W ≠ 0` under Lindemann–Weierstrass, §10b, §13a); no new constant hypothesis was needed for the targets.

### 14b. The linearization (product to sum) and the plan

* **`TL.lin n`**: an expression of `UTN` polynomial in the sines and the cosines (an inverse only of a part
  without them) is a list of terms `(β, A, B)`, value `A·Re(∏ τⱼ^{βⱼ}) + B·Im(∏ τⱼ^{βⱼ})` (`TL.lfVal`, `pw`).
  Products by `TL.tmul` (`cos α cos β = (cos(α + β) + cos(α − β))/2`, …; a factor with `β = 0` multiplies
  the coefficients), terms with equal `β` merged (`mergeL`), `β` with a negative first coordinate replaced
  by `−β` with the sine coefficient negated (`normT`); at most 400 products, 64 terms.
  **`TL.lin_val`**: the value of the form is the value of the expression (only `Sⱼ² + Cⱼ² = 1` is used,
  for `zp_add`).
* **The plan** (`TL.linPlan`, untrusted): each `β·b` in the Laurent normal form `LD.nf` over the atoms `x`
  and the nodes of the shadow, made canonical (`lkey`: exponents `m − M`, sorted, the first coefficient
  positive, `normKey`); equal keys are one argument: an old argument when its key matches, otherwise a new
  one rebuilt from the key (`rebuild`: `x` for `(x + eˣ) − eˣ`, `2·exp(x)·exp(x) + x`, …) with the vector
  `γ` of the first term of its group; the zero key is the constant `1` (the term `A`). The new expression
  (`buildE`) is the sum of `A cos(b′ₘ) ± B sin(b′ₘ)` over the terms, plus `0·cos bⱼ` for the old arguments
  that are not used and `0·s` for the nodes of the input that disappeared (so the field is generated as
  before and the argument list is `bs ++ new`).
* **The checks** (`Plan.ok`): `lin` recomputed; each new argument has the value `γ·b` (`TL.zt`: the zero
  normal form of `γ·b − b′`, `zt_spec` from `LD.nf_val`, the atoms nonzero by `nzAt_ne`); each term,
  `β·b ∓ γₘ·b` has the zero normal form (or `β·b` for the zero argument); the nodes of the new shadow are
  exactly those of the old one (both inclusions).
* **`TL.linRun_tokr`**: `TOK T → TOKR (linRun T)`, `TOKR` being `TOK` with `TrigRel` added. The new
  arguments get the values `S′ₘ = Im pw(γₘ)`, `C′ₘ = Re pw(γₘ)` (equal to `Sₘ`, `Cₘ` for the old ones,
  `pw_vunit`); their equations come from the derivative in `E[i]` (`qd_pw`:
  `(∏ τⱼ^{βⱼ})′ = i (∑ βⱼ bⱼ′) ∏ τⱼ^{βⱼ}`), the norm from `pw β · conj(pw β) = pw 0 = 1`; each term is
  rewritten by `TrigRel` (`pw_of_rel`: `pw(β ∓ γ) = 1` gives `pw β = pw γ` or its conjugate).
* **`TL.trigDepR_spec`**: the proof of `trigDep_spec` for a `TOKR` decider (`TrigRel` is carried to the
  normal form of `normDep`: the arguments keep their values). **`TL.trigLin T`** = `trigDep (linRun T)`
  when `depOK`, else `linRun T`; **`TL.trigLin_spec`**: for `T` correct (`TOK`), an answer is the decision
  in every differential field with `RealizesF` (exponentials and roots) and `TrigRel` (sines and cosines).

Decided now (each in 0.1–1.9 s, most of it the routes before): `2 sin(x + eˣ) sin(eˣ) + cos(x + 2eˣ)` (E),
`x sin(x + eˣ) cos(eˣ) − x sin(x + 2eˣ)` (N), `2 sin(x + eˣ + 1) sin(eˣ) + cos(x + 2eˣ + 1)` (E),
`2 cos(x + e^{2x}) cos((eˣ)²) − cos(x + 2e^{2x})` (E, `normDep` first), `eˣ(2 sin(x + eˣ) sin(eˣ) + …)` (E),
`x sin(x + e^{2x}) cos((eˣ)²) − x sin(x + 2e^{2x})/2` (E). `cos(eˣ + x) cos(eˣ − x)` and
`x sin(x + eˣ) sin(eˣ)` were already decided by `tDecideXBC2` (the cancellation of §8d is handled by
`qDec`, a82); the first is added to the test file, the second was there.

### 14c. Real exponentials beside the base (`Mixed/UnifiedExpSumBaseR.lean`; §8d item 6, item 5 of §8e)

`e^{x²} x cos(eˣ) cos x`: two exponentials of rational polynomials, so `xbDecideC2` refused it
(`baseNodes` must be a single node), and `kappa_span` proves `hspan` only for characters in `i·ℚ[x, v]`.

* `gateR`: a node `exp r`, `r ∈ ℚ[x]` (`polyOfQ`), is admitted as a generator beside the `exp(i r)`,
  `r ∈ ℚ[x, v]`; its character `r′` is in `PXV`, `r ∈ RXV` is its antiderivative (`hgsB`).
* **`hspan` by a linear functional**: `φ` on the coefficients of positive degree (`dotH`, `lphi`),
  `φ(r) = 0` for every real exponent `r`, `φ(a₁) ≠ 0` (`findPhi`: Gram–Schmidt over `ℚ`, untrusted;
  `phiOK` checks it). A combination of the characters is `W′(x) + i s`, `W ∈ ℚ[x]`, `φ(W) = 0`,
  `s ∈ ℚ[x, v]` (`lin_kappaR`); if `W′ + i s = n a₁′` then `n a₁′ − W′ = 0` (else `kappa_span` with
  `n = 1` and the left side as `l` gives `1 = 0`), so `derivative(n a₁ − W) = 0` in `ℚ[X]` (`x` is
  transcendental, `ev2_inj` on constant polynomials) and `n φ(a₁) = φ(W) = 0` (`lphi_of_derivative_zero`).
* **`xbForR_spec`**: the proof of `xbForC2_spec` with only `hgsB` and `hspan` changed (everything else,
  the term deciders `decTB2` included, is unchanged); `xbDecideR` tries every exponential of a rational
  polynomial as the base when there are at least two; **`tDecideXBR`** (`tDecideXBR_spec`,
  `tDecideXBR_tok`) = `runTrigN xbDecideR` under `xcount ≤ 256`.

Decided now (0.06–0.25 s): `e^{x²} x cos(eˣ) cos x`, `e^{x²} cos(eˣ)`, `e^{x² + x} cos(eˣ) cos x`,
`e^{−x²} cos(eˣ) sin x`, `e^{x²} x cos²(eˣ) cos x` (all N); with `trigLin`:
`e^{x²}(2x(2 sin(x + eˣ) sin(eˣ) + cos(x + 2eˣ)) − sin x)` = `(e^{x²} cos x)′` (E).

### 14d. Sines and cosines in a denominator (task 3: assessment)

One argument in a denominator is already decided by `tDecideAE` (a53/a56: `b ∈ ℚ(x)[t₁]`, the reading
through `exp(i b)` and `decide3`): `x/(1 + cos²(eˣ))`, `1/(2 + cos eˣ)`, `x eˣ/(1 + cos²(eˣ))`,
`x/(2 + cos(x + eˣ))` (N), `eˣ/(2 + cos eˣ)` (E). Two arguments in a denominator
(`x/(2 + cos(eˣ) cos x)`, `x/(2 + sin(x + eˣ) sin(eˣ))`) remain *outside*: after the reading the integrand
is a rational function of two exponentials `τ₁ = exp(i eˣ)`, `τ₂ = exp(i x)` over `ℚ(i)(x)(eˣ)`, not a
Laurent polynomial, so the splitting theorem does not apply; one needs the Risch algorithm over a tower of
height 4 with a denominator in the two top generators (Hermite reduction and the residue criterion in
`τ₂` over `C(x, v, τ₁)`, whose constant field and logarithmic parts are not covered by `Tower.decide3`).
The linearization does not help (the denominator stays a polynomial in two exponentials); a cheap proved
route was not found. This is still the MT tangent kind of §1b / item 5 of §7e.

### 14e. The tool, times, vectors

`refText`: `trigXBR` (the direct `tDecideXBR`) and `trigL` (`TL.trigLin` with `tDecideXBC2`, `tDecideXBR`,
`tDecideXPP`, `tDecideEH`, `tDecideNA`, `tDecideEHA` in this order) **at the end of the chain**, after
`sumXMK`: only inputs that every other route refuses reach them, so the 2056 vectors of main are not
slowed (the chain before them is unchanged). Gates: `lin` fails at once on a sine or a cosine under an
inverse and beyond 400 products or 64 terms; `xbDecideR` needs two exponentials of rational polynomials
and returns at once otherwise. 13 vectors (`# a87`), checked in the four modes; the identities of the E
vectors checked by sympy (`f − F′ = 0`); the N vectors are sums of terms of distinct characters whose
Risch equations sympy's `risch_integrate` reports non-elementary with `i` replaced by 3 and by 5 (it does
not handle `exp(i·…)` towers); the tool's answers are the theorems.

### 14f. Limits

* `TrigRel` merges only arguments whose `ℚ`-combination is **zero** as a formal Laurent polynomial in `x`
  and the nodes (after `normDep`); a relation through the dependence of nodes that `normDep` does not
  normalize (`log`, roots of different radicands) is not found.
* The new arguments are integer combinations of the old ones (in the lattice they generate): `x` from
  `(x + eˣ) − eˣ` yes, but `x` from `cos(eˣ + x)` and `cos(eˣ − x)` only as `2x` (a finer basis would need
  a square root of `exp(2ix)`, an algebraic extension; not needed so far: the products only produce sums and
  differences).
* `trigLin` is wired to the `TOK` deciders only; the classes with constants of the `TOKN` deciders
  (`trigDepK`, `W ≠ 0`) are not run after the linearization (a `TOKNR` version of `linRun` would carry the
  hypothesis on the realization of the reading of the new expression).
* `gateR` admits real exponents in `ℚ[x]` only (not `ℚ[x, v]`: `exp(x eˣ)` beside `eˣ`), and no real
  exponential whose exponent is in the span of `a₁` (`exp(2x)` beside `eˣ` is `normDep`'s case; `exp(x/2)`
  is the half base of §6c).
* Denominators with two arguments (§14d).

### 14g. Next steps

1. `TOKNR`: the linearization before `tDecideXBMK`, `tDecideXPMK`, `tDecideXLMK` (classes whose answer
   needs `W ≠ 0`, with constant shifts `sin(x + eˣ + 1) sin(eˣ) + …`).
2. `gateR` with exponents in `ℚ[x, v]` (the functional on the coefficients of `ℚ[x][v]` of positive total
   degree; `ev2_inj` gives the injectivity).
3. The MT tangent kind for denominators in two exponentials (§14d).

## 15. a91: the class rules after the linearization, the `2x` basis, real exponents in `ℚ[x, v]`

### 15a. `TOKNR`: the deciders under `W ≠ 0` after the linearization (`Mixed/UnifiedTrigLinK.lean`; item 1 of §14g)

`2 sin(x + eˣ) sin(eˣ) + 2 cos(x + 2eˣ) + cos(x + 2eˣ + 1)` was *outside*: in the reading the class of
character `i(1 + 2v′)` has the three monomials `τ₀τ₁`, `τ₂`, `τ₃` (`τⱼ = exp(i bⱼ)`), with the quotient
`τ₂/(τ₀τ₁)` a constant of exponent `0` (the gate `lw` of the conditional rules refuses it, and in the
reading semantics it is arbitrary), and `trigLin` (`TOK` deciders only) cannot use `W ≠ 0`. After the
linearization it is `cos x + cos(x + 2v) + cos(x + 2v + 1)` (`v = eˣ`), whose class
`{e^{i(x+2v)}, e^{i(x+2v+1)}}` is `(1 + e^{i}) e^{i(x+2v)}/2` up to the conjugate: *not elementary* under
`W = 1 + e^{−i} ≠ 0`.

* **`TL.LinHyp x ρ bs ns S C w`** — the hypothesis in the function semantics: for every field `M`,
  `φ : E →+* M`, `i² = −1`, every `ρ′` with `ρ′ κ = i`, `ρ′(exp(i u)) = ∏ (φ Cⱼ + i φ Sⱼ)^{βⱼ}` (`zpow`)
  for each node `exp(i u)` of `w` and an integer vector `β` with `val u = ∑ βⱼ val bⱼ`, and `ρ′ = φ ∘ ρ`
  on the nodes `ns`: `val w ≠ 0`. For the real functions (`M` the complex functions, `ρ′(exp(i u)) =
  exp(i u)`), this is `W ≠ 0` for the constant `W` the expression denotes.
* **`TL.TOKNR T`**: `TOKN` with `TrigRel` and the hypothesis as `LinHyp` (for the arguments of the
  input and the nodes of its shadow).
* **`TL.linRunK T`**, **`TL.linRunK_toknr : TOKN T → TOKNR (linRunK T)`**: the plan and the checks of
  `linRun`, then `T` on the new expression; an answer `some w` is kept only when every node `exp(i u)`
  of `w` has `u` in the new argument list (`tauIn`, `untau`, `chkW`): then `u = arg m`, `β = γₘ` (its
  vector, `hargv`), and `ρ′(exp(i u)) = φ(C′ₘ) + i φ(S′ₘ)` is the image of `pw γₘ` under the
  multiplicative map `qimg : a + b i ↦ φ a + i φ b` of `E[i]` to `M` (`qimg_mul`, `qimg_zp`: the
  conjugate is the inverse because `S² + C² = 1`; `qimg_pw`). The rest of the proof is that of
  `linRun_tokr` (the new sines and cosines, their equations, generation, the value).
* **`TL.trigDepKR_spec`**: `trigDepK` for a `TOKNR` decider (`TrigRel` carried to the normal form as in
  `trigDepR_spec`, the hypothesis passed to the normal form as in `trigDepK_spec`).
* **`TL.trigLinK T`** = `trigDepK (linRunK T)` when `depOK`, else `linRunK T`; **`TL.trigLinK_spec`**
  (for `T : TOKN`, under `RealizesF`, `TrigRel`, and `LinHypT` — `LinHyp` for the normal form of
  `normDep` when it applies — when `r = some w`) and `TL.trigLinK_none_spec` (no hypothesis).

CLI: `trigLK` last in the chain (after `trigL`), gated by one `trigLin` with a trivial decider (the plan
must exist and pass its checks), then `tDecideXBMK`, `tDecideXBCK`, `tDecideXPMK`, `tDecideXPCK`,
`tDecideXLMK`, `tDecideXLCK` (`XBMK` first: 2.1 s against 2.8 s for `XBCK` on the targets). The printed `W`
uses the new arguments (`exp(i*(x + 2*exp(x) + 1))`), and the hypothesis is stated with
`exp(i u) = ∏ (C_j + i S_j)^(g_j)`.

Decided now (not elementary under `W ≠ 0`, Lindemann–Weierstrass): `2 sin(x + eˣ) sin(eˣ) + 2 cos(x + 2eˣ) +
cos(x + 2eˣ + 1)` and the same times `x` or `eˣ` (6.0–6.2 s, of which 4.3 s are the routes before, which
all fail), `sin(x + eˣ) cos(eˣ) + sin(x + 2eˣ) + sin(x + 2eˣ + 1)` (`W = 1 + (2/3) e^{i}`, 6.2 s),
`x(2 sin(x² + x) sin x + 2 cos(x² + 2x) + cos(x² + 2x + 1))` (over `ℚ(i)(x)`, 0.6 s). Without the
linearization the existing conditional routes already answer when the merged monomials differ by a nonzero
constant (`2 sin(x + eˣ) sin(eˣ) + cos(x + 2eˣ + 1)`, `W = τ₃/(τ₀τ₁) − 1`, whose value for the functions is
`e^{i} − 1`); the new route is needed when a class mixes a relation of exponent `0` with a constant shift.
On the inputs tried, the answers without hypothesis after the linearization (`some none`) were already
given by the direct `XBMK` (the relation forcing a constant to vanish does not need `lw`).

### 15b. The `2x` basis (item 2 of the task; §14f, second item): no new code

Every term of `TL.lin` is `A cos(β·b) + B sin(β·b)` with `β` an integer vector, so every argument of the
new expression is in the lattice `ℤb₁ + … + ℤbₙ`; a finer basis (`x` from `eˣ + x`, `eˣ − x`) would only be
needed to relate an argument of the lattice to one outside it, which cannot occur: the new expression only
contains lattice elements, and the deciders take `2x` (or `2eˣ`) as an argument as well as `x` (the
characters are `2i`, `2iv′`). Two lattice elements whose difference is a constant are distinct arguments
whose quotient the class rules treat as before (`W ≠ 0`). Examples (all in main already, now vectors):
`2eˣ cos(eˣ + x) cos(eˣ − x) − eˣ cos 2x + (2 cos(eˣ + x) cos(eˣ − x) − cos 2x − cos(2eˣ))/x` (`= eˣ cos(2eˣ)`,
*elementary*, `trigL`, 3.5 s: the class `{e^{2ix}}` has the coefficient `1/x` that is not elementary alone,
so the direct deciders refuse), `(2 sin(eˣ + x) cos(eˣ − x) − sin 2x − sin(2eˣ))/x + eˣ cos(2eˣ)` (E, 3.5 s);
`cos(eˣ + x) cos(eˣ − x)`, `2 cos(eˣ + x) cos(eˣ − x) − cos 2x`, `2 cos(eˣ + x) cos(eˣ − x) − 2 cos² x` (N) and
`2eˣ(cos(eˣ + x) cos(eˣ − x) − cos² x)` (E) are decided directly by `tDecideXBC2` (0.1–1.3 s).

### 15c. Real exponents in `ℚ[x, v]` (`Mixed/UnifiedExpSumBaseR2.lean`; item 2 of §14g)

`exp(x eˣ) cos(eˣ)`: `gateR` admitted `exp r` for `r ∈ ℚ[x]` only.

* `rd2` (`rd2_val`): `r` as a list of coefficients in `v` over `ℚ[x]` (`evV` with `algebraMap ℚ E`);
  `gateR2 base N`: `N = exp r`, `kfreeP base r`, `rd2 base r` defined.
* The functional `φ : List (List ℚ)` on the coefficients `c_{j,a}` of `xᵃ vʲ`, with `φ₀₀ = 0` (`dot2`;
  `findPhi2`: Gram–Schmidt on the flattened coefficient vectors without the constant one, untrusted;
  `phiOK2` checks `φ(r) = 0` for every real exponent, `φ(a₁) ≠ 0`, `φ₀₀ = 0`).
* **`lin_kappaR2`**: a combination of the characters is `(W(x, v))′ + i s` with `φ(W) = 0` (`dot2_addV`,
  `dot2_smulV`, `dot2_negV` through `dot2_lin` on `toPoly` of the coefficients).
* **`ker2`**: if `(Q(x, v))′ = 0` then `Qⱼ = 0` for `j ≥ 1` and `Q₀′ = 0`. `(Q(x,v))′ = (dVx a₁′ 0 Q)(x, v)`
  (`evV_dVx`), `x`, `v` algebraically independent (`ev2_inj` through `T2 : List (CPoly ℚ) → ℚ[X][X]`,
  `evV_T2`, `T2_coeff`, `evV_inj2`), the coefficient `j` is `Qⱼ′ + j a₁′ Qⱼ` (`dVx_getD`), which is nonzero
  for `Qⱼ ≠ 0`, `j ≥ 1` (`deriv_add_ne`: the degree of `j a₁′ Qⱼ` is at least that of `Qⱼ`, that of `Qⱼ′`
  smaller).
* `hspan`: `W′ + i s = n a₁′` gives `n a₁′ − W′ = 0` (`kappa_span`), so `Q = n a₁ − W` has a constant value,
  `dot2_eq_zero_of` (only `c₀₀` may be nonzero, and `φ₀₀ = 0`) gives `n φ(a₁) = φ(W) = 0`.
* **`xbForR2_spec`**: the proof of `xbForR_spec`, only `hgsB` (now `W` a list) and `hspan` changed;
  `xbDecideR2` (each exponential of a rational polynomial as the base, only when a real exponential
  has the base in its exponent: `hasRealV`), **`tDecideXBR2`** (`tDecideXBR2_spec`, `tDecideXBR2_tok`).
  CLI: `trigXBR2` after `trigXBR`, and `tDecideXBR2` in `trigL` after `tDecideXBR`.

Decided now (*not elementary*, 0.07–0.11 s; outside before): `exp(x eˣ) cos(eˣ)`, `exp(x eˣ) cos x`,
`exp(x² + eˣ) cos(eˣ)`, `exp(x eˣ) cos(eˣ) cos x`. The elementary `eˣ exp(x eˣ)((1 + x) sin(eˣ) + cos(eˣ))`
(`= (exp(x eˣ) sin(eˣ))′`) was already decided by `nestXDecideN`; `exp(x eˣ)((1 + x) eˣ cos x − sin x)` is
decided *elementary* by `tDecideXBR2` (checked by `#eval`) but `--ref` does not reach it within 100 s (a
route before it is slow on this input; the default mode answers in 0.6 s by `Lev`), so it is not a vector.
Without sine and cosine these inputs are decided by `uDecideS` already.

### 15d. Two arguments in a denominator (task 4: assessment, no code)

`x/(2 + cos(eˣ) cos x)`: after the reading, `4τ₁τ₂(2 + cos v cos x) = (τ₁² + 1)τ₂² + 8τ₁τ₂ + (τ₁² + 1)`, a
quadratic in `τ₂ = e^{ix}` over `F = ℚ(i)(x, v, τ₁)`, `τ₁ = e^{iv}`, irreducible over `F` (the discriminant
`64τ₁² − 4(τ₁² + 1)²` is not a square), coprime to `τ₂` (normal). A decision needs, over the tower
`F(τ₂)` of height 4: Hermite reduction (trivial here, squarefree), the Rothstein–Trager resultant
`R(z) = res_{τ₂}(D, A − z D′)` in `F[z]` and the test whether its monic form has constant coefficients
(a non-constant coefficient certifies *not elementary*: the roots of `R` are the residues, constants if
elementary), and for the elementary case the recursion one level down, over `F` itself.
The library has the residue criterion over any `F[X]` (`Liouville/ResidueCriterion.lean`,
`residue_criterion`, `SimplePoles.residues_of_liouville`) and the residue test for the generic
polynomials of the computable towers (`Computable/GResidueTest.lean`, `residueCheck_iff`), but
`Tower.decide3` stops at height 3 and has no denominator in the top two exponentials. The cheapest route
would be a *not elementary* certificate only: the monic resultant computed in `F[z]` (polynomials in
four variables `x, v, τ₁, z` over `ℚ(i)`), a coefficient with a nonzero derivative, and a theorem
"elementary over `E` ⟹ the residues at a normal prime of `F[τ₂]` are constants" with the constants of
`F(τ₂)` equal to those of `ℚ(i)` (the structure theorem for `x, v, τ₁, τ₂`, which the splitting theorems
already prove for the Laurent case). Estimate: the transcendence and constants part reuses
`transcendental_expBase`-type lemmas (one new level), the residue part `residue_criterion` (a bridge from
`HasElementaryIntegral` through Liouville's theorem in the form of `residues_of_liouville` over the
algebraic closure of the constants), the computation a resultant over `ℚ(i)[x, v, τ₁]` (new, with a checked
Bézout identity). Several sessions; no cheap route found (the linearization leaves a denominator in two
exponentials, and the change `u = tan(x/2)` does not remove `cos(eˣ)`).

### 15e. Times and vectors

12 vectors (`# a91`), the four modes on the final binary, 2110 of 2110, wrong 0, timeout 0 (on the Mac,
two modes at a time, load average about 6 from the other agents): default 1172 s (main 1031 s), `--total`
1285 s (1125 s), `--ref` 649 s (607 s), `--nocert` 590.5 s (543 s); the slowest vectors (9.96 s, 11.0 s
under load) are not new; the a87 vectors took 1.8–2.8 s against 0.5–1.9 s alone, so the difference is the
load (no existing vector reaches `trigLK`, and `trigXBR2` returns at once without a real exponential whose
exponent has the base). New vectors: the four task-1 vectors over `eˣ` 7.3–8.2 s (default, under load),
6.2–7.1 s (`--ref`, `--nocert`), about 6 s alone; the others under 4.6 s. sympy
(workstation): the product-to-sum identities of the 5 task-1 vectors and of the 2 task-2 vectors
(`expand_trig` on the exponential form, `simplify` to 0), the class terms `c e^{iθ}` (`c = 1, x, eˣ`,
`θ = x + 2eˣ`; `x e^{i(x²+2x)}`) non-elementary by `risch_integrate` with `i` replaced by 3 and 5 (sympy
does not take `exp(i·…)` towers), the other classes elementary; the task-3 E vector by `F′ − f = 0`, the
N vectors' characters `exp(x eˣ ± i eˣ)`, `exp(x eˣ + ix)`, `exp(x² + eˣ + i eˣ)`, `exp(x eˣ + i(eˣ ± x))`
non-elementary (`i` by 3 and 5). The conditional answers hold under `W ≠ 0` (`W = 1 + e^{−i}` or
`1 + (2/3)e^{i}`), Lindemann–Weierstrass.

### 15f. Limits and next steps

* `trigLK` costs 2–3 s on the targets after the 4.3 s of the routes before it; most of it is the padding
  `0·cos bⱼ` of the unused old arguments, whose zero terms the class deciders still decide
  (`cos x + cos(x + 2eˣ) + cos(x + 2eˣ + 1)` is decided in 1.2 s, with the two zero paddings in 4.3 s). A
  padding-aware reading (dropping zero terms before the class finder) would remove it.
* The hypothesis `W` is kept only when its nodes `exp(i u)` are arguments of the new list (always the
  case for the six deciders on the targets).
* `gateR2`: the real exponent must be a polynomial in `x` and the base with rational coefficients;
  `exp(x eˣ + 1/x)` (a rational function) and exponents with logarithms are refused.
* The tangent kind (§15d).

## 16. a110: two arguments in a denominator, the residue at the top of a tower of height 4

The class of §15d is decided for a stated subclass, by a residue argument at the top of
`C(x)(v)(τ₁)(τ₂)` (`v = exp a₁(x)`, `τⱼ = exp(i rⱼ)`, `rⱼ ∈ ℚ[x, v]`), without `Tower.decide3` and
without a resultant: the certificate is a set of fraction-free polynomial identities over a computable
model of `C(x)(v)(τ₁)`, checked in the model.

### 16a. The tower (`Mixed/Tan4Tower.lean`)

* `T4.tower_trans`: in any differential field, `v` is transcendental over `C(x)`, `τ₁` over `C(x)(v)`
  and `τ₂` over `C(x)(v)(τ₁)` (`C` all the constants, `Fl` of `ExpPolySum`), when the characters
  `i r₁′`, `i r₂′` are independent over `ℤ` and no integer combination is a nonzero multiple of `a₁′`
  (`XB.BaseOK`, `hom_expBase`, `hom_zero_b`, `transcendental_exponential` level by level).
* `T4.tower_cert`: the same from data: `a₁ ∈ ℚ[x]` (coefficients), `rⱼ` as coefficient lists in `v`
  over `ℚ[x]` (`rd2`), and `indOK`, a nonzero `2 × 2` minor of the coefficients of `r₁′`, `r₂′`
  (`ind_of_indOK`); the multiple of `a₁′` is excluded by `kappa_span` (`i s` is never real).
* The models of the codes of `R(x)`, `R(x)(v)` (`mod1`, `GenAnti.stepMod`) and the lemmas that their
  values lie in the levels (`mem_stepMod`, `htr_of`).

### 16b. The certificate (`Mixed/Tan4Codes.lean`, `Mixed/Tan4Residue.lean`)

At height 4 the codes of fractions grow beyond use as soon as a Bézout identity is computed with
divisions. Everything is therefore done with polynomial codes in `τ₂` over the level-3 codes: `rdC`
reads the tree of the integrand as `B/D` (`rdC_spec`: injective evaluation, the value is
`ev B / ev D`), and the residue polynomial is found by Cramer's rule on pseudo-remainders (`solveMod`,
untrusted). The check `nChk` (all identities tested by `GPoly.isZero` in the model): `D = τ₂ᵏ sd`,
`sd(0) ≠ 0`; `ℓᵉ⁰ (u₀ sd^Δ − c₀) = Q₀ sd` (so `sd` is coprime to `sd^Δ = sd^κ + η τ₂ ∂sd`, hence
squarefree: `sqf_of_coprime`); `ℓᵉ¹(u₁ τ₂ᵏ − c₁) = Q₁ sd`; `ℓᵉ²(u₂ sd^Δ − c₂ u₁ B) = Q₂ sd`; and
`ℓᵉʳ T̃ = Qr sd + Rm`, `Rm ≠ 0`, `deg Rm < deg sd`, with `T̃ = (q u₂^κ − q′ u₂) ∂sd − q ∂u₂ sd^κ`,
`q = c₂ c₁`, which is `q² · residueTest (u₂/q) sd`. `T4.res_core` turns these into the hypotheses of
`residueTest_step_exponential` (`b = c₁⁻¹ u₁ B`, `r = q⁻¹ u₂`) and concludes that no Liouville form
over `F(τ₂)` exists (`F` any differential field over which `τ₂` is a transcendental exponential with
no new constants).

### 16c. The two answers (`Mixed/Tan4Core.lean`)

* `T4.restrictT`: a model whose values lie in a derivation-closed intermediate field `T` is a model of
  `T` (the identities of `nChk` are then identities of `T[X]`, with the derivation of `T`).
* `T4.models3`: the models of `R(x)`, `R(x)(v)`, `R(x)(v)(τ₁)` in a field with the tower; atoms,
  rational constants, and the code of `(i r₂)′`.
* **`T4.nCore`**: `nTest … cc = true` ⇒ the value of the tree is not `∑ cᵢ uᵢ′/uᵢ + w′` with constants
  `cᵢ` and `uᵢ`, `w ∈ C(x)(v)(τ₁)(τ₂)` (`res_core` with `F = Fl x [τ₁, v]`; the membership in
  `F⟮τ₂⟯` through the intermediate field over the constants).
* **`T4.t4_not`**: in a differential field generated over its constants by `x, v, τ₁, τ₂`, no elementary
  integral (the strong Liouville theorem in the elementary extension `E`; the tower and the models are
  rebuilt over the constants of `E`, `constField L E ⊆ Fl` as in `hasElementaryIntegral_term_of_sum_expBase`).
* **`T4.t4_el`**: a candidate that passes `gCheck` over the model of the four levels (`at4`) proves
  an elementary integral (`gCheck_elementary`).

### 16d. The route (`Mixed/Tan4Route.lean`) and the tool

* `t4Pair tryE a₁ n₁ n₂ e`: nodes `i`, `exp a₁` (`polyOf`, `a₁′ ≠ 0`), `n₁ = exp(i r₁)`, `n₂ = exp(i r₂)`
  (`kArg`), `rⱼ` read by `rd2` and `toME2`, the integrand by `toME4`; the gate `indOK` and
  `t4Small4` (`deg sd ≤ 2`). Order of the attempts: `c log D` with `c ∈ {±1, ±2, ±1/2, ±3}` and `D` a
  denominator of the tree containing `τ₂` (cheap); then the search `nFind4` and `nTest` (*not
  elementary*); then `c log D` with `c` the constant residue read from the search (`resCst`,
  untrusted). `t4Pair_spec` (the `UOK` shape).
* `t4Decide`: `baseNodes e = [exp a₁]`, `xbNs a₁ e = [n₁, n₂]`, no other nodes; the order whose cheap
  conditions pass (`t4Gate`) is decided, the other only otherwise (one search only).
  `t4Decide_ok : UOK t4Decide`; `tDecideT4 = runTrigN t4Decide`, `tDecideT4_spec`, `tDecideT4_tok`.
* CLI: `trigT4` last in the chain of `refText` (before `a102Text`); the default and `--total` modes
  reach it through the reference fallback. All four modes answer the 17 new vectors.
* Times: the not-elementary answers 0.8–1.7 s (3 s for `x/(2 + cos(eˣ) cos x) + cos x`), almost all of
  it the search `nFind` (Cramer and pseudo-remainders over unnormalized level-3 fractions: 0.5 s) and
  its check `nChk`; elementary answers with a small constant 0.1–0.3 s; with another constant
  (`3 D′/D` is in the small list, `5 D′/D` is not) about 6 s. A failure costs at most one search:
  `D′/D + 1` is refused in 6 s. Reduced fractions (`normalizeBy redFrac` at every level) make the
  search much slower (over 60 s): the gcds of level-2 polynomials dominate.

### 16e. Limits and what the general case needs

* Only the residue at the factor of the denominator in the top exponential is used, and only for
  `deg sd ≤ 2` and squarefree `sd` (`x/(2 + cos(eˣ) cos x)²` is refused at once); the elementary side
  only for `f = c D′/D` exactly (no polynomial part, no other logarithms, no arctangent).
* When the residues at `τ₂` are constant but `f` is not `c D′/D` (`D′/D + 1`), there is no answer:
  the general case needs the remainder `f − ∑ cᵢ Dᵢ′/Dᵢ` decided, i.e. the polynomial (Laurent) part in
  `τ₂` with coefficients in `C(x)(v)(τ₁)` — a Risch equation `y′ + n i r₂′ y = a` over a field of height
  3 for every `n`, with `a` a rational function of `τ₁` (the splitting theorems of §6–§13 give it only
  for Laurent polynomials), and the denominator of `f` in `τ₁` treated in the same way one level down.
* Several factors of the denominator, Hermite reduction for repeated factors (the codes grow: a
  fraction-free Hermite step would need the same certificate style), residues in a proper algebraic
  extension of `C` (the residue test only needs `T̃ mod sd ≠ 0`, so non-constant residues of any degree
  are fine; the elementary side with algebraic residues needs `rs` candidates of `GAnti`), arguments
  outside `ℚ[x, v]` (logarithms, two bases), and three trigonometric arguments (height 5: the same
  certificate, one more `stepMod`).

## 17. a112: the constant read at a point, both orders, sums of parts

Three items of §16e, without a new certificate: the elementary side for any constant `c` and with a
remainder, sums over several denominators, the second order of the two exponentials, and the
not-elementary side when the remainder (free of denominators in `τ₁`, `τ₂`) is not elementary. The
proofs reuse `t4_not`, `t4_el` and the deciders of sums of exponentials over `ℚ(i)(x)(v)`; the new
parts are a proposal (untrusted), a combinator of decisions, and the node bookkeeping.

### 17a. The constant read at a point; both orders (`Mixed/Tan4RouteX.lean`)

* Where the time went (profiled): in `t4Pair` the search `nFind4` costs about `4.5` s when the residue
  is constant (the Cramer solutions over unnormalized level-3 fractions), `0.5` s when it is not; a
  `gCheck` costs `0.1`–`0.7` s. `5 D′/D` took `6` s (eight failing small constants, then the search
  to find `c = 5`); `D′/D + 1` failed after `6` s.
* `evD` (forward mode: value and derivative of an `ME` tree at a point of `ℚ(i)`, with `x′ = 1`,
  `v′ = a₁′ v`, `τⱼ′ = i rⱼ′ τⱼ`, `i′ = 0`, the point `x = 3/7`, `v = 5/3`, `τ₁ = 2/3 + i/5`,
  `τ₂ = 3/4 + 2i/7`: `t4Pt`) and `t4CandsN`: for each denominator `D` of the tree with `τ₂` (not a
  constant multiple of an atom: `meMono`; the reading of `τ⁻¹` is `inv(1 · τ)`) the candidate
  `c log D` with `c = f D / D′` at the point (`cstMEr`: a rational `c` without the zero multiple of
  `i`). Untrusted: the candidate is checked by `gCheck` (`t4_el`).
* `t4PairX`: the candidates of `t4CandsN` first, then the search (`nTest`: *not elementary*,
  `t4_not`; `resCst`: the constant residue, `t4_el`). `t4PairX_spec` is the proof of `t4Pair_spec`
  with the new last step.
* `t4DecideX`: `t4PairX` with `τ₂ = n₂` on top, then with `τ₂ = n₁` when the first gives no answer
  and its tree has no denominator with `τ₂` other than a multiple of `τ₂` (`t4HasDen`, a gate for
  the time: a constant residue at a factor `sd` with both exponentials is a constant residue in the
  other order too, since `f − c sd′/sd` has no pole at `sd`; `t4DecideX_spec`,
  `t4DecideX_ok : UOK t4DecideX`). Nothing new is needed for the second order:
  `t4Pair_spec`/`t4PairX_spec` hold for either order of the two nodes (`t4Decide_spec` already used
  both). The second order matters when the denominator
  has only one of the exponentials (`x/(2 + cos(eˣ)) + cos x`: with `exp(i x)` on top `sd` has degree
  `0`, no answer; with `exp(i eˣ)` on top the residue is not constant, *not elementary*, `0.1` s).
* Times: the a110 `c D′/D` vectors from `0.1`–`0.7` s to `0.07`–`0.11` s; `5 D′/D`, `7/2 D′/D`
  `0.11` s; the a110 not-elementary vectors unchanged (`0.5`–`1.3` s; `x/(2 + cos(eˣ) cos x) + cos x`
  from `3.5` s to `1.1` s through 17b).

### 17b. Sums of parts (`Mixed/Tan4Sum.lean`)

* `adds` (the summands: `add` and `neg` flattened), `dkey` (untrusted: the denominators of a summand
  that contain `τ₁` or `τ₂` and are not monomials), `grpF` (the summands grouped by key, the first
  key first; `grpF_sum`, `grpF_mem`), `sumT4` (a list as a sum).
* Each group `g` is decided as `P_g = sumT4 g + zsum [i, v, τ₁, τ₂]`: the padding `0 · n` makes the
  nodes of `P_g` exactly those of the integrand (`nodes_closed`, `mem_zsum_nodes`, `adds_nodes`), so
  `Realizes` (`realizes_mono`) and `Gen` (`gen_sub`) pass from the integrand to the part; the value is
  that of the group (`zsum_val`). `partDec`: `t4DecideX` for a group with a key, `t4Rest` without
  (`xbDecideC2`, `xbDecide`, `xbDecideU`: sums of `a m`, `m` a monomial in the exponentials, over
  `ℚ(i)(x)(v)`); `partDec_ok`.
* `comb2`, `combL_spec`: the decisions of the parts are the decision of the sum when all parts are
  elementary (`HasElementaryIntegral.add`) or exactly one is not (`.sub`: `f₁ = (f₁ + f₂) − f₂`);
  `hei_zero` for the empty sum.
* `t4Sum`: the reading of `t4Decide`; one group: `t4DecideX` on the integrand; several: the parts;
  when a part is not elementary and the parts give no answer (two parts not elementary, or a part
  without answer), `t4DecideX` on the whole: a non-constant residue of one part is a residue of the
  sum (`x/(2 + cos(eˣ) cos x) + x eˣ cos(eˣ)`, `4.3` s). Gated by `wholeOK`: the other summands have
  only monomial denominators (with `cos x/x` beside it the search on the whole takes `14` s; refused
  in `1.1` s instead). `t4Sum_ok : UOK t4Sum`; `tDecideT4S = runTrigN t4Sum`, `tDecideT4S_spec`,
  `tDecideT4S_tok`.
* CLI: the route `trigT4` calls `tDecideT4S` instead of `tDecideT4` (same place in the chain, last
  before `a102Text`; the default and `--total` modes reach it through the reference fallback).

### 17c. Times and vectors

17 vectors (`# a112`), all four modes: `D′/D + 1`, `5 D′/D`, `7/2 D′/D`, `D′/D + cos x`, `D′/D + x`,
`D₁′/D₁ + D₂′/D₂`, `D′/D + eˣ cos x`, `D′/D + eˣ cos(eˣ)`, `eˣ sin(eˣ)/(2 + cos(eˣ)) + cos x`,
`2 D₂′/D₂ − D₁′/D₁ + x cos x` *elementary* (0.04–0.37 s); `D′/D + cos x/x`, `D′/D + x eˣ cos(eˣ)`,
`x/(2 + cos(eˣ)) + cos x`, `D′/D + 1/(2 + cos(eˣ))`, `x/D + 1`, `D₁′/D₁ + x/D₂`,
`x/D + x eˣ cos(eˣ)` *not elementary* (0.1–4.5 s), with `D = D₁ = 2 + cos(eˣ) cos x`,
`D₂ = 3 + sin(eˣ) sin x`. Of these, `x/D + 1` and `x/D + x eˣ cos(eˣ)` were answered before (a110,
the search on the whole; checked with `t4Decide` in the interpreter), `7/2 D′/D` in `6` s; the
others had no answer. sympy: the ten antiderivatives differentiated (`expand_trig`, `simplify` to
`0`); the non-elementary remainders `cos x/x`, `x eˣ cos(eˣ)`, `x/(2 + cos(eˣ))`, `1/(2 + cos(eˣ))` by
`risch_integrate` with `i` replaced by `3` and by `5`; `x/D + 1`, `D₁′/D₁ + x/D₂`,
`x/D + x eˣ cos(eˣ)` (two exponentials in a denominator) by the tool only.

### 17d. Limits and next steps

* The split is syntactic: a remainder written over the same denominator (`(D′ + x D)/D`) stays in
  the group of `D`, where the residue is constant and `c log D` fails (no answer, after the search
  of a110 on the larger numerator: `14` s under load). The algebraic split (the polynomial part of `B/D` in `τ₂` by division in the model,
  then the remainder as a tree) needs a conversion of model codes back to trees.
* Remainders outside the deciders of sums of exponentials over `ℚ(i)(x)(v)`: a term of character
  `0` with the base (`eˣ/x` beside `D′/D`), real exponentials, logarithms.
* Two parts not elementary with other denominators (`x/D + cos x/x`): the whole is not searched
  (`wholeOK`); a cheaper certificate for the whole would reuse the part's (`u₂`, `c₂` scaled by the
  inverse of `τ₂ᵐ` modulo `sd`, the residue test multiplied by a square).
* Repeated factors (`x/(2 + cos(eˣ) cos x)²`): Hermite reduction in the fraction-free style (task 4,
  not done): the reduction `f = (A/sd)′ + C/sd` with `A sd′ ≡ B` modulo `sd` (`solveMod`), then the
  residue test of `C/sd`; it needs the tree of `(A/sd)′` (a derivative of trees, `evD` in symbolic
  form) or a variant of `nChk`/`res_core` with the Hermite identity as an additional congruence.
* `deg sd > 2`, three arguments, algebraic residues: as in §16e.

## 18. a114: repeated factors at the top of the tower of height 4 (Hermite reduction)

Item "repeated factors" of §16e/§17d (task 1 of a114): a denominator `τ₂ᵏ sdᵐ`, `m ≥ 2`
(`x/(2 + cos(eˣ) cos x)²`, the derivatives `d/dx[A/D]`, `d/dx[A/D + c log D]`), by Hermite reduction
in the fraction-free style of §16b, any `m ≤ 4`. Both sides are proved. The *elementary* side and
the *not elementary* side when the repeated part is an exact derivative (`D′/D² + x/D`) answer in
2–5 s; a non-constant residue after a genuine Hermite step (`x/D²`) is proved but gated off by its
cost (§18d). Tasks 2 and 3: §18d.

### 18a. The steps (`Mixed/Tan4HermCodes.lean`)

* One step from `Bⱼ / (cⱼ τᵏ sdʲ)` (`cⱼ` a code of the level below): the search solves
  `ũ (j − 1) τᵏ ∂sd ≡ −q Bⱼ (mod sd)` (`solveMod`) and takes the exact quotient
  `ℓᵉ (q Bⱼ + ũ Mⱼ) = Q sd` (`exactQ`); with `p = q cⱼ`:
  `Bⱼ₋₁ = p Q − ℓᵉ τᵏ (p ∂ũ − p′ ũ)`, `cⱼ₋₁ = p² ℓᵉ`, rational part `ũ / (p sdʲ⁻¹)`. A division
  step when `sd | Bⱼ` (`Bⱼ₋₁ = Q`, `cⱼ₋₁ = cⱼ ℓᵉ`, the fake multiplicities of a sum read over the
  product of its denominators).
* **The check is one congruence per step** (`hOK`: `q ≠ 0`, `congChk`), the next remainder is
  *computed* from it (`hNext`) and its value is proved by algebra (`hstep_field`): the first
  design, one cross-multiplied identity `Bᵢ G² Dₒ − Dᵢ(∂A G − A ∂G)Dₒ − Bₒ Dᵢ G² = 0` per step, did
  not finish in minutes (products of codes of a few thousand leaves).
* `hInitOK`: the reading `B/D` of a summand is `Bₘ/(cₘ τᵏ sdᵐ)` (`ℓᵐ D = ℓ_S τᵏ sdᵐ`, one identity).
* `hRun_spec`: `Bₘ/(cₘ τᵏ sdᵐ) − y′ = B₁/(c₁ τᵏ sd)` with `y ∈ F⟮τ₂⟯`;
  `hPreG_spec`: the same for a sum, summand by summand (`meAdds`), the last remainders over the
  common denominator `c τᴷ sd` (a sum is no longer read over the product of its denominators:
  `d/dx[x/D]` from `7.9` s to `4.2` s, `d/dx[x/D + log D]` from `43` s to `6.7` s).
* `remLogOK`: `B/(c τᴷ sd) = c₀ (Pₙ′/Pₙ − P_d′/P_d)` (one identity), `nChkS`: `nChk` for
  `B/(c τᵏ sd)` with the scalar `c` (`c₂` replaced by `c₂ c` in `T̃`).

### 18b. The two answers (`Mixed/Tan4HermCore.lean`)

* `res_coreS`: `res_core` for `B/(c τᵏ sd)` (`B ↦ c⁻¹B`, `c₂ ↦ c₂ c`).
* `hTest` (chains of the summands, then `nChkS` on the sum of the last remainders) ⇒ **`hCore`**
  (no Liouville form: `f − y′` is the remainder, whose residue is not constant) ⇒ **`t4_notH`**.
* `hTestE` (chains, then `remLogOK` with a constant `c₀`, `O.isZero (O.deriv c₀)`) ⇒
  **`hElCore`** (`f = y′ + c₀ logDeriv(Pₙ/P_d)`, `hasElementaryIntegral_of_liouville_form`) ⇒
  **`t4_elH`**. No model of the fourth level and no `gCheck` (a `gCheck` of the rational part
  `ũ/(p sd)` as a code of the four levels took `8.5` s).

### 18c. The route (`Mixed/Tan4HermRoute.lean`) and the tool

* `hShape` (untrusted): `sd` from a denominator of the tree (numerator in `τ₂` without its powers,
  `1 ≤ deg sd ≤ 2`), every summand of shape `τ₂ᵏ sdᵐ` (`hShape1`: `hInitOK`, `1 ≤ m ≤ 4`), some
  `m ≥ 2`; `hDsOf`: the steps (`hFind`); `hECands`: `c₀` = the sum of the last remainders over
  `D′/D` at the point of `t4Pt` (`hevP`, `hevQ`: codes at a point), `0` when it vanishes.
* `hDec`: *elementary* by a candidate (`hDec_true` ⇒ `hTestE`), else *not elementary* when
  `hNGate` lets the residue certificate run (`hDec_false` ⇒ `hTest`); `t4PairH`, `t4PairH_spec`;
  `t4DecideH` (the second order only when the first has no shape: `hHasT`), `t4DecideH_ok`.
* `t4SumH` = `t4Sum` with `dkeyH` (the key made of the *factors* of the denominators: `D` and
  `D²` in one group) and `dXH = t4DecideX` then `t4DecideH`; `t4SumH_ok`,
  `tDecideT4H = runTrigN t4SumH`, `tDecideT4H_spec`, `tDecideT4H_tok`.
* CLI: the route `trigT4` calls `tDecideT4H` instead of `tDecideT4S` (same place, no chain edit).

### 18d. Times, limits, what remains

* A summand whose last remainder is zero (an exact derivative, `D′/D² = (−1/D)′`) adds nothing
  to the sum of the remainders (`hPreG`): its large scalar `c₁` does not enter the residue
  certificate, so `D′/D² + x/D` is *not elementary* by the a110 residue of `x/D` (4.4–4.8 s).
* Times (`rtb --ref`): *elementary* `D′/D²` 1.9 s, `d/dx[x/D]` 2.5 s, `d/dx[eˣ/D]` 2.6 s,
  `d/dx[x/D + log D]` 4.3 s, `D′/D² + cos x` 1.9 s, `D′/D² + D₂′/D₂` 2.1 s; *not elementary*
  `D′/D² + 1/D`, `D′/D² + x/D`, `D₂′/D₂² + x/D₂`, `D′/D² + 1/D + cos x` 4.4–4.8 s; refused
  `x/D²`, `1/D²`, `eˣ/D²` 1.3–1.6 s. Most of the time is the chain: `hFind` 0.2–0.5 s, `hPreT`
  0.7–1.5 s (the derivative `p′` of the Cramer scalar and the products `p Q`, `p ∂ũ`),
  `remLogOK` 0.2–0.6 s; the second order is tried only when the first has no shape (`hHasT`).
* **Not elementary after Hermite reduction: proved, too slow.** For `x/D²` the certificate
  `nChkS` of the last remainder holds (checked: `true`) but costs `47` s compiled: the remainder's
  numerator has about 4000 leaves, its scalar `c₁ = p² ℓᵉ` about 1700, and `T̃` multiplies
  `q = c₂ c₁ c₁′` by `∂u₂` (`u₂` about 7000 leaves). `hNGate` (size product ≤ 4·10⁵) keeps it off;
  `x/D²`, `1/D²` are refused in 1.3–1.6 s. The way out: certify `T̃ mod sd ≠ 0` by evaluation at a
  point instead of an identity (for `deg sd = 2` the coefficient of `X` of `T̃ mod sd` is
  `s₂ Tr(r)′`; nonzero at a point ⇒ nonzero, which needs a lemma "codes evaluated at a point are a
  ring morphism on the codes whose denominators do not vanish there", by the transcendence of
  `x, v, τ₁`), or the admitted zero test.
* Task 2 (`(D′ + xD)/D` as one fraction): not done. The polynomial part of `B/D` in `τ₂` has
  coefficients with the leading coefficient of `sd` (`(τ₁² + 1)`) in their denominators (it is
  `x + iη₂ + ℓ′/ℓ − τ₁′/τ₁`, not `x`), so a division in the codes followed by a conversion to a tree
  does not give a tree the deciders of the remainder can read; what is needed is the remainder
  `f − c₀ D′/D` exactly divided by `sd`, its coefficients reduced by a gcd at level 3 (checked by a
  cross-multiplication), then converted to a tree. Today this input takes about 17 s (the a110
  search on the large numerator) and gets no answer.
* Task 3 (`deg sd > 2` in the gate `t4Small4`): measured, not enabled. With `cos 2x` the factor
  has degree 4 in `exp(i x)`: the search `nFind4` + `nTest` takes 14–25 s (`x/(2 + cos(eˣ) cos 2x)`,
  `x/(3 + cos(eˣ) + cos 2x)`) and 39 s for the derivative of the log (degree 6 with `τ₂²`); the
  candidates `c log D` with `gCheck` cost only 0.1–0.2 s at degree 4. These inputs are already
  decided in the other order (`exp(i eˣ)` on top, degree 2: `t4DecideX` tries it when the first
  order fails its gate): *not elementary* in 1.5–2.6 s, *elementary* in 0.15–0.25 s (four vectors
  added). A degree above 2 in both orders (`cos 2eˣ cos 2x`) would need the cheap `c log D` side
  at degree 4 and a faster search.
* Other limits: `deg sd ≤ 2`, `m ≤ 4`; a summand without the factor `sd` cannot share a group with
  the repeated factor (`hShape1` needs `m ≥ 1`; `t4SumH` separates such summands by `dkeyH`, but
  the whole fallback `dXH e` then fails on them); `c₀ log D` with one `D` only; the remainder after
  Hermite reduction must be exactly `c₀ D′/D` (no polynomial part in `τ₂`).

## 19. a119: the residue read at a point, several logarithms, one fraction split

Every limit of §18d came from one cost: the certificate `nChk`/`nChkS` checks identities of large
unnormalized codes (the residue polynomial `u₂` by Cramer's rule, the pseudo-remainder of `T̃`;
`47` s for `x/D²`, `D = 2 + cos(eˣ) cos x`). The *not elementary* side now uses only one kind of
exact identity, the congruences of the Hermite chains of §18a; everything else is read at a point
of `ℚ(i)³`, with a proof that a non-zero value at the point is a non-zero element.

### 19a. A ring morphism at a point (`Mixed/Tan4PtEval.lean`)

* `IsReg φ ε z`: `z φ(d) = φ(n)` with `ε d ≠ 0`, for `φ : A →+* E` injective and `ε : A →+* R`
  (here `A = R[X][X][X]`, `φ` the evaluation at `x, v, τ₁`, `ε` the evaluation at the point).
  The regular elements form a subring `regS` (`isReg_add/mul/neg`), `πv` (the value, well defined
  by the injectivity of `φ`: `πv_eq`) is a ring morphism `πS : regS →+* R`, and `regS` is local:
  an element with a non-zero value is a unit (`isReg_inv`, `isUnit_of_πS`). Hence
  `ne_zero_of_πv`: **a non-zero value at the point proves a non-zero element** — the evaluation
  morphism asked for in the brief, on the local ring of the point rather than on the polynomial
  ring (the codes are fractions at every level).
* `JR z a b`: `z`, `z′` regular with values `a`, `b` (first-order jets); closed under `+`, `·`, `−`,
  inverses of non-zero values (`JR_add/mul/inv`, Leibniz); `jPoly`/`jFrac` (computable, Horner's rule
  on jets) with `jPoly_spec`/`jFrac_spec`: a code of a fraction of polynomials whose coefficient
  jets exist has the computed jet. No derivation of codes is ever computed.
* `P0 P p`: `P ∈ E[X]` lifts to `regS[X]` with image `p ∈ R[X]`; closed under the ring operations,
  `C`, `X`, `derivative`, `natCast`; `P0_lpE`: a list of jets gives `P0` for the polynomial and for
  `mapCoeffs` of it (the derivatives of the coefficients).
* **`dvd_transfer`**: `sd ∣ W` in `E[X]`, `sd` keeping its degree at the point ⇒ `p_sd ∣ p_W`
  in `R[X]` (`modByMonic` over `regS` after dividing by the unit leading coefficient,
  `map_modByMonic`). With `remOK` (a non-zero remainder of `p_W` modulo `p_sd`, computed in `R`,
  checked by `CPoly.beq`): `sd ∤ W` without computing `W`.
* **`coprime_transfer`**: `f` keeping its degree, `p_f` and `p_g` coprime in `R[X]` (`copOK`:
  `CPoly.egcd` ends with a non-zero constant) ⇒ `f`, `g` coprime: the resultant of the lifts over
  `regS` (`exists_mul_add_mul_eq_C_resultant`) has the value `lc^j · resultant p_f p_g ≠ 0`
  (`resultant_map_map`, `resultant_add_right_deg`, `resultant_ne_zero`), hence is a unit.

### 19b. The residue test without the residue polynomial (`Mixed/Tan4Pt.lean`)

* **`res_coreQ`**: for `B/(c τᵏ sd)` with `sd` coprime to `D(sd) = sd^κ + η X ∂sd` and `sd(0) ≠ 0`,
  the `b`, `r` of `residueTest_step_exponential` are taken abstractly (`Xᵏ b ≡ B`, `r D(sd) ≡ b`,
  from `IsCoprime`); `δ = mapCoeffs · ∂sd − ∂ · sd^κ` is a derivation with `δ(sd) = 0`, so
  `sd ∣ δr` gives `sd ∣ W₃`,
  `W₃ = Xᵏ⁺¹ δB D(sd) + k Xᵏ sd^κ B D(sd) − Xᵏ⁺¹ B δ(D(sd))` (one `linear_combination` of six
  identities). `W₃` needs the jets of the coefficients of `B`, two derivatives of those of `sd`
  (the jets of the codes `mapD sd`), and the jet of `η`. No `u₀`, `u₁`, `u₂`, no `T̃`.
* **`models3J`**: the explicit model of `models3` with, for every point whose jets of `v`, `τ₁`
  exist (`tj3`: `v′ = a₁′ v`, `τ₁′ = η₁ τ₁` read from the codes `a1d`, `etaC`), `JR` for every code
  whose jet `ej3` exists; `phi3_inj` (`x`, `v`, `τ₁` algebraically independent: `inj_eval₂` level by
  level from `tower_cert`).
* `ptW`/`ptFin` (computed in `ℚ(i)`): the jets of the last remainder `B/c`, of `sd`, `mapD sd`, `η`;
  `c`, `sd(0)` non-zero at the point, `deg sd ≥ 1`, `copOK sd D(sd)` at the point (⇒ `sd`
  squarefree), `remOK` of `W₃` modulo `sd` at the point (`W3C`, `toPoly_W3C`, `P0_W3`).
  `hTestP` = the chains `hPreT` of a114, then `ptW`; **`hCoreP`**, **`t4_notP`**.
* Profile (interpreter, `x/D^m`): `m = 1`: `u₀` (Cramer) `1.4` s of `1.5` — removed by the
  resultant at the point; `m = 2`: chain `7.8` s, steps `1.7`, `ptW` `0.2`; `m = 3`: chain `684` s.
  The Hermite chain (its exact congruences and next remainders) is what remains.

### 19c. The routes (`Tan4PtRoute.lean`, `Tan4LogRoute.lean`, `Tan4Split.lean`) and the tool

* `hShapeP`: `sd` from a factor of a denominator *or a whole denominator* (products of factors),
  `1 ≤ deg sd ≤ 4`, every summand `τ₂ᵏ sdᵐ`, `m ≤ 4` (`hShape1`); `hDecP`: nothing for `m ≥ 3`,
  else the chains, *not elementary* by `ptW` at the point of `t4Pt` or a second point
  (`hDecP_false` ⇒ `hTestP`), *elementary* as in a114 when some `m = 2` (`hDecP_true` ⇒ `hTestE`);
  `t4PairP_spec`, `t4DecideP_ok` (second order only without a shape in the first).
* `t4PairL` (*elementary* only): `∑ cᵢ log Dᵢ` over the factors of the denominators with `τ₁` or
  `τ₂` (at most four), the `cᵢ` solving the linear system of the values at as many points
  (`t4Pts`, `gaussS`, untrusted), checked by `gCheck` (`t4_el`); `t4DecideL_ok`.
* `dXP` (the decider of a group in `t4SumP`): by the multiplicities of the shape (`shOrd`):
  none, `t4DecideL`, `t4DecideP`, then `dXH` (a114); `m = 1`: `t4DecideL`, `t4DecideP`; `m = 2`:
  `t4DecideP`, `t4DecideL`; `m ≥ 3`: `t4DecideL` only. With a shape `dXH` is not tried (a constant
  residue at the point is a constant residue for its search too; this cut `(D′ + x D)/D` from
  `15` s to `0.4` s before the split existed). `t4SumP_ok`.
* `t4PairS`: `splitT` writes `n/d` with `n` a sum, some summand of which has the factor `d`, as
  `(∑ other summands)/d + ∑ cancelled summands` (`cancelD`, `fracPieces`); **`splitT_val`**: the
  value is kept when the cancelled `d` are not zero, which is checked on their codes over the four
  levels (`t4_ne0`); the split tree, padded with `0 · n`, is decided by `t4SumP`. `t4SumS` =
  `t4DecideS`, then `t4SumP`; `tDecideT4R = runTrigN t4SumS`, `tDecideT4R_spec`,
  `tDecideT4R_tok`. CLI: the route `trigT4` calls `tDecideT4R` (same place, no chain edit).
* Also proved, unused by the route: `t4_eqv` (a zero test of the codes of `tf − tf′` over the four
  levels proves `tf = tf′`; slower than `splitT_val` for `D²` denominators).

### 19d. Times (`rtb --ref`, the Mac under load)

* `x/D²`, `1/D²`, `eˣ/D²`: refused in `1.3–1.6` s (`47` s if enabled) → *not elementary*
  `0.9–1.25` s. `D′/D² + x/D`, `D′/D² + 1/D`: `4.4–4.8` s → `2.0–2.3` s. The a110 *not elementary*
  vectors `x/D`, `1/D`, `x/(3 + sin(eˣ) cos x)`, …: `0.8–1.35` s → `0.11–0.17` s;
  `x/D + x eˣ cos(eˣ)` `4.1` → `3.4` s (the whole, still by the search of a110).
* `deg sd = 4`: `x/(2 + cos(eˣ) cos 2x)` `2.6` s (other order) → `0.14` s; `x/(3 + cos(eˣ) + cos 2x)`
  `1.2` → `0.18` s; `x/(2 + cos(2eˣ) cos 2x)` (degree 4 in both orders) outside → `0.24` s;
  `x/((2 + cos x)(3 + cos(eˣ))(2 + sin(eˣ) sin x))` outside → `0.38` s.
* One fraction: `(D′ + x D)/D`, `(D′ − D)/D`, `(D′ + cos x · D)/D` *elementary* `0.16–0.23` s (no
  answer in `15–17` s before); `(D′ + D²)/D²` *elementary* `1.9` s; `(x ± D²)/D²`, `(x D + 1)/D`,
  `(D′ + x eˣ cos(eˣ) D)/D` *not elementary* `0.13–1.0` s.
* Several logarithms in one fraction: `(D₁′D₂ + D₂′D₁)/(D₁D₂)`, `(2D₁′D₂ − 3D₂′D₁)/(D₁D₂)`,
  `(D₁′(3 + cos eˣ) + 2eˣ sin(eˣ) D₁)/(D₁(3 + cos eˣ))` *elementary* `0.85–1.3` s;
  `(D₁′D₂ + x D₁)/(D₁D₂)` *not elementary* `1.3` s (`18` s with the Cramer `u₀` at degree 4).
* `x/D³`, `x/D⁴`: `59` s and over `60` s with the first version of this route (the chains at
  `m ≥ 3`) → refused in `0.15–0.25` s.
* The cost on the elementary a110/a112 vectors: `+0.04` s (the failed point attempt).

### 19e. What remains

* Multiplicities `m ≥ 3`: the Hermite chain is exact and costs a minute at `m = 3` (its
  congruence `ℓᵉ(q Bⱼ + ũ Mⱼ) = Q sd` and the next remainder grow with each step). A chain at the
  point is not sound by itself; a one-step reduction modulo `sd^{m−1}`, or the residues of the
  Laurent expansion at a root read at the point, would be the next design.
* Summands without the factor `sd` in a group (`m = 0`, `x/D + x eˣ cos(eˣ)` as a whole): `hShape1`
  needs `m ≥ 1`; a summand `B/(c τᵏ)` could enter `hPreG` as `B sd/(c τᵏ sd)` (its residue is `0`).
* The split is syntactic: a numerator expanded into monomials (`D′ + x D` multiplied out) is not
  split; the algebraic split (exact division by `sd`, the coefficients reduced at level 3, codes
  converted back to trees) is still the general way (§17d, §18d).
* *Elementary* with a rational part and several logarithms (`(A/D)′ + c₁ D₁′/D₁ + c₂ D₂′/D₂` in one
  fraction): `remLogOK` has one `c₀`; `t4CandsL` has no rational part.
* Three arguments (height 5), algebraic residues on the elementary side, arguments outside
  `ℚ[x, v]`: as in §16e.

## 20. a127: arguments of different kinds through a change of variable, sums decided part by part

a120's survey (`notes/survey120.md`) left two clusters: sines and cosines of arguments of
different kinds (§6 there: `cos x tan √x`, `sin(log x) cos x`, `cos(exp(eˣ))`) and sums whose
terms belong to different classes, one of them not elementary (§7 there:
`x/log(x + 2) + cos(log x)/x`, `exp(x) cos(eˣ) + 1/√(sextic)`).

### 20a. The change of variable before the deciders of several arguments (`Mixed/UnifiedTrigSubN.lean`)

No decider of several arguments takes `x` with `√x`, or `x` with `log x`: the first needs the tower
`ℚ(i)(w)(e^{iw})(e^{iw²})`, the second `ℚ(i)(x)(x^i)(e^{ix})`. Both are already deciders' shapes
after a change of variable: with `w = root(x, k)` the arguments are polynomials in `w`
(`tDecideN`), with `u = log x` they are `u` and `eᵘ` (`tDecideEH`, `tDecideXBC2`), and with
`v = eˣ` the argument `exp(eˣ)` is `exp(v)` (`aeDecideX`, `Tower.decide3` of the shape
`expArgExp`).

* **`rtSubK_tok`**: `TOK T → TOK (rtSubK T k)`. `rtSigU k` reads an expression of `UTN` in
  `w = root(x, k)` (`rtSigN` on the parts and on the arguments, the other nodes carried along,
  their values those of their unique preimage, `rtRho`); the integrand is multiplied by `k w^{k−1}`.
  The field and the `Sⱼ`, `Cⱼ` are the same, the derivation is `k w^{k−1} d/dx`: `Sⱼ′ = bⱼ′ Cⱼ`
  holds for any rescaling, and `hasElementaryIntegral_rescale_iff` moves the decision back. The
  proof of `tDecideRtG_spec` (one argument, a62) for a list of arguments.
* **`lgSubT_tok`**: `u = log x` (`sigL`, `tauL`; the factor `exp u = x`; `logSub_realizes`: the
  clauses of `logSub_core` without the hypothesis on the constants, which `TOK` does not give).
* **`exSubT_tok`**: `v = exp x` (`sigE`, `tauE`; the factor `1/v`). `x` is the node `log v` of the
  reading; when `x` occurs only inside `exp x` the node is kept by a term `0 · log v`
  (`exPad`), so the field generated by the nodes of the reading is the field of the input
  (`expSub_realizes`: the clause of `log v` is `δx = 1/v = δv/v`). After the reading through
  `exp(i bⱼ)` the term is removed by `stripG` (a102's `zsum_spec`: the nodes put back one at a
  time), so `aeDecideX` sees `cos(exp v)/v` alone (`exTS_tok`).
* `subTS`: `tDecideN` (gated by `invMono`: inverses only of products of sines, cosines and parts
  without them; `1/(2 + sin w)` takes minutes in `tDecideN`), `tDecideEH`, `tDecideXPP`,
  `tDecideXBC2`, `tDecideNA`, `tDecideEHA`, `tDecideT4R` (`subTS_tok`, with `TOK.orElse'`,
  `TOK.guard`). **`tDecideSubR_tok`** (the orders `k` of the roots `root(x, k)` of the input, in
  turn), **`tDecideSubL_tok`**, **`tDecideSubE_tok`**.
* CLI: the route `trigSub` (after `trigT4`, before `a102Text`): `w = root(x, k)`, then `u = log x`,
  then `v = exp x`, each only when its node is there.

Decided now (all four modes, 0.05–1 s): `sin x sin √x`, `cos x cos √x`, `cos x tan √x`,
`cos x/sin √x`, `sin x sin ∛x`, `tan(√x) sin(x)/√x`, `sin(log x) cos x`, `x sin(log x) cos x`,
`cos(2 log x) sin x`, `sin(log x) eˣ`, `cos(exp(eˣ))`, `sin(exp(eˣ)) exp(eˣ)`,
`cos(exp(eˣ))/(eˣ + 1)` (not elementary). Derivatives of such products were already decided
(elementary) by `nestXDecideN`.

### 20b. A field generated by elementary steps (`Mixed/StepExt.lean`)

**`Differential.hei_iff_steps`**: `N` a subfield of `E` closed under the derivation, `E` generated over
`N` by a list of steps, each over the field of the steps before it (`Steps`, `stepTop`; `GStep`):
an exponential, a logarithm, an arctangent, a tangent or a root of an element of that field, or a
sine and cosine pair `(S, C)` of one (`S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1`). Then `f ∈ N` has an
elementary integral over `N` iff over `E`. No hypothesis on the constants. Proof: in `M = E(i)`
(inside an algebraic closure) every step is an exponential, a logarithm or algebraic over the
tower built so far (`step_one`): `2i·atan a` is the logarithm of `(1 + ia)/(1 − ia)`,
`(1 + i tan a)/(1 − i tan a)` the exponential of `2ia`, `C + iS` the exponential of `ib`
(`(C + iS)(C − iS) = 1`); `steps_tower` by induction (the images of the fields by `comap`); the
last tower is `⊤` as in `TanExt`; `M` is finite over `E`. `termwise_not`, `termwise_el`: the two
uses for a sum.

### 20c. Sums decided part by part (`CLI/Parse.lean`: `termGroups`, `termwiseRef`, `refTextP`)

The terms of a sum are grouped by common nodes (`PE.atomsT`: exponentials, logarithms, roots,
arctangents, and `sin a` for both `sin a` and `cos a`; a term joins every group with which it shares
a node; the terms without nodes form one group). Each group is decided by the reference function
`refTextE` alone, i.e. in the field generated by `x` and its own nodes (every route's theorem holds
in every differential field with the equations of the nodes, in particular in that subfield). The
field of the sum is generated over the field of a group by the nodes of the other groups, each a
step of `hei_iff_steps` over the field before it (the nodes in the order of their arguments). So:
every group elementary ⇒ elementary (`termwise_el`); exactly one group not elementary, the
others elementary ⇒ not elementary (`termwise_not`); otherwise no answer from this route.

Order and gates (`refTextP`, used by `refText`): only when every group has nodes nested at most
twice (`PE.depthT ≤ 2`: `sin(asinh(3x))` alone runs for minutes while the whole sum is refused in
0.3 s); first, before the whole, when the groups differ in their kinds of nodes (`kindSig`: the
whole can take long, `(…)exp(…) + 3/√(quintic)` timed out); otherwise after the whole, when it gives
no decision. The parts stop at the first part without an answer or the second "not elementary".
Of the 3432 vectors, 147 have two groups or more; their status does not change.

Decided now: all 8 inputs of a120's cluster 7 (two of them timed out before, the others were
refused), e.g. `x/log(x + 2) + cos(log x)/x`, `exp(x) cos(eˣ) + 1/√(sextic)`,
`3 sin(cubic) + 1/(2√x√(x + 1))`, `(…)/(cubic)^{3/4} + 1/√(quintic)`; and sums of a sine of one kind
with one of another (`cos x + sin(log x)`, `sin √x + cos x`, `sin(log x) + cos x²`).

### 20d. What remains

* Nested functions in arguments with a second argument: `log(x + 2) cos(log x)` (after `u = log x`:
  `log(eᵘ + 2)`, a logarithm over `eᵘ` beside `e^{iu}`), `√x tan(log x)` (`√(eᵘ)` is
  `exp(u/2)` only under the function semantics), `x cos(exp(eˣ))` (`log v` beside `exp(i eᵛ)`:
  `aeDecideX` has one primitive or one exponential below the top), `log(x + 2) sin(eˣ)`,
  `asin(x/2)/cos(eˣ)`: a decider over towers with a logarithm and an exponential below the
  exponential `exp(i b)` (the MT tower with a tangent kind, §1b).
* Trigonometric functions of trigonometric functions (`tanh(tan(x² − x + 2))`, `exp(sin(eˣ))`,
  `cos(cos x + atan(2x²))`) and the derivative-shaped survey inputs with them (0423, 0430, 0470,
  0494, 0506): the proposal `F` of `nestXDecideN` does not reach two nested levels.
* Sums: two parts not elementary are left to the whole (`exp(x²) + x exp(x²+1)` is decided by the
  whole, `√(x³+1) + √(x+1)·√(x³+1)/√(x+1)`… are not). The groups are syntactic: `exp(2x)` and
  `exp(x)` are different nodes (correct, the field argument does not need independence) but then
  the whole decides two parts of one class better; a part with nodes nested three times is never
  split off.
* `cos(x)/(2 + sin √x)`: after `w = √x` the shape `2w cos(w²)/(2 + sin w)` (a denominator in one
  exponential, a numerator in another) is refused at once by the gate; `tDecideN` on it takes
  minutes.

## 21. a133: sines and cosines of sines, cosines and exponentials — an exponential of `i x` as the variable

survey130 item 4 ("trigonometric functions of these arguments", 48 refusals; cluster 6). The
leftovers after a127 (§20d), by shape, on a130's 49 refused inputs (raw data
`/media/bigdisk/rtb-scratch/agents/a130/raw/`):

| shape | example | inputs | now |
|---|---|---|---|
| trig of trig of a linear argument, other trig of linear multiples | `sin(x/3) sin(sin x)`, `cos(sin(2x − 1)) tanh(3x)` | 1189, 1161, 1571, 0437, 1195 | 1189, 1161 decided; `sin(sin(sin x))` (three levels), offsets `sin(x + 2) cos x`, quotients: open |
| trig or exp of trig of `eˣ`, `log x` | `exp(sin(eˣ))`, `cos(cos(log x))`, `(x + 1) tanh(sin(log x))` | 1574, 1185, 1178, 1196, 1208, 1213 | 1574, 1185, 1178 decided; `tanh(cos(log x)/(x + 3))` (eᵘ inside the argument) open |
| trig of `cosh`, `sinh` | `tan(cosh(x + 1))` | 1152 | decided |
| trig of `log x` beside `eˣ`, `√x`, `asin` | `eˣ tan(log x)`, `√x tan(log x)`, `tan(log x) asin(x/3)` | c123, c134, a023, 1147, 1114, 1121 | open: `exp(eᵘ)` is an exponential of a hyperexponential (`expArgHexp`); `√(eᵘ)` a root node; the arcsine a conic |
| trig of `tan`, quotients | `tanh(tan(eˣ))`, `sin(tan(eˣ))/(3x − 1)`, `cos(sinh(x/3)/(cos(…) + 2))` | 1169, 1181, 1115, 1195, 1205 | refused at once (gate: no quotient inside the arguments; `tanh(tan v)` reads as an exponential of a rational function with poles off `0`, `∞`, minutes in `Tower.decide3`) |
| trig of `exp(eˣ)` beside `x` | `x cos(exp(eˣ))` | c122 | open (height 3 over `ℚ(i)(v)`) |
| trig of a rational function beside `eˣ` | `eˣ cos(x/(x + 1))` | c138 | decided (`tqFor0`, in the variable `x`) |
| derivative-shaped, `asinh`/`asin`/`atan` beside | 0427, 0436, 0442, 0453, 0454, 0459, 0469, 0472, 0486, 0487, 0504, 1134, 1137, 1157, 1163, 1167, 1173, 1174, 1123, 1118 | open (several algebraic or primitive levels beside; 1163, 1173, 1134, 0504, 0455 time out as before) |

### 21a. The reading and the variable (`Mixed/TrigNest.lean`)

`PE.trigNestUE` (CLI, a reading stated in the tag): `sin a = (t − 1/t)/(2i)`, `cos a = (t + 1/t)/2`,
`t = exp(i a)` at every depth, `t = τᵏ` for the integer multiples of one linear argument, likewise
for the real exponentials, `exp(−b) = 1/exp(b)`. The read expression has the nodes `i`, an
exponential `v = exp(α x + β)` (`α = c` or `c i`), and one or two exponentials `exp(bⱼ)` with
`bⱼ = pⱼ x + Rⱼ(v)` (`linXR`: a polynomial of degree ≤ 1 in `x` over `ℚ`, or a rational function
of `v` over `ℚ(i)`, `ratKvN`). `exp(i sin x)` is `exp((v − 1/v)/2)` for `v = exp(i x)`.

* `D = (α v)⁻¹ d/dx`: `D v = 1`, `D exp(bⱼ) = ηⱼ exp(bⱼ)`, `ηⱼ = pⱼ/(α v) + Rⱼ′(v)`
  (`tqEta_deriv`; `ηⱼ = Gnⱼ/Gdⱼ` proposed by `tqRed`, checked by `tqEtaChk`: `Gd ≠ 0`,
  `Gn·d = Gd·n` over `ℚ(i)`), `θ = α x`, `D θ = 1/v`.
* The values of the rational functions at `v`: `ratKvN_val` needs the denominators not to vanish:
  **`nf_eval_ne_zero`** — a non-zero polynomial over the number field (whose image consists of
  constants) does not vanish at an element with non-zero derivative (`transcendental_of_deriv_ne_zero`
  over the constants `Kc`, the number field mapped into `Kc` by choice of preimages).
* One exponential: `Tower.decide3` of `hexpPrim` over `ℚ(i)(v)(θ)` (**`tqFor1_spec`**; `x = θ/α`
  in the tree, `toMEθ`). Two: `hexpHexp` over `ℚ(i)(v)`, `x` only inside the nodes, under the
  logarithm `θ` (**`Tower.decide3_hexpHexp_log`**, the proof of `decide3_expHexp_log` for two
  hyperexponentials; **`tqFor2_spec`**). The independence of the characters is the `certs` of
  `hexpHexp` (`hexpHexpIndepAll`): no answer when it fails (dependent exponentials).
* Two exponentials of rational functions of `x` over `ℚ(i)` without a change of variable:
  **`tqFor0_spec`** (`ratKx`, `decide3_hexpHexp_nat`).
* `tqDecide` (the exponential nodes as the variable in turn), `tqChain` = `tqDecide`, `twBase
  tqDecide` (`u = log x`, `v = exp x`), `uDecideRtG` (`w = root(x, k)`), **`tqChain_ok`**.

CLI: `a133TrigText` last in the reference chain, and first (`a133TrigFirst`, inside the first
`direct`) for a sine or cosine of an expression with a sine or cosine: the routes before it take
16 s on `x cos(sin x)` (now 0.05 s, not elementary) and `cos(sin x) tanh x`-type inputs. Gates:
no quotient by an expression with an exponential, a sine or a cosine in the arguments of the
nested functions (`PE.a133NoDiv`), at most three exponential
nodes, at most one quotient by a sum with an exponential node (`a133InvExp`: `(1 − tanh² x)
cos(sin x) − …` takes minutes in `decide3`; refused in 0.08 s). Refusals name the arguments, in
the default mode ("unsupported: trigonometric functions of these arguments: x, sin(x)") and in
`--ref` ("outside the class of uDecide (uClass is false); trigonometric functions of the arguments …").

Decided now (all four modes, 0.03–1.2 s): survey c138 `eˣ cos(x/(x + 1))`, 1152 `tan(cosh(x + 1))`, 1161
`cos(sin(2x − 1)) tanh(3x)`, 1178 `(x + 1) tanh(sin(log x))`, 1185 `cos(cos(log x))`, 1189
`sin(x/3) sin(sin x)`, 1574 `exp(sin(eˣ))` (all not elementary), and 50 generated inputs
(`gen/gen4.py`, seed 133): 20 derivatives (E), `exp(sin(x/3)) cos x` (E: the RDE has a Laurent
solution), 29 not elementary (`x cos(sin x)`, `eˣ sin(sin x)`, `cos(sin x)²`, `sinh(sin x)`,
`exp(cos(eˣ))`, `x sin(cos(log x))`, …), checked independently by `gen/rdecheck.py`,
`gen/rdecheck2.py` (sympy: in `v = exp(i c x)` the Risch equations `Y′ + (j(−i)/v + k R′)Y = f_{jk}`
for the monomials `Wʲ Tᵏ`, `Y` a polynomial in `L = log v` with Laurent coefficients; the orders at
`0` and `∞` bound the support) or a stated argument (`f(v) T / L`: no solution with a pole at `L = 0`).

### 21b. What remains

* Three nested levels (`sin(sin(sin x))`): an exponential of a Laurent polynomial in an
  exponential (`expArgExp` takes polynomials only).
* `eˣ tan(log x)` (`exp(eᵘ)` over `ℚ(i)(v)` with `eᵘ = v^{−i}`: `expArgHexp`), `√x tan(log x)`
  (`√(eᵘ)` a root node; reading `root(exp a, k)` as `exp(a/k)` is sound in `Realizes` but the
  factor `eᵘ = x` of the change of variable is then a dependent exponential).
* Offsets: `sin(x + 2) cos x` (`exp(i(x + 2))` and `exp(i x)` differ by the constant `e^{2i}`).
* Quotients inside the nested arguments (`tanh(tan(eˣ))`): the decision of `hexpPrim` with a
  rational `η` with poles off `0`, `∞` takes minutes.
* The timeouts of the arcsine products (`cos(2x − 1) asin(x/2)`, 16 s) are unchanged.

## 21. a134: height-three hyperexponential towers and dependent logarithms (UnifiedTrigHexpMore, FrontSemLog)

* **`Uni.uDecideHexpMore` (`uDecideHexpMore_ok : UOK`)** and **`Uni.tDecideHexpMoreN`
  (`tDecideHexpMoreN_tok : TOK`)**, `Mixed/UnifiedTrigHexpMore.lean` (2026-12-10 file, built
  unchanged): the `Tower3Spec` shapes `expHexp`, `expArgHexp`, `hexpPrim` over `ℚ` and
  `ℚ(i) = NFC.NF [1, 0, 1]` (`Tower.decide3_expArgHexp_code`), with a hyperexponential
  `exp(q p(x) + R(x))` whose exponent contains an inner primitive `atan u`/`log u` that does not
  occur elsewhere (dropped as an elementary step over the subfield, `thm_subfield_hei`), directly
  or after `twrRead` (`u = log x`, `v = exp x`, shifts). Hooked as `hexpMoreText` (last, in
  `a134Text`): without sines/cosines it needs an exponential node; with them, the reading of
  `trigBasesOf` (any number of bases, also non-polynomial ones such as `1/x`, `exp(atan x)`,
  `x/(x+1)`) and `runTrigN`. Unlike `UnifiedAtanLogI` (a132), its `decide3` shapes are fast:
  0.07–0.15 s on every input tried. Answers (survey130 item 4 and the file's examples):
  `cos(x) e^{atan x}`, `sin(x) e^{atan x}`, `cos(kx) e^{atan x}`, `cos(x) e^{1/x}`,
  `e^{e^{atan x}}`, `cos(e^{atan x})`, `sin(e^{1/x})`, `log(x) cos(1/x)`, `atan(x) sin(1/x)`,
  `e^{atan(log x)}`, `eˣ cos(x/(x+1))` not elementary (the E derivatives of these shapes were
  already decided by earlier routes). Still refused (no shape): `√x tan(log x)`, `eˣ tan(log x)`,
  `x cos(e^{eˣ})`, `sin(sin(sin x))`, and survey130 item 5 (`atan(eˣ)/√x`, `log x · atan(eˣ)`,
  `eˣ atan(log x)`: an arctangent of a transcendental beside another transcendental, which needs
  `atan` as a logarithm over `ℚ(i)`, a132's UnifiedAtanLogI, too slow as it is).
* **`Uni.frontSemLogDecideC` (`frontSemLogDecideC_okF : UOKF`)**, `Mixed/FrontSemLog.lean`: a
  logarithm node whose argument is a product of other nodes' arguments and rational constants is
  `⟦lin⟧ + κ` (`LogTree.ok`, `(ρ L − ⟦lin⟧)′ = 0` in every realization); `κ` is absorbed by a
  shift of another logarithm (`logShiftRun_ok`), of `x` (`varShiftRun_ok`) or by `log(c b) ↦ log b`
  (`logScaleRun_ok`), so the decision holds for every value of `κ`; base deciders
  `logBaseDecide` (`uDecide`, `uDecideE0`, `uDecideL0`, `uDecideL`, `uDecide0`, `conDecide`,
  `hexpDecide`, `rtDecideQ`), two rounds, before and after `normDep` (hence `UOKF`). The file's
  `frontSemLogDecideF` (branch hypothesis `LogStructRel`, true for the real logarithm) is not
  wired. Hooked as `frontSemLogText` (gate: `findLogTrees` or `candLogScale` non-empty).
  Answers: `eˣ/(log(kx) − log x + x)`, `e^{2x}/(log 3x − log x + x)`,
  `1/(log(x eˣ) − x − log x + log(log x))` not elementary. Refused (correctly: depends on `κ`)
  `x eˣ/(log 2x − log x + x)²`; refused although elementary for every `κ`:
  `x/(log 5x − log x + x)`, `log(log 2x − log x + x)`, `log x/(x (log 2x − log x + log x))`
  (no plan applies: the base deciders after the shift do not answer); survey130 item 11
  (`(log 6 − log 2 − log 3) e^{x²}`) and the dependent exponentials of item 7 unchanged.

## 22. a136: the trigonometric leftovers — constant offsets in nested arguments, quotients of two arguments, `eᶜˣ` beside `log x`

Task: the open shapes of §20d, §21b and survey130 item 4. Measured first (old binary, `--ref` and
default, 20 s): the plain offsets are already decided — `sin(x + 2) cos x` (`tDecideXPP`),
`cos(x + 1)²`, `sin(2x + 1) eˣ`, `tan(x + 1)` (`tDecide` in the multiples of `x + 1`),
`tan(x + 1) tan x`, `sin(x + 1) cos x/(2 + cos x)` (`tDecideSN`, under "cos h transcendental"),
and so are the products of arguments in a numerator (`sin x sin x²`, `cos x cos eˣ`,
`sin x/x + cos x²`, `cos x cos x² cos x³`, `sin x tan x²`: 25 inputs tried, all decided in
0.05–0.5 s). What was refused or timed out:

* offsets in nested functions: `exp(sin(x + 1)) cos x`, `sin(cos x) cos(x + 2)` (refused,
  0.05 s): a133's reading takes the multiples of one linear argument only;
* a quotient by an expression in one argument beside a numerator in another:
  `cos x/(2 + sin x²)`, `x cos x²/(2 + sin x)`, `sin x²/(1 + cos² x)`, `cos x/(3 + sin √x)`
  (timeouts: 16 s default, > 20 s `--ref`); `cos x/(2 + cos eˣ)` was decided;
* `eˣ tan(log x)` (refused, 0.2 s).

### 22a. A transcendental constant `μ = exp(i η)` in the nested reading (`Mixed/TrigNestMu.lean`)

`PE.trigNestMuUE` (CLI, stated in the tag like a133's reading): the linear trigonometric arguments
are `k β x + n η` (`η = daQGcd` of the offsets), `exp(i(k β x + n η)) = μⁿ τᵏ`, `τ = exp(i β x)`,
`μ = US.mu η = exp(i η)`, at every depth. Under `Realizes`, `μ` is only a non-zero constant and the
answer depends on it: `exp(sin(x + 1)) cos x = cos 1 · exp(sin y) cos y + sin 1 · exp(sin y) sin y`
(`y = x + 1`) is elementary iff `sin 1 = 0`. So the decision is made over `ℚ(i)(μ)`, `μ`
transcendental (`UOKS`, a129/a102's hypothesis for `tDecideSN`; Lindemann–Weierstrass for the real
functions): the deciders `tqFor1`/`tqFor2` of `TrigNest` rewritten for the coefficient field
`RFC.RatFuncC (NFC.NF fI)` (`tmFor1_spec`, `tmFor2_spec`, `tmDecide_ok : UOKS η (tmDecide η)`), the
embedding by `sh_embed`. The readings `ratKvG`, `linLeafG`, `linXRG` (rational functions of `v`)
and the trees `toMEθG`, `toMEvG` take the constant nodes from a table (`lookKM`: `i ↦ k`, `μ ↦ λ`;
`lookAM`: the atoms `3`, `4` = `csKL 0`, `csKL 1`), so they hold over any field of constants;
`rf_eval_ne_zero` is `nf_eval_ne_zero` for any field. `α` is read from the node (`tmAlphaOf`) and
checked against the coefficient (`decide (α = tmAlphaR ak)`). The computation over `ℚ(i)(μ)` costs
0.7–1.5 s (`--ref`) on the inputs tried, 2–3 s on the derivative-shaped sums.

CLI: `a136MuFirst` (first in `direct`, for a sine, cosine or exponential of an expression with a
sine or cosine) and `a136MuText` (last), gated as `a133TrigText` (no quotient in the nested
arguments, at most three exponentials besides `μ`, at most one quotient by a sum in them). The
certificate line states the hypothesis ("certified decision under the hypothesis that
mu = exp(i*h) is transcendental over Q …").

### 22b. A quotient by an expression in one argument, a numerator in another (`Mixed/TrigQuot.lean`)

`cos x/(2 + sin x²)` reads as an expression in `i`, `t₁ = exp(i x)`, `t₂ = exp(i x²)`: the shape
`hexpHexp` over `ℚ(i)(x)` of `tqFor0`. With `t₂` (the exponential of the denominator) on top the
residues of the denominator are taken over `ℚ(i)(x)(t₁)` and the computation runs for minutes;
with `t₂` at the bottom the top level is a Laurent polynomial in `t₁` and the decision takes
0.1–0.3 s (2 s on derivative-shaped sums with a squared denominator, measured in `#eval`).
`tqDecideQ` uses that order only (`tqInvExps`: the exponential nodes under a quotient by a
non-monomial; exactly one of the two), `tqChainQ` also in `w = root(x, k)` (`tqChainQ_ok : UOK`).
CLI `a136QuotText`, in `direct` before `a133TrigFirst` (the routes after it are those that time
out), gated: no nested trigonometric functions, exactly two exponential nodes in the reading,
exactly one of them in denominators.

### 22c. `eᶜˣ` beside a sine or cosine of `log x` (`Mixed/TrigExpLog.lean`)

After `u = log x` (`twBase`) `eˣ tan(log x)` has the nodes `i`, `v = exp(i u)`, `W = exp u` and
`T = exp(c W)`. In the variable `v` (`D = (i v)⁻¹ d/du`) `W` is hyperexponential over `ℚ(i)(v)`
(`η = 1/(i v)`, `tqEtaChk`) and `T` is the exponential of the polynomial `c W` in it: the shape
`expArgHexp` (a134's `decide3_expArgHexp_code`, with the tree `W · c`). The field also has
`θ = i u`, a logarithm of `v` not in the integrand: **`Tower.decide3_expArgHexp_log`** is the proof
of `decide3_hexpHexp_log` for that shape (the decision in the subfield `Kc(v, W, T)`, `E = N(θ)` an
elementary extension). `teCoef` reads `c` (`exp(2x)`, `exp(x·(−1))`), `teFor_spec`,
`teDecide_ok`, `teChain = teDecide ∪ twBase teDecide` (`teChain_ok : UOK`). CLI `a136ExpLogText`,
last.

### 22d. Tables

(before: the binary of dc5bd47 built in the clone; after: the final binary; `--ref`, seconds;
"ref." = "outside the class … trigonometric functions of the arguments …", "T" = timeout 20 s)

("after" for the vectors: the times of the final benchmarks, run with a Mac load of ~12;
the survey inputs: `tab.sh` on the final binary)

Shape 1 offsets (nested):

| ans | input | before `--ref` | before default | after `--ref` | after default |
|---|---|---|---|---|---|
| N | `exp(sin(x+1))*cos(x)` | ref. 2.26 | ref. 0.04 | N 0.761 | N 1.216 |
| N | `cos(sin(x+1))*sin(x)` | ref. 0.04 | ref. 0.05 | N 1.089 | N 1.612 |
| N | `sin(sin(x+1))*cos(x)` | ref. 0.04 | ref. 0.05 | N 1.102 | N 1.599 |
| N | `sin(cos(x))*cos(x+2)` | ref. 0.04 | ref. 0.05 | N 1.100 | N 1.848 |
| N | `cos(x)*exp(cos(x+1))` | ref. 0.04 | ref. 0.05 | N 0.800 | N 1.261 |
| N | `sin(x+1)*exp(sin(x))` | ref. 0.04 | ref. 0.04 | N 0.900 | N 1.532 |
| N | `exp(sin(x))*cos(x+1)` | ref. 0.04 | ref. 0.05 | N 1.010 | N 1.270 |
| N | `cos(cos(x-1))*sin(x)` | ref. 0.05 | ref. 0.05 | N 1.039 | N 1.278 |
| N | `sin(2*x+1)*exp(cos(x))` | ref. 0.05 | ref. 0.04 | N 1.361 | N 1.601 |
| N | `exp(sin(x/2+1))*cos(x/2)` | ref. 0.05 | ref. 0.05 | N 0.906 | N 1.033 |
| N | `sin(x)*sin(sin(x+1))` | ref. 0.04 | ref. 0.05 | N 1.305 | N 1.331 |
| N | `x*cos(sin(x+1))*cos(x)` | ref. 0.05 | ref. 0.05 | N 1.419 | N 1.607 |
| N | `sin(sin(x+1))*cos(cos(x))` (not a vector: no independent check, two nested exponentials) | ref. 0.04 | ref. 0.06 | N 1.28 | N 1.48 |
| N | `exp(cos(x+2))*sin(x-1)` | ref. 0.04 | ref. 0.04 | N 1.215 | N 1.551 |
| N | `cos(x+1/2)*sin(sin(x))` | ref. 0.05 | ref. 0.05 | N 1.310 | N 1.855 |
| E | `d/dx[sin(x)*cos(sin(x+1))]` | E 0.04 | E 0.06 | E 0.093 | E 0.219 |
| E | `d/dx[exp(sin(x+1))*cos(x)]` | ref. 0.05 | ref. 0.05 | E 2.556 | E 2.886 |
| E | `d/dx[cos(x+2)*sin(cos(x))]` | E 0.05 | E 0.06 | E 0.098 | E 0.234 |
| E | `d/dx[exp(cos(x-1))*sin(x+1)]` | ref. 0.04 | ref. 0.05 | E 2.908 | E 3.162 |
| E | `d/dx[sin(2*x)*exp(sin(x+1))]` | ref. 0.04 | ref. 0.05 | E 3.353 | E 3.156 |
| E | `d/dx[sin(x/2)*cos(sin(x+1))]` | E 0.06 | E 0.06 | E 0.077 | E 0.218 |
| E | `d/dx[sin(sin(x+1))*cos(cos(x))]` | E 0.05 | E 0.06 | E 0.072 | E 0.251 |
| E | `d/dx[cos(x)*exp(sin(x+3))]` | ref. 0.04 | ref. 0.05 | E 2.337 | E 2.760 |
| E | `d/dx[x*sin(x)*exp(cos(x+1))]` | ref. 0.05 | ref. 0.05 | E 2.834 | E 3.513 |
| E | `d/dx[sin(x+1)*sin(sin(x))]` | E 0.05 | E 0.06 | E 0.044 | E 0.211 |

Shape 2 quotient of two arguments:

| ans | input | before `--ref` | before default | after `--ref` | after default |
|---|---|---|---|---|---|
| N | `cos(x)/(2+sin(x^2))` | T  | ref. 16.06 | N 0.157 | N 0.161 |
| N | `sin(x)/(2+cos(x^2))` | T  | ref. 16.05 | N 0.124 | N 0.148 |
| N | `x*cos(x^2)/(2+sin(x))` | T  | ref. 16.07 | N 0.144 | N 0.453 |
| N | `cos(x^2)/(2+sin(x))` | T  | ref. 16.08 | N 0.142 | N 0.143 |
| N | `sin(x^2)/(1+cos(x)^2)` | T  | ref. 16.05 | N 0.231 | N 0.397 |
| N | `sin(x)*cos(x^2)/(2+cos(x^2))` | T  | ref. 16.06 | N 0.230 | N 0.199 |
| N | `sin(x)/(x^2+cos(x^2))` | T  | ref. 16.07 | N 0.193 | N 0.236 |
| N | `cos(x)/(1+x*sin(x^2))` | T  | ref. 16.07 | N 0.192 | N 0.353 |
| N | `cos(x)/(2+sin(x^3))` | T  | ref. 16.07 | N 0.109 | N 0.301 |
| N | `sin(2*x)/(3+cos(x^2))` | T  | ref. 16.05 | N 0.134 | N 0.326 |
| N | `cos(x)/(3+sin(sqrt(x)))` | T  | ref. 16.05 | N 0.139 | N 0.293 |
| N | `exp(x)/(2+sin(x^2))` | N 0.72 | N 0.93 | N 0.123 | N 0.468 |
| N | `cos(x^2)/(2+cos(x))` | T  | ref. 16.06 | N 0.147 | N 0.337 |
| E | `d/dx[sin(x)/(2+sin(x^2))]` | E 0.04 | E 0.07 | E 0.059 | E 0.247 |
| E | `d/dx[sin(x^2)/(2+sin(x))]` | E 0.06 | E 0.06 | E 0.047 | E 0.217 |
| E | `d/dx[cos(x)/(3+cos(x^2))]` | E 0.06 | E 0.07 | E 0.053 | E 0.164 |
| E | `d/dx[x*sin(x^2)/(2+cos(x))]` | E 0.05 | E 0.07 | E 0.050 | E 0.294 |
| E | `d/dx[sin(x^3)/(2+cos(x))]` | E 0.06 | E 0.08 | E 0.060 | E 0.065 |
| E | `d/dx[x^2/(2+sin(x)) + sin(x^2)]` | E 0.72 | E 0.96 | E 0.788 | E 1.520 |
| E | `d/dx[cos(x)*sin(x^2)/(2+sin(x^2))]` | E 0.04 | E 0.06 | E 0.053 | E 0.246 |

Shape 4 eᶜˣ beside log x:

| ans | input | before `--ref` | before default | after `--ref` | after default |
|---|---|---|---|---|---|
| N | `exp(x)*tan(log(x))` | ref. 0.34 | ref. 0.21 | N 0.226 | N 0.469 |
| N | `x*exp(x)*tan(log(x))` | ref. 0.18 | ref. 0.23 | N 0.253 | N 0.552 |
| N | `exp(x)/(2+sin(log(x)))` | ref. 0.29 | ref. 0.30 | N 0.305 | N 0.475 |
| N | `exp(2*x)*tan(log(x))` | ref. 0.18 | ref. 0.19 | N 0.240 | N 0.400 |
| N | `exp(x)*tan(2*log(x))` | ref. 0.09 | ref. 0.09 | N 0.115 | N 0.232 |
| N | `exp(x)*sin(log(x))/(2+cos(log(x)))` | ref. 0.22 | ref. 0.23 | N 0.302 | N 0.284 |
| N | `exp(-x)*tan(log(x))` | ref. 0.21 | ref. 0.19 | N 0.241 | N 0.341 |
| N | `exp(x)/(x*(2+cos(log(x))))` | ref. 0.10 | ref. 0.11 | N 0.175 | N 0.294 |
| N | `exp(x)*tan(log(x)/2)` | ref. 0.08 | ref. 0.09 | N 0.134 | N 0.341 |
| N | `x^2*exp(x)/(3+sin(log(x)))` | ref. 0.35 | ref. 0.36 | N 0.410 | N 0.595 |
| E | `d/dx[exp(x)*tan(log(x))]` | E 0.06 | E 0.07 | E 0.060 | E 0.078 |
| E | `d/dx[exp(x)/(2+sin(log(x)))]` | E 0.06 | E 0.06 | E 0.059 | E 0.083 |
| E | `d/dx[x*exp(x)*tan(log(x))]` | E 0.05 | E 0.06 | E 0.067 | E 0.239 |
| E | `d/dx[exp(2*x)*tan(2*log(x))]` | E 0.06 | E 0.07 | E 0.078 | E 0.095 |
| E | `d/dx[exp(x)*cos(log(x))/(2+sin(log(x)))]` | E 0.06 | E 0.06 | E 0.068 | E 0.087 |
| E | `d/dx[exp(-x)/(3+cos(log(x)))]` | E 0.06 | E 0.06 | E 0.061 | E 0.151 |

The task's and survey130's inputs:

| input | before `--ref` | before default | after `--ref` | after default |
|---|---|---|---|---|
| `sin(x+2)*cos(x)` | E 0.25 | E 0.09 | E 0.06 | E 0.07 |
| `cos(x+1)^2` | E 0.06 | E 0.08 | E 0.04 | E 0.06 |
| `sin(2*x+1)*exp(x)` | E 0.08 | E 0.25 | E 0.07 | E 0.18 |
| `tan(x+1)` | E 0.05 | E 0.12 | E 0.06 | E 0.09 |
| `sin(x)*sin(x^2)` | N 0.10 | N 0.10 | N 0.08 | N 0.10 |
| `cos(x)*cos(exp(x))` | N 0.08 | N 0.09 | N 0.08 | N 0.10 |
| `sin(x)/x + cos(x^2)` | N 0.10 | N 0.12 | N 0.09 | N 0.13 |
| `sin(sin(sin(x)))` | ref. 0.05 | ref. 0.05 | ref. 0.05 | ref. 0.05 |
| `exp(x)*tan(log(x))` | ref. 0.18 | ref. 0.21 | N 0.24 | N 0.23 |
| `sqrt(x)*tan(log(x))` | ref. 0.27 | ref. 0.24 | ref. 0.25 | ref. 0.21 |
| `tan(sqrt(x))*cos(x)` | N 0.16 | N 0.19 | N 0.14 | N 0.14 |
| `cos(2*x-1)*asin(x/2)` | T  | ref. 16.09 | T  | ref. 16.06 |
| `sin(x+sqrt(2))*cos(x)` | ref. 1.58 | ref. 1.60 | ref. 1.64 | ref. 1.55 |
| `x*cos(exp(exp(x)))` | ref. 0.06 | ref. 0.07 | ref. 0.06 | ref. 0.07 |
| `sin(log(2*x))*cos(log(x))` | ref. 0.06 | ref. 0.06 | ref. 0.05 | ref. 0.07 |


### 22e. What is left

* Three nested levels (`sin(sin(sin x))`): `exp(i sin(sin x)) = exp((T₁ − 1/T₁)/2)` is an exponential
  of a *Laurent* polynomial in the exponential `T₁ = exp(i sin x)`; `expArgHexp` takes polynomials
  (`argCodeW`: one denominator free of `t₁`). Needs a new `Tower3Spec` shape (or `T₁⁻¹` as a second
  generator).
* `√x tan(log x)`: after `u = log x` the node `√(eᵘ)` is a root node; reading it as `exp(u/2)` needs
  the relation `exp(u) = exp(u/2)²` between two exponential nodes (a dependent exponential).
* Algebraic offsets (`sin(x + √2) cos x`, refused in 1.6 s): `μ = exp(i√2)` over `ℚ(i, √2)`; the
  deciders of 22a are written for `fI`; a number field parameter is needed.
* Offsets of non-linear arguments (`sin(log 2x) cos(log x)`: `log 2x = log x + log 2`, a
  transcendental offset; `sin(e^{x+1}) cos eˣ`: `e^{x+1} = e · eˣ`, a transcendental factor).
* `x cos(e^{eˣ})` (a primitive `log v` beside `exp(i eᵛ)`: four levels over `ℚ(i)(v)`).
* The arcsine products (`cos(2x − 1) asin(x/2)`, `sin x asin x`, `cos x acos x`): unchanged (16 s
  default, > 20 s `--ref`). Possible route: `x = 2 sin w` turns `cos(2x − 1) asin(x/2) dx` into
  `2 w cos w cos(4 sin w − 1) dw`, a133's class (`tqFor1`, the constant `−i` in the nested
  exponent is harmless) — needs a proved change of variable `x = c sin w` carrying the other
  sines and cosines (an `rtSubK`-type reading for `asin`).

## 23. a140: an arcsine or arccosine of a linear argument — `x = (sin u − q)/p` as a change of variable

The arcsine products of 22e (`cos(2x − 1) asin(x/2)`, `sin x asin x`, `x cos x asin x`, `cos x acos x`)
took 16 s in the default mode and more than 20 s in `--ref`: the trigonometric routes do not read an
arcsine, the arcsine routes (`aDecideG`, UnifiedAsin) need every other node free of `x`.

### 23a. The change of variable (`Mixed/AsinTrigSub.lean`)

For a linear `L = q + p x` (`linOf`, `p ≠ 0`) and its arc node `asin L = atan(L/√(1 − L²))` (as
parsed), put `S = L`, `C = √(1 − L²)` (the node `root 2 (1 − L·L)`, `omL`) and `D = (C/p) d/dx`.
Then `D S = C`, `D C = −S`, `S² + C² = 1`, and `D u = 1` for `u = asin L`. For `acos L` (parsed
`2 atan(√(1 − L²)/(1 + L))`) the variable is `u = −2 atan(C/(1 + L))` (`acosN`): `D u = 1` again, and
`acos L = −u` (the constant `π` of the real functions does not enter the field computation). The
expression is read in `u` by `sgA : UE → TE`: `x ↦ (sin u − q)/p` (`xImg`), the arc node ↦ `u` (or
`−u/2` for the `atan` node of `acos`), `√(1 − L²) ↦ cos u`, every other node to its own reading, and
`tauA` reads back (`x ↦ ...`), the check `tauA (sgA n) = n` on the nodes making the values agree
(`sgA_val`). The integrand times `dx/du = C/p` is a `TE` expression in `u`, `sin u`, `cos u`; with the
derivation `D` on the same differential field (`hasElementaryIntegral_rescale_iff` with the factor
`C/p`, whose inverse exists since `C² = 1 − L²` is a non-zero rational function), every decider
correct for sines and cosines of the variable (`TDOK`) decides the original integral:
`aCoreA_spec`, `aReadA_spec`, `aDecA_ok : TDOK DT → UOK (aDecA DT)`.

### 23b. Sines and cosines of `u` through `T = exp(i u)` (`teExp`)

`TDOK` deciders of UnifiedTrigSub take `S`, `C` abstractly. `teRd` writes `sin u = (T − 1/T)/(2i)`,
`cos u = (T + 1/T)/2`, `T = exp(i u)`, `i = root(−1, 2)` as a `UE` expression, and
`teExp_tdok : UOK D → TDOK (teExp D)` (the field `E(i)` by `AlgebraicClosure` adjoin as in
`runTrigN_spec`; the scoped `Differential (constants M)` instance of `Curves.LT`). With a133's
`tqChain`: `asTq_ok : UOK asTq`. After the change of variable `cos(2x − 1)` becomes
`cos(4 sin u − 1)`, the exponential `exp(i(4 sin u − 1))` of a Laurent polynomial in `T`; `x eˣ` becomes
`(sin u) exp(sin u)`: a133's class (exactly the `tqFor1`/`tqFor2` shapes, one or two exponentials
over `ℚ(i)(T)`).

### 23c. Other square roots of `1 − L²`

sympy writes `d/dx asin(x/3) = 1/(3√(1 − x²/9))` while the parser reads `asin(x/3)` with
`√(1 − (x/3)·(x/3))`; or `√(9 − x²)`. `sqRatio r y` finds `c` with `r = c² (1 − L²)` as quadratics in
`x` (`quadOf`); `rootSgnK` replaces `√r` by `c √(1 − L²)` and by `−c √(1 − L²)` (`repl_core`), decides
both and answers only when they agree (`rootSgnK_ok`; the two realizations cover both values of the
root); `sgnTry`, `asTqS_ok : UOK asTqS`. When the two answers differ (a derivative `f√r + g√(1−L²)`
whose integral depends on the sign) the root is read on its real branch: `asBrFind` (a `BRPlan` of
RealBranch whose `s` is `1 − L²`, checked by `BRPlan.ok`), `asBr_spec` under the printed hypothesis
`RealBranch` (true of the real principal roots, `realBranch_real`).

### 23d. Gating and placement

`a140AsinFirst` is first in `direct`: an arc node of a linear argument, a sine, cosine or
exponential, no quotient in their arguments (`a133NoDiv`), at most one exponential node in the
trigonometric reading (two nodes: `eˣ sin x asin x` did not finish in 25 s), no quotient by an
expression with an exponential node other than a product of nodes and constants (`a140BadInv`:
`tan x asin x` 0.1 s, but `tan x asin x + tan x/√(1 − x²)` 9 s, `cos x asin x/(2 + sin x)` 19 s,
`(tan² x + 1) asin x + ...` more than 25 s). Refusals take 0.1–0.6 s.

### 23e. Results

Before (631fea1, loaded Mac, default mode) and after (default / `--total` / `--ref` / `--nocert`, s):

| input | before (default) | default | `--total` | `--ref` | `--nocert` |
|---|---|---|---|---|---|
| `cos(2*x-1)*asin(x/2)` | ref. 16.0 | N 0.15 | N 0.15 | N 0.03 | N 0.03 |
| `sin(x)*asin(x)` | ref. 16.0 | N 0.15 | N 0.15 | N 0.03 | N 0.03 |
| `x*cos(x)*asin(x)` | ref. 1.2 | N 0.17 | N 0.15 | N 0.03 | N 0.03 |
| `cos(x)*acos(x)` | ref. 16.0 | N 0.17 | N 0.15 | N 0.03 | N 0.03 |
| `exp(x)*asin(x)` | N 0.55 | N 0.15 | N 0.15 | N 0.02 | N 0.02 |
| `-sin(x/3)*asin(x/3)/3 + cos(x/3)/(3*sqrt(1 - x**2/9))` | ref. 3.2 | E 1.7 | E 2.5 | E 0.20 | E 0.20 |
| `asin(x)*acos(x)` (not this route) | E 0.29 | E 0.29 | E 0.29 | E 0.27 | T (> 25) |
| `exp(-sqrt(x))*asin(x)` | ref. 0.95 | ref. 1.1 | ref. 1.6 | ref. 0.49 | ref. 0.04 |
| `exp(x)*sin(x)*asin(x)` (gated off) | ref. 16.0 | ref. 16.0 | ref. 16.0 | T | T |
| `asin(x)/sin(x)` (gated off) | ref. 0.75 | ref. 0.54 | ref. 0.72 | ref. 0.26 | ref. 0.25 |

Survey inputs with an arcsine or arccosine undecided in the default mode (a138, a130 raw): 9 of 48
decided now (7 N, 2 E), among them `sin(x)*acos(x)/(x**2 + 1)`, `sin(x)*asin(x - 2)**2`,
`-sin(-x**2 + x + 1)*asin(x/2)`, `-sinh(2*x + 1)*asin(x)`,
`(-2*sqrt(4 - x**2)*cos(2*x - 2)*asin(x/2) - sin(2*x - 2))/sqrt(4 - x**2)` (RealBranch). 55 new
vectors (35 N checked by a133's `rdecheck2` after `x = (sin u − q)/p`, 20 E derivatives), all
under 2.7 s in every mode. Benchmarks with them (4499 vectors): default 2012.6 s, `--total`
2148.9 s, `--ref` 1017.3 s, `--nocert` 957.9 s, all `wrong 0`, `timeout 0`, no answer changed.

### 23f. What is left

* Two exponential nodes after the reading (`eˣ sin x asin x`, `eˣ cosh(3x + 3) asin(x/3)`): the
  `tqChain` shapes with three exponentials over `ℚ(i)(T)` are slow (> 25 s); a cheaper gate or a
  dedicated shape.
* Quotients by expressions in `T` (`asin x/sin x`, `tan x asin x`): decided by the route, some in
  0.1 s, some in 9–20 s; gated off. A degree bound on the denominators would let the cheap ones in.
* `e^{−√x} asin x`: after `x = sin u`, `√(sin u)` is a radical over `ℚ(i)(T)`, outside `tqChain`.
* Non-linear arguments (`asin(x²)`, `cos(x asin x)`), several arc nodes with different arguments,
  `sin(log x) asin(x/3)` (a logarithm of `sin u`).

## 25. a142: a root of `x` beside a trigonometric function of `log x`; algebraic offsets

Task: two leftovers of §22e. Measured first (main binary 631fea1, `--ref`):
`√x sin(log x)`, `∛x cos(log x)` (`nestXDecideN`), `cos(x + √3)²`, `sin(√2 x) cos x` (`tDecideKKN`),
`exp(x) sin(x + √2)` were already decided; refused were the quotients in `log x` beside a root
(`√x tan(log x)`, `√x/(2 + sin(log x))`, `x^{3/2} cos(log x)/(2 + sin(log x))`, 0.05–0.8 s) and every
product or quotient of two trigonometric functions whose arguments differ by an algebraic
constant (`sin(x + √2) cos x`, `tan(x + √2) tan x`, `sin(x + √2)/(2 + cos x)`,
`cos(x + √2) cos(x − √2)`, 0.8–1.7 s), nested or not (`exp(sin(x + √2)) cos x`).

### 25a. A root of `exp u` is an exponential (`Mixed/TrigRootLog.lean`)

After `u = log x` (`uDecideLGw`, `logSubE`) `√x tan(log x)` has the nodes `i`, `v = exp(i u)`,
`X = exp u` and `R = root(2, X)`. `R` and `X` are dependent, and `R` is itself an exponential:
`Rᵏ = X`, `X′ = X` give `k Rᵏ⁻¹ R′ = Rᵏ`, `R′ = R/k`. The reading `rxSub k` replaces `R` by
`W = exp(u/k)` and `X` by `Wᵏ` (the arguments of the other nodes are not read); `rxOK` checks
`k > 0`, `R` a node, `W` not a node of `e`, and the correspondence of the nodes both ways.
`rx_core`: with `ρ' W = ρ R` (`rxRho`) the new expression is realized (`Realizes`, five clauses;
the exponential clause for `W` from `Derivation.leibniz_pow`), generates the same field
(`X = Wᵏ`), and has the same value (`rxSub_val`). `rxRun_ok : UOK D → UOK (rxRun D k)`.
Then `i`, `v`, `W` are two exponentials with exponents `i u`, `u/k`, independent over `ℚ`:
`uDecide0`, or `expExpK` over `ℚ(i)` with the two orders (`rxDec`, `rxDec_ok`).
`rlDecide = uDecideLGw (twFirst (rxRun rxDec k) (rxKs e))`, **`rlDecide_ok : UOK rlDecide`**.
CLI `a142RootLogText` (last; gate: `root(k, x)` and `log x` among the nodes of `trigNestUE`).

### 25b. Algebraic offsets (`Mixed/TrigShiftAlg.lean`)

a129/a136's decision for `sin(k β + n η)` reads `exp(i(kβ + nη)) = μⁿ τᵏ` and decides over
`ℚ(i)(μ)`; its correctness (`tDecideS_spec`, `usOfN_val`) holds in every differential field with
constants `P`, `Q`, `P² + Q² = 1`, `P` transcendental: the value of `η` is never used. So the
reading only has to find `β`, the constant `h` and the integers `(kⱼ, nⱼ)`: `shiftReadA` takes
arguments `qⱼ(x) + aⱼ + bⱼ√m` (pairs `(aⱼ, bⱼ)`; `pairRatio`, the rational gcd of the ratios),
`tDecideSA` runs `usOfN` and `tDecideS (ueOfPoly β) 1`, **`tDecideSA_spec_val`** (the statement of
`tDecideSN_spec_val` with `shiftReadA`). The hypothesis is `cos h` transcendental for
`h = a + b√m ≠ 0` (`m` a rational non-square, checked): Lindemann–Weierstrass (`e^{ih}` is
transcendental, and `cos h` algebraic would make `e^{ih} = cos h + i sin h` algebraic). The PE side
(`PE.qdPoly`, `PE.qdArg`: polynomials over `ℚ(√m)` as pairs `(P, Q)`, a quotient by a constant
only) is untrusted: a wrong reading would only change which statement the answer is about, and
the reading is printed (`h = a + b*sqrt(m)`).

Nested (`exp(sin(x + √2)) cos x`): `PE.trigNestMuUEA` is a136's `trigNestMuUE` with the offsets in
`ℚ(√m)` and the constant node `US.mu 1` standing for `exp(i h)`: `Realizes` asks of that node only
`μ′ = 0`, `μ ≠ 0`, and `tmDecide_ok : UOKS 1 (tmDecide 1)` its transcendence over `ℚ`, both true of
`exp(i h)`. No new theorem.

CLI `a142ShiftText`, `a142MuText`, last in the chain of `refTextE` (placed first, they took
derivative-shaped sums that cheaper routes decide in 5–10 ms — `tan(x + √2)` products — and spent
2–9 s on them; one timed out).

### 25c. Tables (`--ref` / default, ms; "ref." = outside the class; before: main binary)

| ans | input | before `--ref` | after `--ref` | after default |
|---|---|---|---|---|
| N | `x**(5/2)/cos(log(x))` | ref. 135 | N 246 | N 264 |
| N | `x**(1/4)*tan(log(x))` | ref. 262 | N 345 | N 364 |
| N | `x**(5/2)*tan(log(x))` | ref. 208 | N 298 | N 307 |
| N | `x**(1/3)*tan(2*log(x))` | ref. 87 | N 168 | N 172 |
| N | `x**(5/2)/(sin(log(x)/2) + 2)` | ref. 68 | N 717 | N 757 |
| N | `x**(3/2)/(sin(2*log(x)) + 2)` | ref. 52 | N 671 | N 679 |
| N | `x**(2/3)*sin(log(x))/(cos(log(x)) + 2)` | ref. 230 | N 445 | N 461 |
| N | `x**(3/2)/(sin(log(x)/2) + 2)` | ref. 60 | N 681 | N 707 |
| N | `x**(1/4)*cos(log(x)/2)/(sin(log(x)/2) + 2)` | ref. 145 | N 354 | N 359 |
| N | `x**(3/2)/cos(log(x)/2)` | ref. 59 | N 159 | N 151 |
| E | 10 derivatives `d/dx[x^a R(sin(k log x), cos(k log x))]` | E 6–36 | E 6–37 | E 9–46 |
| E | `sin(x + sqrt(2))*cos(x)` | ref. 1428 | E 1557 | E 1618 |
| E | `sin(2*x)*cos(x + sqrt(3))` | ref. 927 | E 1083 | E 1113 |
| E | `sin(x - sqrt(2))*sin(x + sqrt(2))` | ref. 1713 | E 1600 | E 1608 |
| E | `cos(x)*cos(2*x + sqrt(3))` | ref. 1015 | E 1058 | E 1068 |
| E | `sin(x + 2*sqrt(2))*cos(x - sqrt(2))` | ref. 1725 | E 1610 | E 1622 |
| E | `d/dx[sin(x+sqrt(3))/(3+sin(x))]` | ref. 1090 | E 3786 | E 3776 |
| E | 5 other derivatives (`tan(x+√2) sin x`, `x cos(x+√2) sin x`, …) | E 4–10 | E 4–11 | E 20–32 |
| N | `sin(x + sqrt(2))*cos(x)/x` | ref. 1447 | N 1603 | N 1762 |
| N | `cos(x)*cos(x + sqrt(2))/x` | ref. 1457 | N 1582 | N 1660 |
| N | `sin(2*x)*cos(x + sqrt(3))/x` | ref. 889 | N 1102 | N 1144 |
| N | `exp(x**2)*sin(x + sqrt(2))*cos(x)` | ref. 8 | N 902 | N 913 |
| N | `sin(x)*sin(x + sqrt(2))/(x + 1)` | ref. 1418 | N 1687 | N 1781 |
| N | `exp(x**2)*cos(x)*cos(x + sqrt(3))` | ref. 8 | N 869 | N 903 |
| N | `sin(x + sqrt(2))*cos(x - sqrt(2))/x` | ref. 1402 | N 1610 | N 1697 |
| N | `sin(2*x + sqrt(3))*cos(x)/(x - 1)` | ref. 874 | N 1173 | N 1176 |
| N | `exp(x**2)*sin(x)*sin(x + sqrt(2))/x` | ref. 9 | N 1128 | N 1127 |
| N | `exp(sin(x+sqrt(2)))*cos(x)` | ref. 3 | N 641 | N 638 |
| N | `cos(sin(x+sqrt(3)))*sin(x)` | ref. 4 | N 805 | N 838 |
| N | `sin(cos(x))*cos(x+sqrt(2))` | ref. 4 | N 919 | N 941 |
| N | `exp(cos(x-sqrt(2)))*sin(x+sqrt(2))` | ref. 3 | N 770 | N 739 |
| N | `sin(sin(x+sqrt(2)))*cos(x)` | ref. 3 | N 831 | N 866 |
| N | `exp(sin(x+sqrt(3)))*cos(x-sqrt(3))` | ref. 2 | N 778 | N 739 |
| E | `d/dx[exp(cos(x-sqrt(2)))*sin(x+sqrt(2))]` | ref. 5 | E 1889 | E 1809 |
| E | 4 other nested derivatives | E 3–7 | E 3–6 | E 16–20 |
| E | `d/dx[x*sin(x+sqrt(2))/(2+cos(x))]` (not a vector) | ref. 1454 | E 8653 | E 8906 |

Independent checks (`gen/verify.py`, `gen/rdecheck_mu.py`): E by sympy differentiation of the
stated antiderivative (sympy's own antiderivative for the five products); N in 25a: with
`u = log x` the integrand is `exp((α + 1)u) R(v) du`, `v = exp(i k u)`, and an elementary integral
needs `y ∈ ℚ(i)(u)(v)` with `Dy + (α + 1)y = R` (Risch, exponential case); `R` has a simple pole at a
point `v ≠ 0` (`v² = −1`, or a root of `2 + sin`), where `Dy + c y` has a pole of order one more
than `y`: impossible. N in 25b: the term of character `2i` (`c exp(2ix)/x`, `c ≠ 0`) or the term
`c exp(x²)`, `c = sin(√2)/2 ≠ 0`, has no rational solution of its Risch equation (pole orders);
the nested ones by a136's `rdecheck_mu.py` with `η = √2`, `√3` (`μ` a generic symbol).

### 25d. What is left

* Two independent algebraic offsets (`sin(x + 1) cos(x + √2)`: `μ₁ = exp(i)`, `μ₂ = exp(i√2)`,
  needs `ℚ(i)(μ₁, μ₂)` and their algebraic independence — Lindemann–Weierstrass for `1, √2`
  linearly independent: `e^{i}`, `e^{i√2}` are algebraically independent; a two-parameter
  `RatFuncC`); offsets in two different quadratic fields (`√2` and `√3`).
* A square root of a constant also outside the arguments (`√2 sin(x + √2) cos x`): the node
  `root(2, 2)` is not read by `tDecideS`; needs `ℚ(i, √2)(μ)` (`NFC.NF` of degree 4).
* Roots of `x` of different indices together (`√x ∛x tan(log x)`): `rxSub` takes one index;
  `x^{1/6}` from `√x/∛x` needs the roots of unity relating the choices (a constant factor).
* `x^{3/2}` written `root(2, x³)` (not `x√x`) is not read by `rxKs`.
* The derivative-shaped sums with algebraic offsets cost 2–9 s in `tDecideS` (the quotient
  `sin(x + √2)/(2 + cos x)` part); the plain offsets are fast (§22 of a136 measured the same for
  rational offsets).

### 25e. Benchmarks (final binary, `tests/integrals.txt` + the 73 a142 vectors, 4517 in all)

* default: ok 4517, wrong 0, timeout 0; 2066 s; no status changed vs `baseline.txt`; new vectors
  max 4.68 s.
* `--total`: ok 4517, wrong 0, timeout 0; 2136 s; no change vs `baseline-total.txt`; max 4.05 s.
* `--ref`: ok 4517, wrong 0, timeout 0; 1058 s; no change vs `baseline-ref.txt`; max 3.81 s.
* `--nocert 60`: ok 4517, wrong 0, timeout 0; 1007 s; no change vs `baseline-nocert.txt`, no
  vector of the baseline slower by more than 1 s; max 3.69 s.

## 24. a141: three nesting levels — an exponential of a Laurent polynomial in an exponential

§21b listed `sin(sin(sin x))` as open: in the reading of `a133TrigText` (`v = exp(i x)`,
`D = (i v)⁻¹ d/dx`) the tower is `ℚ(i)(v)(t₁)(t₂)` with `t₁ = exp(i sin x) = exp((v − 1/v)/2)`
(hyperexponential over `ℚ(i)(v)`, `D t₁ = η t₁`, `η = (v² + 1)/(2v²)`, checked by `tqEtaChk`) and
`t₂ = exp(i sin(sin x)) = exp((t₁ − 1/t₁)/2)`: `D t₂ = (G/t₁ᵏ) t₂` with `G/t₁ᵏ` a Laurent polynomial
in `t₁`. `Tower3Spec.expArgHexp` takes polynomial arguments only.

### 24a. The decision at the top level (`Mixed/ExpLaurentRDE.lean`, `Mixed/LaurentArgDecide.lean`)

Hypotheses (`elCerts`, computable): `k ≥ 1`, the coefficient of `t₁⁰` in `G` non-zero (`t₁ ∤ G`),
`deg G > k` (`elCerts_spec`). Then:

* `Differential.transcendental_exp_laurent`, `exp_laurent_no_new_constants`: `u′ = n (G/t₁ᵏ) u`,
  `n ≠ 0`, has only `u = 0` in `K₂ = K₁(t₁)` (the order at `t₁ = 0` and the degree at `∞` of a
  solution would have to balance `−k` and `deg G − k`); `tr3_EL` in the canonical tower.
* `Differential.rde_denominator_laurent`: a solution of `y′ + z (G/t₁ᵏ) y = A/D` (`z ≠ 0`) is
  `Y/(t₁^σ D₁)`, `σ` the order of `D` at `t₁` and `D₁` its part prime to `t₁` (no new poles away
  from `t₁ = 0`: `rde_regularAt_X_laurent`, the normal part as in `RDE/ExponentialDenominator`),
  and `Y` satisfies `t₁ᵏ D₁ Y′ + (z G D₁ − t₁ᵏ(σ η D₁ + D₁′)) Y = A t₁ᵏ D₁`, a polynomial equation
  whose leading term `z G D₁` dominates (`deg G > k`): solved top-down by `GPoly.rdeNCLoop`
  (`GPoly.rdeNCLoop_complete`: when a solution exists the loop's remainder is zero with the fuel
  `(trim Rm).length − ((trim P₀).length − 1)`).
* `Tower.rdeEL` (`rdeEL_sound`, **`rdeEL_complete`**): `some Y` iff the equation is solvable.
* `Tower.integrateEL Hn Hd G k A D`: `D = c t₂ˢ` (`splitX`, `trim = [c]`); `some false` when some
  `y′ + (j − s)(G/t₁ᵏ) y = Aⱼ/c`, `j ≠ s`, has no solution (Liouville: **`CPoly.not_elementary_EL`**,
  the argument of `ExpArgHexpLaurentStrong` with the coefficient `G/t₁ᵏ`), `some true` when all are
  solvable and `Aₛ = 0` (antiderivative `Σ_{j≠s} yⱼ t₂ʲ/t₂ˢ`, `deriv_mono_ts`), `none` otherwise
  (the `t₂⁰` coefficient would need a decision in `K₂`; never needed on the vectors).
  **`integrateEL_decides`** (abstract `ModelHW`), `_val`, `_concrete` (canonical `RatFunc` tower).
* Trees: `elArgChk` (`(tA)′ = G/t₁ᵏ` on the codes of `R(x)(t₁)`, `arg_w₃EL`), `hexpCerts`,
  `decideEL`, **`decideEL_nat`** (`tree3_spec` with `dec := integrateEL` on the compiled pair,
  `exists_towerReal` with `tr2_hexp`, `tr3_EL`).

### 24b. The reading (`Mixed/TrigNest3.lean`)

`tlFor av b₁ b₂ e`: nodes `i`, `exp av` (`av` linear, `α = c` or `c i`), `exp b₁`
(`b₁ = p x + R(v)`, `linXR`), `exp b₂` with `b₂` a tree over `v`, `t₁`, `i` (`toMEvN`); the proposal
`(G, k)` from the derivative code of `b₂` (`tlArg`: denominator `c t₁ᵏ'`, common powers of `t₁`
removed), checked by `elArgChk`, `elCerts`, `hexpCerts`. **`Tower.decideEL_log`**: the decision in
`N = Kc(x, t₁, t₂)` is the decision in `E = N(θ)`, `θ = α x` a logarithm of `v` (as
`decide3_hexpHexp_log`; `D t₂ ∈ N` by `thm_me_ev_mem_deriv`). `tlFor_spec`, `tlDecide` (the three
exponential nodes in all six orders), **`tlDecide_ok`**, `tlChain = tlDecide ∨ twBase tlDecide`,
**`tlChain_ok : UOK tlChain`**.

CLI `a141NestText` (after `a133TrigFirst` in `direct`; gates: `p.trigNested`, no quotient in the
arguments, exactly three exponential nodes in `trigNestUE`, `a133InvExp ≤ 1`). Refusals are those of
the routes after it ("unsupported: trigonometric functions of these arguments: …", < 0.1 s).

### 24c. Measurements (Mac, loaded)

| input | before (631fea1) | after (default / `--ref`) |
|---|---|---|
| `sin(sin(sin x))` | refused (5 ms) | N 0.08 s / 0.06 s |
| `exp(sin(sin x))` | refused | N 0.08 s / 0.07 s |
| `cos(sin(sin x)) cos(sin x) cos x` | E (derivative reading) | E 0.05 s (unchanged route) |
| `x cos(e^{eˣ})` | refused | refused (four levels, see 24d) |
| `sin(log 2x) cos(log x)` | refused | refused (constant `2ⁱ`, see 24d) |
| `sin(e^{x+1}) cos eˣ` | refused | refused (constant `e`, see 24d) |

46 new vectors (`newvectors.txt`): 19 E (12 answered by the derivative reading as before, 7 by
`tlChain`), 27 N (all by `tlChain`), 0.04–0.15 s in all four modes. E checked by sympy
(`simplify(F′ − f) = 0`); N by sympy `risch_integrate` on the real analog (`sin a → (eᵃ − e⁻ᵃ)/2`,
`cos a → (eᵃ + e⁻ᵃ)/2`, the same tower shape over `ℚ(eˣ)`, NonElementaryIntegral in 0.2–40 s).
Refused, not a vector: `exp(sin(sin x)) + sin(sin(sin x))` (four exponentials in the reading).

### 24d. What is left

* `x cos(e^{eˣ})`: in `v = eˣ` the integrand has `x = log v` outside the nodes (a fourth level,
  primitive over `ℚ(v)(t₁)(t₂)`); `exp(exp(exp x))·…` with polynomial arguments is `expArgHexp`
  (already decided). Real Laurent towers (`exp(exp(eˣ + e⁻ˣ) + exp(−eˣ − e⁻ˣ))`) are not routed
  (`tlChain` itself accepts them; only the CLI gate is trigonometric).
* Offsets inside `log`/`exp` arguments: `sin(log 2x) cos(log x)` (E: `x^{2i}` terms) needs the constant
  node `2ⁱ = exp(i log 2)` in place of a136's `μ = exp(i η)`, `η ∈ ℚ` (`UOKS` with the hypothesis
  "2ⁱ transcendental", Gelfond–Schneider); `sin(e^{x+1}) cos eˣ` the constant `e` multiplying `v`
  (hypothesis: `e` transcendental, Hermite). Both need the readings `ratKvG`/`linXRG` over
  `ℚ(i)(μ)` with a node that is not `US.mu η`: a generalization of `TrigNestMu` (≈ 900 lines), not done.
* Integrands with a denominator that is not a monomial in `t₂`, and the `t₂⁰` coefficient when every
  equation is solvable (`integrateEL = none`).
* Four exponentials in the reading (sums mixing `exp(b)` and `exp(i b)`).

## 26. a144: several transcendental constants in trigonometric towers

Task: the leftovers of §22, §24, §25 with constants of more than one kind. Measured first (main
binary fbd921b, `--ref`): `sin(x + 1) cos(x + √2)` and its quotient by `x`, `√2 sin(x + √2) cos x`
were refused after 1.3–1.5 s (a142's reading wants the offsets in `ℚ·h` for one `h`), anything
with `π` was a parse error, `sin(log 2x) cos(log x)`, `cos(log 3x) sin(log x)/x` and
`sin(e^{x+1}) cos eˣ` were refused in 10–20 ms (outside the class: `log 2x` and `e^{x+1}` are new
nodes related to `log x`, `eˣ`).

### 26a. Constants that the decision never sees (`Mixed/TrigShiftFree.lean`)

The deciders of several arguments correct in the sense of `TOK` (`UnifiedTrigDep.lean`: `subTS`,
`tDecideSubL`, `tDecideSubR`, `tDecideSubE`) are proved for *every* family `S_j`, `C_j` with
`S_j′ = A_j′ C_j`, `C_j′ = −A_j′ S_j`, `S_j² + C_j² = 1`, where `A_j` only has to have the
derivative of the j-th argument: no relation between the arguments is assumed, so when they
answer, the answer does not depend on how the constants of the arguments are related.
`tok_spec_args` states this with `A_j′ = b_j′` and adds a nonzero constant factor
(`hasElementaryIntegral_const_mul_iff`); `sfDecide` is the four deciders in turn (`TOK.orElse'`,
`TOK.guard`), **`sfDecide_spec`**. No hypothesis on the constants: `sin(x + 1) cos(x + √2)` is
decided whatever `√2 − 1` is.

The reading (`PE.sfRead`, untrusted, printed): the summands of an argument that are constants and
not rational are dropped and the argument gets `(j + 1)/7` instead (a different rational for each
core, so that two different arguments do not become one, checked: `newCores.eraseDups`), `log(k h)`
(`k ≠ 0, 1` rational, or a monic polynomial factor) is read as `log h` (same derivative), and a
nonzero constant factor that is not rational (`√2`, `π`, `log 2`) is split off. Gate: no sine or
cosine inside an argument, and something to replace — inputs with rational offsets only keep
their routes. `π` is now parsed, as `4 atan(1)` (a constant: `atan(1)′ = 0`); outside this route
the readings treat it like any other constant expression they do not know (refused).

CLI `a144SfText`, first in `direct` (it answers in 20–100 ms, fails in at most ~0.3 s; the 32
vectors of `tests/integrals.txt` that pass its gate — a142's `sin(x + √2) cos x` family — get the
same answers as before, now without the Lindemann–Weierstrass hypothesis).

### 26b. A constant offset inside an exponential (`Mixed/TrigExpMu.lean`)

`sin(e^{x+1}) cos eˣ`: `e^{x+1} = e·eˣ`, and `e` is a transcendental constant (Hermite). The
reading `PE.expMuUE` writes `exp(k β x + n η) = μⁿ vᵏ` with the constant node `μ = US.mu 1`
standing for `exp(η)` (`Realizes` asks of it only `μ′ = 0`, `μ ≠ 0`; `UOKS` its transcendence). a136's
`tmDecide` fails here: its certificate for `hexpHexp` (`hexpHexpIndepAll`) asks the two exponents
`i e v` and `i v` to be independent over the *constants*, and they are not. The right shape is
`v = eˣ` as the variable: `uDecideE0M` (a copy of `uDecideE0G`/`subG_spec` keeping the node `μ` and
its transcendence: `subGM_spec`, **`uDecideE0M_spec : UOKS η D → UOKS η (uDecideE0M η D)`**), then
one or two exponentials of polynomials in `v` over `ℚ(i)(μ)` (`shE`, `shEE`, whose
`expIndZCheck` only asks independence over `ℤ`): `emInner`, **`emDecide_ok : UOKS η (emDecide η)`**.
CLI `a144ExpMuText` (last in the chain of `refTextE`, before a143; `emDecide 1`, then
`tmDecide 1`; certificate "mu = exp(h) transcendental (Hermite–Lindemann)"). 0.7–1.4 s;
refusals 20–70 ms.

### 26c. Two independent constants (`Mixed/TrigMu2.lean`) — proved, not wired

`ℚ(i)(μ₁)(μ₂)` as `RFC.RatFuncC (RFC.RatFuncC (NFC.NF (k² + 1)))` (`R2`), the named hypothesis
**`MuIndep μ₁ μ₂ := Transcendental ℚ μ₁ ∧ Transcendental ℚ⟮μ₁⟯ μ₂`** (for `μⱼ = exp(i hⱼ)`, `hⱼ`
algebraic and linearly independent over `ℚ`: Lindemann–Weierstrass), `UOKS2 η₁ η₂ D` (correct in
every realization with `MuIndep (ρ (US.mu η₁)) (ρ (US.mu η₂))`). `transc_mu2` (μ₂ stays
transcendental over the image of `ℚ(i)(μ₁)`: `ℚ⟮μ₁⟯⟮κ⟯` is algebraic over `ℚ⟮μ₁⟯`, the image lies
in it, `IsAlgebraic.restrictScalars`), `sh_embed2`; **`sh2D_ok`** (one exponential,
`Tower.decideExp` over `R2`), **`tm2Decide_ok`** (a136's two nested readings over `R2`:
`tm2For1_spec`, `tm2For2_spec`). The reading `PE.trigMu2UE` (offsets in the span of two atoms
`1`, `√m`, `√m′`) and the route `a144Mu2Text` are kept in the scratch directory
(`route_mu2.lean`): in the compiled tool every decision over `R2` took 16–27 s
(`sin(x + 1) cos(x + √2)/(2 + cos x)` E 27.5 s, `exp(sin(x + 1)) cos(x + √2)` N 21.6 s,
`x tan(x + 1) cos(x + √2)` N 19.2 s, `--ref`; default mode gives up at 16 s), against 1–3 s for the
same shapes over `ℚ(i)(μ)`, so the route is not in the chain. Every operation in `R2` normalizes
fractions of polynomials whose coefficients are fractions over `ℚ(i)`; a flat representation
(polynomials in `μ₁`, `μ₂` over `ℚ(i)` with one denominator) would be the next step.
`tan(x + 1) tan(x + √2)` (elementary: `tan A tan B = cot(A − B)(tan A − tan B) − 1`) is also
stopped by a136's gate `a133InvExp ≤ 1`.

### 26d. Tables (`--ref` / default, ms; "ref." = outside the class, "unsupp." = default mode's
refusal; before: main binary fbd921b; Mac, loaded)

| ans | input | before `--ref` | after `--ref` | after default |
|---|---|---|---|---|
| N | `sin(x + sqrt(2))*cos(x - sqrt(2))/(x**2 + 1)` | N 1842 | N 33 | N 42 |
| N | `pi*sin(x + log(2))*cos(x + 1)/(x**2 + 1)` | parse err. | N 35 | N 46 |
| N | `sin(x + 1)*sin(x + sqrt(2))/x**2` | ref. 1624 | N 27 | N 41 |
| N | `sin(x + sqrt(2))*cos(x)/x**2` | N 1858 | N 27 | N 42 |
| N | `sin(2*x + log(2))*cos(x - sqrt(2))/(x - 1)` | ref. 9 | N 36 | N 43 |
| N | `cos(x)*cos(x + pi/3)/(x**2 + 1)` | parse err. | N 29 | N 35 |
| N | `sqrt(2)*sin(x - sqrt(2))*cos(x + 1)/(x + 2)` | ref. 1506 | N 34 | N 41 |
| N | `pi*cos(x - sqrt(2))*cos(x + sqrt(2))/(x**2 + 1)` | parse err. | N 32 | N 41 |
| E | `-x*sin(x + sqrt(3))*sin(x + log(2)) + x*cos(x + sqrt(3))*cos(x + log(2)) + sin(x + log(2))*cos(x + sqrt(3))` | ref. 8 | E 48 | E 62 |
| E | `-sin(x + sqrt(2))*cos(x + pi/3) - sin(x + pi/3)*cos(x + sqrt(2))` | parse err. | E 31 | E 47 |
| E | `x*sin(x)*cos(x + sqrt(3)) + x*sin(x + sqrt(3))*cos(x) + sin(x)*sin(x + sqrt(3))` | E 4 | E 4 | E 22 |
| E | `sin(log(2*x))*cos(log(x))` | ref. 16 | E 23 | E 27 |
| E | `sin(log(x))*cos(log(3*x))/x` | ref. 16 | E 23 | E 27 |
| N | `sin(log(2*x))*cos(log(x))/log(x)` | ref. 14 | N 27 | N 37 |
| E | `sin(log(x))*cos(log(x) + sqrt(2))/x` | ref. 18 | E 23 | E 34 |
| N | `sin(log(x) + sqrt(2))*cos(log(x))/(x*log(x))` | ref. 18 | N 30 | N 43 |
| E | `sqrt(2)*cos(log(x))*cos(log(5*x))` | ref. 55 | E 38 | E 53 |
| E | `x*sin(log(x/2))*sin(log(x))` | ref. 61 | E 44 | E 46 |
| E | `cos(log(2*x) + sqrt(3))*cos(log(x))/x**2` | ref. 175 | E 80 | E 102 |
| N | `sin(exp(x) + sqrt(3))*cos(exp(x))` | ref. 11 | N 102 | N 105 |
| E | `exp(x)*sin(exp(x) + sqrt(3))*cos(exp(x))` | ref. 8 | E 95 | E 106 |
| N | `exp(x)*sin(2*exp(x) - sqrt(2))*sin(exp(x))/(exp(x) + 1)` | ref. 11 | N 228 | N 215 |
| E | `exp(x)*sin(exp(x))*cos(exp(x) + pi/3)` | parse err. | E 96 | E 99 |
| N | `sqrt(2)*sin(exp(x) + sqrt(2))*cos(exp(x))` | ref. 8 | N 96 | N 122 |
| N | `sin(exp(x + 1))*cos(exp(x))` | ref. 12 | N 722 | N 738 |
| E | `exp(x)*sin(exp(x + 1))*cos(exp(x))` | ref. 15 | E 959 | E 989 |
| N | `sin(exp(x))*cos(exp(x + 1))` | ref. 13 | N 726 | N 715 |
| E | `exp(x)*sin(exp(x))*cos(exp(x - 1))` | ref. 17 | E 978 | E 1014 |
| E | `exp(2*x)*sin(exp(x))*sin(exp(x + 1))` | ref. 34 | E 1118 | E 1165 |
| E | `exp(x)*sin(exp(x + 1))` | E 35 | E 30 | E 37 |
| N | `exp(x)*cos(exp(x))*cos(exp(x + 2))/(exp(x) + 1)` | ref. 20 | N 1378 | N 1385 |
| E | `sin(x + 1)*sin(x + pi/3)` | parse err. | E 23 | E 27 |
| N | `sin(x + 1)*sin(x + pi/3)/x` | parse err. | N 25 | N 37 |
| E | `sqrt(2)*sin(x + sqrt(2))*cos(x)` | ref. 1426 | E 24 | E 34 |
| N | `sqrt(2)*sin(x + sqrt(2))*cos(x)/x` | ref. 1393 | N 27 | N 42 |
| E | `sin(x + 1)*cos(x + sqrt(2))` | ref. 1461 | E 22 | E 33 |
| N | `sin(x + 1)*cos(x + sqrt(2))/x` | ref. 1445 | N 26 | N 42 |
| N | `x*sin(exp(x + 1))` | N 19 | N 19 | N 19 |
| E | `-sqrt(3)*x*sin(2*x)*sin(x - sqrt(2)) + 2*sqrt(3)*x*cos(2*x)*cos(x - sqrt(2)) + sqrt(3)*sin(2*x)*cos(x - sqrt(2))` | ref. 63 | ref. 42 | unsupp. 46 |
| E | `pi*sin(2*x)*cos(x - sqrt(2)) + 2*pi*sin(x - sqrt(2))*cos(2*x)` | parse err. | ref. 25 | unsupp. 39 |
| E | `-pi*x*sin(x + pi/3)*sin(2*x + sqrt(2)) + 2*pi*x*cos(x + pi/3)*cos(2*x + sqrt(2)) + pi*sin(2*x + sqrt(2))*cos(x + pi/3)` | parse err. | ref. 69 | unsupp. 100 |
| E | `-2*sqrt(3)*x*sin(x + sqrt(2))*sin(x + sqrt(3)) + 2*sqrt(3)*x*cos(x + sqrt(2))*cos(x + sqrt(3)) + sqrt(3)*sin(x + sqrt(2))*sin(x + sqrt(3)) + 2*sqrt(3)*sin(x + sqrt(2))*cos(x + sqrt(3)) - sqrt(3)*cos(x + sqrt(2))*cos(x + sqrt(3))` | ref. 129 | ref. 130 | unsupp. 152 |
| E | `-pi*x*sin(x + 1)*cos(x + sqrt(3)) - pi*x*sin(x + sqrt(3))*cos(x + 1) + pi*cos(x + 1)*cos(x + sqrt(3))` | parse err. | ref. 40 | unsupp. 64 |
| E | `exp(2*x)*cos(exp(x) + sqrt(2))*cos(exp(x))` | ref. 15 | ref. 17 | unsupp. 27 |
| N | `exp(-x)*sin(exp(x - 1))*cos(exp(x))` | ref. 24 | ref. 68 | unsupp. 84 |

The last seven rows are the generated inputs still refused (not vectors): sums whose terms carry a
constant factor (`√3`, `π`) that is not split off (it is a common factor of the sum, not of a
product), `sin 2x` beside `x − √2` (two bases), `e^{2x} cos(eˣ + √2) cos eˣ` and
`e^{−x} sin(e^{x−1}) cos eˣ` (`tDecideSubE`/`emDecide` read `e^{kx}`, `k ≠ 1`, only as powers of the
variable `v` when `v` divides out).

Checks (`gen/rdeexp.py`, sympy): every input is written `∑_w exp(w t) f_w(t)` (`t = x`, `t = log x`
or `t = eˣ`), and is elementary iff every `y′ + w y = f_w`, `w ≠ 0`, has a rational solution (Risch,
the `exp(w t)` with different `w` being independent monomials); the solution is searched with
the poles of `f_w` (order one less) and a degree bound, and a candidate is accepted only after a
numerical check of the equation. E inputs generated as derivatives were also checked by
differentiating the antiderivative. `x sin(e^{x+1})` (N): `t = eˣ`, `∫ log t sin(e t)/t dt`, and
`y = a log t + b` would need `a′ + i e a = 1/t`.

### 26e. What is left

The two-constant route (26c) needs a faster field; π in other routes; common constant factors of
sums; `e^{kx}` with `k ≠ 1` beside `sin(eˣ + c)`; offsets inside `log` that are not of the form
`log(k h)` (`sin(log(x + 1)) cos(log x)` is a different problem).

### 26f. Benchmarks (final binary, `tests/integrals.txt` + the 38 a144 vectors, 4771 in all)

- default: `ok 4771, wrong 0, timeout(20s) 0, no answer/rejected 0`; correct answers 1952.5 s
  (loaded Mac), slowest 7.46 s (`root(2x^6+1, 6)`); 0 answers changed vs `tests/baseline.txt`;
  new vectors at most 1.62 s.
- `--total`: `ok 4771, wrong 0, timeout(20s) 0, no answer/rejected 0, outside the class 0`;
  2053.3 s, slowest 7.73 s; 0 changed vs `baseline-total.txt`; new vectors at most 1.50 s.
- `--ref`: interrupted at 3456 of 4771 vectors when the Mac ran out of memory (another build
  holding 20 lean processes, swap full, 0–1 % free memory): 0 wrong; 2 SLOW at the onset
  (`sqrt(-2*x + log(x) + 1)*exp(x)`, `sqrt(-3*x + log(x) + -2)*exp(x)`: 0.39 s in the baseline,
  41 s for a single run of the first while the Mac was swapping — the machine's state, not the
  routes). To be rerun.
- `--nocert`: not run, for the same reason. To be run.

## 27. a145: two exponentials and quotients after the arcsine substitution; what a fourth level needs

a140's route (§23) took one exponential node beside the arc node, without quotients by an
expression in it. §23 and §24 listed what was left: two exponential nodes (`eˣ sin x asin x`),
quotients (`cos x asin x/(2 + sin x)`, `tan x asin x`), `e^{−√x} asin x`, a fourth level
(`x cos(e^{eˣ})`), and non-linear or mixed arguments (`sin(log x) asin(x/3)`, `cos(x asin x)`).

### 27a. Why `eˣ sin x asin x` was refused: proportional characters

With `x = sin u`, `T = exp(i u)`, `S = (T − 1/T)/(2i)`, the integrand is `u·A + B` with `A`, `B`
in `ℚ(i)(T)(exp(S), exp(i S))` (`eˣ sin x = exp(S)·(exp(iS) − exp(−iS))/(2i)`). The two
exponentials have derivatives `S′ exp(S)` and `i S′ exp(iS)`: the characters are proportional with
the ratio `k = i`. `CPoly.hexpHexpComb` (Computable/HexpHexpIndep2.lean), the certificate that two
hyperexponentials are algebraically independent, only accepted a combined fraction
`η₂ − k η₁` with a non-rational residue, so for `η₂ = i η₁` (the combined fraction is `0`) it
failed, `Tower.certs` failed, and every route refused; the same happened to `exp(sin x) sin(sin x)`.
Its consequence `hexpHexpComb_hom` only needs that no `z/c` with integers `z, c` equals `k`. The
test now also accepts: every candidate of `HasRatRoots.ratRoots (X − k)` differs from `k`
(`ratRoots` returns a superset of the rational roots; for `k = i` over the number field
`ℚ(i)` it gives `[0, 1, −1, …]`, none equal to `i`). The proof gained one case
(`Bool.or_eq_true_iff`, then `ratRoots_spec` at `z/c`). This is the only change to a library file;
it costs a full downstream rebuild (≈ 1 h 40 min on the Mac).

### 27b. Integration by parts in `u` (`Uni.IB`, `Mixed/AsinMore.lean`)

`ibpRed P n e`: if the untrusted proposer `P` gives `(G, R, k)` with `e = u^k A + R`
syntactically split, `dUE G = some dG` and `dG − A` zero in the Laurent normal form over the nodes
(`zeroNF`, `LD.nf`/`clean`, `nf_val`), then `e − (G u^k)′ = R − k G u^{k−1}` (`step_val`), repeated
`n ≤ 4` times. `ibpRed_spec`: the nodes of the result are nodes of `e` and `val e = H′ + val e'`.
`ibpX P D e = D (pad e e')` (`pad` keeps the nodes of `e` with zero coefficients, so the
generation hypothesis carries over); **`ibpX_ok (hD : UOK D) : UOK (ibpX P D)`**. The proposer
`IB.PR.prop` reads `A` as a Laurent polynomial in the exponentials (`PR.nfL`), takes the candidate
monomials (each exponential monomial with constant logarithmic derivative, shifts −2…2, residues
of roots of constants) and solves the linear system over `ℚ(i)` (`PR.gaussSolve`).

### 27c. Quotients: the exponential at the bottom (`Uni.TQP`)

a133's `tqFor1` decides `ℚ(i)(v)(θ)(exp b)` (shape `hexpPrim`, `θ = log v` in the middle). With
a quotient by `2 + sin x` (after the substitution: by a polynomial in `exp(iS)`) that order is slow
(more than 5 min interpreted on the four quotient targets). `tqFor1P` swaps the two levels
(`swap12`): `ℚ(i)(v)(exp b)(θ)`, shape `primHexp Hn Hd μ wInvX uX` (`t₂ = log v`,
`t₂′ = 1/v`). **`Tower.decide3_primHexpX_spec`** (`HasElementaryIntegral ↔ decide3 … = true`
under `certs`), **`tqFor1P_spec`**, **`tqDecideP_ok : UOK tqDecideP`** (two exponential nodes,
either order). Interpreted: `tan x asin x` 0.8 s, `cos x asin x/(2 + sin x)` 1.5 s.

### 27d. The decider and the route

`AT.asMoreD e = (TQP.tqDecideP e).orElse (fun _ ↦ IB.ibpX IB.PR.prop tqChain e)`,
`AT.asMore = sgnTry (asTrig asMoreD)` (a140's reading, both signs of `√(1 − L²)`):
**`asMore_ok : UOK asMore`**. CLI: `a145AsinText`, tried when `a140AsinFirst` refuses
(`a145AsinFirst`, replacing `a140AsinFirst` at the head of `direct`). Gates (fail fast): an arc node
(`findArc`), arguments without quotients, at most two exponential nodes in the read expression;
with at most one, only when a140 refused for a quotient (`a140BadInv`); no quotient by an
expression with both a radical of `x` and an exponential (`a145MixInv`: `1/(√(1 − x²)(2 + sin x))`
beside `asin x/(2 + sin x)²` took 4–10 s); fewer than eight quotients by expressions with an
exponential, counted with multiplicity (`a145InvC`: `(tan²x + 1) asin x + tan x/√(1 − x²)` has 9
and took over 20 s in `tqDecideP`; it stays with `trxU`, 2.5 s); no quotient by a square of an
expression with an exponential beside a quotient by a radical of `x` (`a145SqInv`, `a145RootInv`:
the derivatives `(asin x/cos x)′`, `(asin x/(2 + sin x))′` written with separate quotients took
4 s and 9 s in `tqDecideP`, `(asin(x/2)/(cos x + 3))′` over 20 s; `trxU` decides the first two in
2.3 s). Refusals cost under 1 s (the gates are syntactic; `asMore` itself refuses in under 30 ms
when the reading has more than two exponentials).

### 27e. Measurements (`rtb --ref`, compiled; before = the same binary without the route)

| input | before | after |
|---|---|---|
| `exp(x)*sin(x)*asin(3*x)` | ? (>20 s) | N 0.17 s |
| `exp(x)*sin(x)*asin(2*x - 1)` | ? (>20 s) | N 0.18 s |
| `exp(x)*cos(x)*asin(x/2 + 1/2)` | ? (>20 s) | N 0.16 s |
| `exp(x)*cos(x)*asin(x)` | ? (>20 s) | N 0.18 s |
| `exp(2*x)*cos(x)*asin(2*x - 1)` | ? (>20 s) | N 0.16 s |
| `exp(2*x)*cos(x)*asin(x)` | ? (>20 s) | N 0.16 s |
| `exp(-x)*sin(2*x)*asin(x - 2)` | ? (>20 s) | N 0.17 s |
| `exp(-x)*sin(2*x)*asin(x/3)` | ? (>20 s) | N 0.17 s |
| `cos(x)*sinh(x)*asin(x - 2)` | ? (>20 s) | N 0.62 s |
| `cos(x)*sinh(x)*asin(3*x)` | ? (>20 s) | N 0.62 s |
| `x*exp(x)*sin(x)*asin(2*x - 1)` | ? 2.68 s | N 0.48 s |
| `x*exp(x)*sin(x)*asin(x/2 + 1/2)` | ? 3.04 s | N 0.47 s |
| `exp(x/2)*cos(x)*asin(x/2 + 1/2)` | ? (>20 s) | N 0.16 s |
| `exp(x/2)*cos(x)*asin(x/3)` | ? (>20 s) | N 0.17 s |
| `exp(x)*sin(x)*cos(x)*asin(x)` | ? (>20 s) | N 0.30 s |
| `exp(x)*sin(x)*cos(x)*asin(x/3)` | ? (>20 s) | N 0.32 s |
| `sin(2*x - 1)*cosh(x)*asin(3*x)` | ? (>20 s) | N 0.66 s |
| `sin(2*x - 1)*cosh(x)*asin(x/2)` | ? (>20 s) | N 0.66 s |
| `exp(x)*sin(x + 1)*asin(x)` | ? (>20 s) | N 0.17 s |
| `exp(x)*sin(x + 1)*asin(x/2 + 1/2)` | ? (>20 s) | N 0.17 s |
| `exp(3*x)*sin(x)**2*asin(x/3)` | ? (>20 s) | N 0.32 s |
| `exp(3*x)*sin(x)**2*asin(x - 2)` | ? (>20 s) | N 0.33 s |
| `exp(x)*sin(x)*acos(x)` | ? (>20 s) | N 0.17 s |
| `exp(x)*cos(x)*acos(x/2)` | ? (>20 s) | N 0.17 s |
| `cos(x)*asin(x)/(2+sin(x))` | ? 0.30 s | N 0.28 s |
| `cos(x)*asin(x/3)/(2+sin(x))` | ? 0.42 s | N 0.29 s |
| `tan(x)*asin(x)` | ? 0.29 s | N 0.18 s |
| `asin(2*x-1)*tan(x)` | ? 0.42 s | N 0.17 s |
| `tan(x)*acos(x)` | ? 0.40 s | N 0.17 s |
| `asin(x)/sin(x)` | ? 0.25 s | N 0.12 s |
| `asin(x)/cos(x)` | ? 0.24 s | N 0.12 s |
| `asin(x)/(sin(x)*cos(x))` | ? 0.27 s | N 0.20 s |
| `asin(x)/(2+sin(x))` | ? 0.25 s | N 0.20 s |
| `asin(x/2)/(3+cos(x))` | ? 0.33 s | N 0.18 s |
| `sin(x)*asin(x/2)/(3+cos(x))` | ? 0.42 s | N 0.28 s |
| `x*asin(x)/(2+cos(x))` | ? 0.26 s | N 0.21 s |
| `asin(x)/(1+exp(x))` | N 0.89 s | N 0.10 s |
| `exp(x)*asin(x)/(1+exp(x))` | N 0.92 s | N 0.10 s |
| `cos(x)*asin(x)/(sin(x)+2) + 1/sqrt(1-x**2)` | ? 0.47 s | N 0.96 s |
| `tan(x)*asin(x) + tan(x)/sqrt(1-x**2)` | ? 0.48 s | N 1.42 s |
| `(tan(x)**2+1)*asin(x)` | ? 0.48 s | N 0.76 s |
| `asin(x)*tan(x)**2` | ? 0.39 s | N 0.80 s |
| `exp(x+1)*sin(x)*asin(x)` | ? (>20 s) | N 0.17 s |
| `exp(x)*sin(x)*asin(x)` | ? (>20 s) | N 0.17 s |
| `sin(x)*asin(x)/cos(x)**2 + 1/cos(x)/sqrt(1-x**2)` | — | E 2.31 s (trxU, after the last gate) |
| `-cos(x)*asin(x)/(sin(x)+2)**2 + 1/(sin(x)+2)/sqrt(1-x**2)` | — | E 2.27 s (trxU, after the last gate) |
| `sin(x)*asin(x/2)/(cos(x)+3)**2 + 1/(cos(x)+3)/(2*sqrt(1-x**2/4))` | — | ? 3.17 s (refused by the gate; other routes) |
| `(tan(x)**2+1)*asin(x) + tan(x)/sqrt(1-x**2)` | — | E 2.52 s |
| `cos(x)*asin(x)/(2+sin(x)) + 1/(2+sin(x))` | — | N 1.00 s |
| `exp(x)*sin(x)*asin(x) + exp(x)*cos(x)*asin(x) + exp(x)*sin(x)/sqrt(1-x**2)` | — | E 0.74 s |
| `exp(x)*cosh(3*x+3)*asin(x/3)` | ? (>20 s) | ? (>20 s) |
| `exp(-sqrt(x))*asin(x)` | ? 0.63 s | ? 0.56 s |
| `x*cos(exp(exp(x)))` | ? 0.03 s | ? 0.03 s |
| `log(x)*sin(exp(exp(x)))` | ? 0.04 s | ? 0.04 s |

Before: the same binary with the original `CLI/Parse.lean` (a145's certificate change included;
main's binary was not run). "?" = no answer; times from `rtb --ref --time`. The 44 N inputs of the
first two blocks are the new vectors (all ≤ 1.5 s). The E inputs are still decided by `trxH`/`trxU`
(the integration by parts proposes `G` only for Laurent `A`, see 27f).


### 27f. What is left, and what each needs

* `eˣ cosh(3x + 3) asin(x/3)`: `exp(4S + 3)` and `exp(−2S − 3)` have rational ratio `−1/2`
  of characters, so they are dependent up to the constant `e³`; the new rationality test rightly
  refuses the pair. Deciding it needs the generator `exp(2S)` and the constant `e³` as a constant
  node of the field (`toMEθ` has no atom for it), or a proof that dropping constant offsets of
  exponentials keeps the answer. (`eˣ cosh(3x) asin(x/3)` is decided by a140.) Medium.
* `e^{−√x} asin x`: with `x = sin u`, `√x = √(sin u)` and `y² = (T² − 1)/(2iT)·T²…`, a genus-1
  curve `y² = T(T² − 1)/(2i)` over `ℚ(i)(T)`: an exponential over an elliptic function field plus
  the primitive `u`. Not cheap.
* A fourth level, `x cos(e^{eˣ})`, `log x sin(e^{eˣ})`: `∫ x cos(e^{eˣ})` is `x·A − ∫ A` only
  if `A = ∫ cos(e^{eˣ})` were elementary (it is not), so integration by parts does not apply; it
  needs Liouville's theorem for a primitive coefficient over the hexp tower (`decideEL` with a
  polynomial in `x` of degree ≥ 1 beside the top exponential: the Risch equations
  `y′ + f y = x g` over `ℚ(i)(e^x)(e^{eˣ})`). a141's `tlChain` already refuses these inputs at the
  reading (`exp` of a non-Laurent argument after three levels). Real Laurent towers
  (`exp(exp(eˣ + e^{−x}))`, `cosh(exp(eˣ + e^{−x}))`) are read by `trigNestUE`, but `tlChain`
  returns `none` on them (tested: all `none` in under 10 ms), so a CLI route would decide nothing
  yet: `tlFor` takes only the nodes `[i, exp a, exp b₁, exp b₂]` (`nodesIn`), the trigonometric
  towers of a141 with the node `i`; a real tower needs its own reading without `i`. Not done.
* `sin(log x) asin(x/3)`: the reading gives the hexp `(3 sin u)^{i}` (`exp(i log(3 sin u))`),
  with non-rational residues, and `θ`: shape `primHexp` again, but it needs a reader for
  `exp(c·log R(T))` and the subfield argument for the dropped `log` node. Medium.
* `cos(x asin x)`: `exp(i θ S)`, an exponential of a primitive times an element of `ℚ(i)(T)`:
  shape `expArgPrim` over `ℚ(i)(T)`; it needs a reader and a spec like `tqFor1` (UnifiedAsinN's
  `runAPQ` is over `ℚ` only). Medium.
* E answers: the integration by parts finds `G` only when `A` is a Laurent polynomial in the
  exponentials (`PR.nfL`); the derivatives of `h asin L` carry `1/√(1 − L²)` = `1/cos u` and are
  left to `trxH`/`trxU` (decided there, 1.3–3.2 s).

## 28. a149: the arcsine products left by a145; printed antiderivatives after the substitution

a145 (§27) listed what its route left: dependent exponentials with a constant offset
(`eˣ cosh(3x + 3) asin(x/3)`), an exponential of a logarithm (`sin(log x) asin(x/3)`), an argument
that contains the arcsine (`cos(x asin x)`), *elementary* answers without an antiderivative for the
derivatives of `G asin L`, and `e^{−√x} asin x`. New modules (all in `Mixed/`): `AsinDep.lean`,
`AsinArgPrim.lean`, `AsinLogHexp.lean`, `AsinMore2.lean`; route `a149AsinFirst` in `CLI/Parse.lean`
(in the chain in place of `a145AsinFirst`, which it calls).

### 28a. Constant offsets: an integer scaling solver (`Uni.ADK.affK`, `AsinDep.lean`)

`exp(3x + 3) = κ (eˣ)³` with the constant node `κ = e³` (a146's `affSplitRun`); the integrand is
`(κ e⁴ˣ + κ⁻¹ e⁻²ˣ)/2 · asin(x/3)`. a146's `ConstFactor.cfRun` rescales `v = eˣ` by a monomial in
roots of the constants so that the terms carry one constant factor, but its solver `cfSolve` only
solved constraints in which the unknown has coefficient `±1`; here it is `6`. `cfStepK` solves
`k m = r` when `k` divides `r` (untrusted; `cfRun` checks the plan). `affK D` is a146's
`affExpDecideG` with that solver; **`affK_ok : UOK D → UOK (affK D)`**. `AT.asDep = affK asMore2`.
Before: no answer in 30 s; after: N in 0.2 s.

### 28b. An argument that contains the arcsine: `expArgPrim` over `ℚ(i)(T)` (`Uni.AVP`)

`cos(x asin x)`: with `x = sin u`, `T = exp(i u)`, `θ = i u` (`D θ = 1/T` for `D = (iT)⁻¹ d/du`)
the node is `exp(S θ)`, `S = (T − 1/T)/(2i)`, an exponential of a polynomial in the logarithm `θ`
over `ℚ(i)(T)`: the shape `expArgPrim` of `Tower.decide3` that a133 used over `ℚ(i)(x)`
(`apFor`). `toMEv` reads the argument over the atoms `v, θ, i`; **`apvFor_spec`** (the copy of
`tqFor1_spec` with `decide3_expArgPrim_code` and the derivation rescaled by `(αV)⁻¹`),
**`apvDecide_ok`**. Before: no answer in 120 s; after: N in 30–55 ms.

### 28c. A logarithm outside the field of the decision (`Uni.ALH`, `AsinLogHexp.lean`)

`sin(log x) asin(x/3)`: after the reading (`x = 3 sin u`) the nodes are `i`, `T`,
`ℓ = log(3S)` and `H = exp(i ℓ)`, with `ℓ` only inside `H`. `H` is hyperexponential over `ℚ(i)(T)`
(`D H = i (DR/R) H`); with `θ` on top the field of `T, H, θ` is a145's shape `primHexp`.
The whole field adds `ℓ`, a logarithm of an element of `ℚ(i)(T)`: an elementary extension, so
`∫ f` is elementary over one iff over the other (`hasElementaryIntegral_elementary_iff`, the
argument of `decide3_hexpHexp_log`). **`Tower.decide3_primHexpX_ext`** (shape `primHexp` in
every field generated by `x, t₁, t₂` and one `ℓ` with `ℓ′ = u′/u`), **`lhFor_spec`**,
**`lhDecide_ok`**. Before: no answer in 30 s; after: N in 0.1–0.3 s.

### 28d. Quotients by `cos u` cancelled before the integration by parts (`ADK.ibpC`)

The derivative of `eˣ sin x asin x` reads as `cos u · (u A + B/cos u)` (the `1/√(1 − x²)` is
`1/cos u`); a145's integration by parts reads its integrand in the Laurent normal form and failed
on the quotient. `simpC` (untrusted) expands with the inverted subterms atomic, cancels
`f · f⁻¹`, expands again (skipped above 400 terms); `relCancelRun` checks the rewriting
(`REL.zeroNF`). **`ibpC_ok`**. `AT.asMore2D = asMoreD ∨ apvDecide ∨ lhDecide ∨ ibpC (ibpX …)`;
**`asMore2_ok`**; `asNew` (the three new deciders only, since the route tries a145's first),
**`asNew_ok`**; **`asDep_ok`**.

### 28d′. The gate (`a149Gate`, `CLI/Parse.lean`)

`a149AsinFirst = a149AntiText, then a145AsinFirst, then a149AsinText`, in the chain in place of
`a145AsinFirst`. Both a149 routes require exactly one arc node, with a linear argument
(`findArc`), and no arc node at the top of an inverted expression (`a149ArcInv`; an arc node inside
an exponential, `1/exp(i x asin x)`, is allowed). Without the gate the first benchmark run lost
up to 15 s on `exp(2x + 3)/asin x + …` and `(… + 2 exp(4x + 2)/asin(x/2) − …)`, decided in
under 1 s by `spxB` and `uDecideSG` later in the chain; `a149AsinText` also keeps a145's tests of
the quotients (`a149MixInv`: a145's `a145MixInv` without the quotients by a monomial in
exponentials) and at most three exponentials.

### 28e. Printed antiderivatives (`Uni.AA`, `AsinMore2.lean`)

`antiProp` (untrusted): a140's reading in `u`, `simpC`, the steps `(G, k)` of a145's proposer
`IB.PR.prop` until the rest is zero in the Laurent normal form, `H = Σ G uᵏ`, read back in `x`
(`rdBack`: `u ↦ asin L` as `arcU`, `T ↦ √(1 − L²) + i L`, other nodes by `tauA ∘ bkT`). If
another square root `n = c √(1 − L²)` occurs, the proposal is also made after `n ↦ ±c √(1 − L²)`
and written back. `asAnti` checks each proposal `F` in `x` with a146's `RTX.rtQG`:
**`asAnti_eq`**: `val e = (q · val F)′` in every differential field realizing the nodes of `e`;
**`asAntiD_ok`** (*elementary* only). Route `a149AntiText`, first in `a149AsinFirst`. The 14 new
E vectors were all decided before (trxH 0.7–1.7 s, asTqS 0.04–0.16 s), without an antiderivative;
now 4–90 ms with the antiderivative printed and certified. The printed form is in `exp(i x)`
(e.g. `(1/2 exp(i x) + 1/2/exp(i x)) atan(x/√(1 − x²))`, i.e. `cos x asin x`, for `−sin x asin x + cos x/√(1 − x²)`): the readback of
`sin`/`cos` is not done (cosmetic; it would need its own check).

Limits: with `L = x/p`, `p ≠ ±1` (`eˣ sin x asin(x/3)` and its derivative), `eˣ` reads as
`exp(p sin u)`, which is not a polynomial exponential in `u`: the proposer finds no step; those
derivatives stay with trxH/asBr (decision only) or give no answer within the 30 s used here
(`(e⁻ˣ cos x asin(x/2))′`: 2.7 s, refused). Derivatives of quotients (`(asin x/cos x)′`, `(asin x/(2 + sin x))′`, `(tan x asin x)′`) are
not proposed (the proposer's `G` is a Laurent polynomial in the exponentials); they stay E without
an antiderivative by trxU (2.4–2.7 s). Also `G` mixing `eˣ cos x` with `sin x`
(`(eˣ cos x + sin x) asin(x/2)` derivative) is refused.

### 28f. `e^{−√x} asin x`: what is missing

Still "outside the class of uDecide" (0.8 s). The answer is N; argument: with `θ = asin x` on
top of `K = ℚ(x, √x, √(1 − x²), e^{−√x})`, `∫ θ a` (`a = e^{−√x}`) is elementary iff
`∫ a = F ∈ K` (here `F = −2e^{−√x}(√x + 1)`) and `∫ F θ′` is elementary over `K`, i.e.
`∫ e^{−√x}(√x + 1)/√(1 − x²) dx`. With `v = √x`, `w = √(1 − v⁴)` (genus 1) this is
`∫ e^{−v} 2v(v + 1)/w dv`; the Risch equation `y′ − y = 2v(v + 1)/w` over `ℚ(v, w)` has
`y = A w` with `A ∈ ℚ(v)` (the derivation keeps the decomposition `ℚ(v) ⊕ w ℚ(v)`):
`A′ + (w′/w − 1) A = 2v(v + 1)/(1 − v⁴)`; `w′/w` has residue `1/2` at the four roots of `v⁴ = 1`,
so `A` has no pole there (a pole of order `n` has leading coefficient `n + 1/2 ≠ 0`) nor elsewhere,
hence `A` is a polynomial, `A → 0` at `∞`, `A = 0`, a contradiction. What the tool lacks:

1. a reading: a140's substitution `x = sin u` makes `√x = √(S)` algebraic of genus 1 over
   `ℚ(i)(T)` (`(T y)² = T(T² − 1)/(2i)`), and `decide3` only takes rational base fields
   (`CPoly` over `ℚ(i)(T)`); so the route should stay in `x` and integrate by parts in `θ = asin x`
   (a primitive on top over `K`);
2. a decider for a hyperexponential over an algebraic function field whose derivation keeps the
   isotypic decomposition by the radical (`y = A w`, the Risch equation over `ℚ(v)` after
   `v = √x`): the KX/KR deciders treat a radical over an exponential (`θⁿ = f(eˣ)`), not an
   exponential over a radical; `Uni` has `uDecide` for exponentials over the curve of one
   radical, but not over the composite of `√x` and `√(1 − x²)`;
3. the reduction for `θ` on top (Liouville: `∫ θ a` elementary iff `∫ a ∈ K + ℚ θ` and the rest
   elementary) with `K` that composite field.

### 28g. Measurements (compiled, `rtb --ref --time`, the Mac at load 8–14)

| integrand | main (133e4b9) | a149 |
|---|---|---|
| `exp(x)*cosh(3*x+3)*asin(x/3)` | none in 30 s | N 0.2 s (asDep) |
| `sin(log(x))*asin(x/3)` | none in 30 s | N 0.1 s (asNew) |
| `cos(x*asin(x))` | none in 120 s | N 0.03 s (asNew) |
| `(eˣ sin x asin x)′` | E 0.97 s (trxH), no antiderivative | E 0.04 s, antiderivative (asAnti_eq) |
| `(sin x asin x)′ = cos x asin x + sin x/√(1 − x²)` | E 0.1 s (asTqS) | E 0.016 s, antiderivative |
| `e^{−√x} asin x` | outside the class, 0.73 s | unchanged, 0.6 s |
| `(asin x/cos x)′`, `(tan x asin x)′` | E 2.9–4.1 s (trxU) | unchanged route, 2.4–2.7 s (load) |
| 26 new N vectors | 25 no answer in 30 s, 1 N (daDecide 1.1 s) | all N, 25–237 ms |
| 14 new E vectors | E (trxH/asTqS 0.04–1.7 s), no antiderivative | E 4–90 ms with antiderivative |

Benchmark (four modes, the 4890 old + 40 new vectors): default, `--total`, `--ref` (20 s) and
`--nocert` (60 s) all 4930 ok, 0 wrong, 0 timeouts; no old answer changed; new vectors at most
1.7 s (default), 2.2 s (`--total`), 0.34 s (`--ref`), 0.31 s (`--nocert`). In `--ref` the
complete certified answers rose from 2744 to 2796 (40 new and 12 old E answers that now carry the
antiderivative).

<!-- continues notes/tangent-level-design.md (after §28g, a149) -->

### 29. Sign-tracked products of radicals and readings of inverse functions (a155)

This section covers survey152 §6 items 3 and 4.

**29a. `√(u − 1) √(u + 1)` (sympy's `acosh′`), `Mixed/ProdBranch.lean`.** In `Realizes` the
product `w = √(u − 1) √(u + 1)` is *a* square root of `u² − 1`. The node `√(u² − 1)` of the
parser's `acosh u = log(u + √(u² − 1))` is another one, and the two may be opposite. The
answer depends on that sign: `eˣ acosh(2x + 3) + 2eˣ/(√(2x + 2) √(2x + 4))` is E, and the same
with `−2eˣ` is N. Before this change the reading was refused in all modes, either by `simpRad`'s
numeric guard ("the reading of the radicals (simpRad) does not have the values of the input")
or as "outside the class".

The named hypothesis is `ProdBranch x ρ pl : ρ(√a) ρ(√b) = σ r √c`. The branch plan `pl.br` is
a `BRPlan` of the node `root(2, a·b)` with `s = c`, so `RealBranch`'s checks are reused unchanged
(`realOK`: `a b = r² c` as rational functions of one subterm `t`, and the sign certificate of
`c > 0 → σ r ≥ 0`). `prodBranch_real` is `Real.mul_rpow` followed by `realBranch_real` on the
plan: it holds for the real principal roots wherever `a, b, c ≥ 0` and the plan's rational
functions are defined. `pbRun_spec` works as follows:

1. `ê = e + 0·√b + 0·√a` has the nodes and the value of `e`.
2. `repl P T ê` replaces every product `P = √a · √b` (in this order, also inside the arguments
   of nodes) by the term `T`. It passes `replOK`, so `repl_core` gives `Realizes` and `Gen` for
   `base + 0·√b + 0·√a` with the read-back values.
3. `zsum_spec` (`UnifiedTrigSub`) removes the two zero terms: the decision of `D` on `base` in
   its own field is the decision in the field extended by `√a` and then `√b`, both roots of
   elements of the field before them.

No `≠ 0` hypothesis and no new node are needed. `PBPlan.ok` also checks `domOK`: one point of
the range of `t` where `a, b, c > 0` (the plan searches the cuts, their midpoints and small
halves). The theorems do not need this check. It only excludes inputs with an empty real domain,
where the reading would mean nothing.

The candidates (`pbCands`) reuse `brCands` on `root(2, a b) + e`, keeping the plans of that node
whose `s` is another square root of `e`.

`nodeRun_spec` is the one-node version of the same argument, with `repl_core` alone. Its
instance `expInvRun_spec` (hypothesis `ExpInv`: `exp(−b) = 1/exp(b)`, `expInv_real`) is used
for `tanh(atan x)`.

**29b. The CLI (`CLI/Parse.lean`).**

* `a155Late` runs after `refTextP` in `refText` (all modes consult it) and only when the chain
  gives no decision. It tries `a155ProdText` (the product reading), `a155ExpInvText`
  (`exp(−b) → 1/exp(b)` for a non-polynomial `b` whose `exp b` is a node) and `a155RadText`
  (`root(n, cⁿ a) = c root(n, a)` for rational radicands, `c > 0`, also beside sines). Each
  decides the read expression by `refTextP` and appends a bracketed line that names the
  hypothesis.
* In `integratePE` (default mode), the `simpRad` guard refusal first tries `a155ProdPE`, the
  same reading on the parsed expression, and then integrates the read expression.
* `a155ProdSmall` is a size gate on both product routes. It requires that the radicands be
  polynomials in `t` whose degrees add up to at most 3. Without it,
  `(2x + √(x² + 1)√(x² + 3) acosh(x² + 2)) eˣ/(√(x² + 1)√(x² + 3))` went from "outside" in 0.3 s
  to more than 25 s (a genus-1 curve under an exponential). With the gate it is refused in
  1.7 s.
* `PE.a155Assoc` makes `(u·√a)·√b` adjacent: sympy writes `2*sqrt(x/2 - 1)*sqrt(x/2 + 1)`,
  which parses left-associated.
* The parser reads `asech z` and `acsch z` with `1/z = exp(−a)` when `z = exp a` (`invArg`).
  `acsch(eˣ)` then has the one node `exp(−x)` and is decided like `asinh(e⁻ˣ)`.

**29c. Why not `x = tan t`, `x = sinh t`.** The task proposed a change of variable for
`tanh(atan x)` and `cos(asinh u)`. It was not needed for these inputs:

* `tanh(atan x)` is `(E − 1)/(E + 1)` with `E = exp(2 atan x)`, a hyperexponential over `ℚ(x)`.
  The tower routes refused it only because the parser's `tanh` has the two nodes `exp(atan x)`
  and `exp(−atan x)` (`depRun` relates only positive multiples). After `ExpInv`, `hexpDecide`
  decides it (N, Rothstein–Trager: the residue `1 + x²` is not constant).
* `cos(asinh(x/3))`, `tanh(asinh x)`, `sin(asinh(2x + 1))`, `x cos(asinh x)` were already
  decided on main (`trxU`, the conic substitution).
* The inputs that remained, `(tan(asinh(x/3))² + 1)/(3√(x²/9 + 1))` (A0487) and
  `cos(x) asinh(x/2) + sin(x)/√(x² + 4)`, failed only because the two forms of one radical
  were different nodes (29b, `a155RadText`).

A real `x = sinh t` reading (`AsinTrigSub`'s model with `D S = C`, `D C = S`, `C² − S² = 1`) is
left for inputs such as `tan(asinh x)`, `exp(asinh x) cos(asinh x)` and `cos(atan x)` (refused
on main and here).

**29d. Measured (Mac mini, load 11–16, `rtb --ref`).**

| input | main 0451edf | a155 |
|---|---|---|
| `exp(x) + acosh(2x)/(x²+1) + 2atan(x)/(√(2x−1)√(2x+1))` (f017) | outside 1.2 s | E 1.4–2.0 s |
| `eˣ acosh(2x+3) + 2eˣ/(√(2x+2)√(2x+4))` (f255) | outside 0.3 s | E 1.5–2.3 s |
| `x eˣ/(√(eˣ+2)√eˣ) + acosh(eˣ+1)` (f248) | outside 0.4 s | E 0.3–0.5 s |
| `tanh(atan x)`, `x tanh(atan x)` (f372, f352) | outside 0.2 s | N 0.2 s |
| `x acsch(eˣ)`, `acsch(eˣ)/x`, `x asech(e⁻ˣ)` (f515, f520, f531) | outside 0.1 s | N 0.8–2.3 s |
| `(tan(asinh(x/3))²+1)/(3√(x²/9+1))` (A0487) | outside 3.6 s | E 6.0–6.5 s (load) |

The scan: 68 inputs of a152's fresh and progress lists that contain `acosh`, `acsch`, `asech`,
`tanh(atan …)`, `asinh(x/c)` or a product of square roots (`work/scan.txt`, `rtb --ref`,
25 s). On main 3 are decided, 55 are outside and 10 time out. Here 22 are decided (12 E, 10 N),
35 are outside and 11 time out. The 19 newly decided are `f017`, `f032`, `f248`, `f254`,
`f255`, `f352`, `f372`, `f515`, `f520`, `f531`, `A0454`, `A0487`, `A0507`, `A1198`, `Aa034`,
`Ap12`, `Ff0432`, `Ff0474`, `Ff1150`. No answer changed. One input went from outside to a
timeout, `A0517`: main refuses it in 2.2 s, and now it takes more than 25 s. Its radicals
`√(x²/4 + 1)` and `√(x² + 4)` are unified, and the chain then runs past the limit on the
unified form.

**29e. Not done.**

* The trigonometric inputs of the acosh cluster (`f022`, `f034`: `sin x acosh(x + 2)` beside the
  product) stay unsupported. Even with the radicals merged by hand, "trigonometric functions
  with these logarithms" is the refusal: the log of an algebraic function beside sines is
  survey item 5.
* `f025` and `f252` read correctly but time out. `f252` has the radical `√(x⁴ + 4x² + 3)`, a
  genus-1 curve, under an exponential (more than 60 s with the radicals merged by hand). The
  size gate now refuses it at once. `f025` has two radicals `√(x² + 1)` and `√(x² + 4x + 3)` with
  a logarithm.
* One input became slower without changing its answer. In
  `(3√(1 − x²)√(4 − x²)(asin(x/2) + asin x) cos(3x + 2) + …)` the radicals are now unified, but
  the chain still finds it outside the class, after 10.5 s where main took 0.05 s. Every late
  reading reruns the chain, and that is where the time goes.
* `f257` and `f265` (`asech(e⁻ˣ)` beside `√(1 − e⁻²ˣ)`) need `RealBranch` with Laurent powers
  `exp(−kb) = t⁻ᵏ`, and even the hand-merged form takes 39 s and is outside the class.
* `f254`, `f256`: `acsch`/`asech` of `x² + 1`, `x²/4`; the radicand is quartic (genus 1).
* Item 3 (`e^{−√x} asin x`, §28f) is not started: it needs a hyperexponential decider over the
  composite of `√x` and `√(1 − x²)`.

<!-- continues notes/tangent-level-design.md (after §29, a155) -->

### 30. `L = sinh t`, integration by parts against an arctangent, a155's slow refusals (a160)

**30a. `L = sinh t` (`Mixed/SinhSub.lean`).** The parser reads `asinh L` (`L = q + p x`, `p ≠ 0`,
read by `AT.linOf`) as the node `A = log(L + C)`, `C = root(2, R)`, `R = 1 + L²` as polynomials.
With `D = (C/p) d/dx`: `D L = C`, `D C = L` (from `C² = 1 + L²`), `D A = 1`, and `E = L + C` has
`D E = E`, `1/E = C − L`. The field of the input is the same field, generated by `t = A`, `E` and
the other nodes, and `L = (E − 1/E)/2`, `C = (E + 1/E)/2`. `SH.sig` reads the expression in `t`
(`x ↦ ((eᵗ − e⁻ᵗ)/2 − q)/p`, `C ↦ (eᵗ + e⁻ᵗ)/2`, `A ↦ t`, other nodes kept), `SH.newE` multiplies
by `dx/dt = C/p`. `SH.tau` reads back (`t ↦ A`, `eᵗ ↦ L + C`, the two images back to `x`, `C`);
`SH.ok` checks `tau (sig n) = n` on the expression and every node (this excludes, e.g.,
`exp(asinh x)`, whose image `exp t` would be read back as `L + C`).

* `SH.val_tau`: the value of a term in `t` with the nodes `ρ' n = val (tau n)` is the value of its
  reading back (the only non-structural cases are the images of `x` and `C`, by `C² = 1 + L²`).
* `SH.sh_core`: the nodes of `newE` realize it for `D` (the five clauses of `Realizes`; `eᵗ` by
  `D E = E`, the others from the clauses of the input, multiplied by `C/p`), generate the field
  (`x`, `C` are values of terms in `eᵗ`, `A = t`), and the value is `(C/p)·f`. `C ≠ 0` because
  `1 + L² = 0` would give `2 p L = 0`.
* **`SH.shD_ok : UOK D → UOK (shD D)`**, `SH.shDecide_spec` with `shDec = tqChainQ, tqChain,
  uDecideS` (all axiom-free).

CLI: `a160SinhText` (after a133's reading of the sines and cosines through `exp(i a)`, which `sig`
turns into `exp(i t)`), in `a160Late`, after a155's late readings and only without a decision; also
on the input with radicals equal up to a constant read as one. An elementary answer gets an
antiderivative in `t` when `trigAnti`/`expTrigAnti`/`towerAnti` finds one on the PE reading
(`PE.a160ShRd`), printed with `t = asinh(L)`, `exp t = L + √(1 + L²)`.

Newly decided (all N, `rtb --ref`): `tan(asinh x)` 0.34 s, `x tan(asinh x)` 0.55 s,
`1/cos(asinh x)` 0.29 s, `tan(asinh(2x + 1))` 0.73 s (main: outside the class, 0.17–0.7 s).
`tan t cosh t = −i cosh t + i(eᵗ + e⁻ᵗ)/(e^{2it} + 1)`: the Risch equation `y′ ± y = 1/(V² + 1)`,
`V = e^{it}`, has no solution in `ℚ(i)(V)` (a pole of `y` at `V² = −1` gives a double pole of
`y′`), which is the independent argument for the four vectors.

**30b. Integration by parts against an arctangent (`Mixed/IbpAtan.lean`).** UnifiedIbp's
reduction for `θ = atan a` (the parser's `asin u = atan(u/√(1 − u²))`): `e = r θ + s`
(`linThN`, any node), `R′ = r` checked by `eqCheck` modulo a radical of `e`, `R` proposed by
`antiEP` (polynomials, and polynomials times one exponential of a linear argument:
`Q′ + cQ = P`); `e₂ = s − R a′/(1 + a²)` is decided in its own field (`subG_spec` with the
arctangent clause), `ibpATry_spec`. `ibpADecide`: in `x`, else in `w = root(x, k)` for the roots
of `x` (`uDecideRtG`, `tqRtG_ok`); `ibpADecide_spec`. `e^{−√x} asin x` becomes
`2w e^{−w} asin(w²)`, `R = −2(w + 1)e^{−w}`, `e₂ = 4w(w + 1)e^{−w}/√(1 − w⁴)` (exponential over
the genus-one curve `y² = 1 − w⁴`), decided N by `chainK`. Newly decided (N, 3.3–4.4 s):
`e^{−√x} asin x`, `e^{√x} asin x`, `2x e^{−x} asin(x²)`, `e^{−x} asin(x²)`, `x eˣ asin(x²)`.
`e^{√x}/√(1 − x)` and `asin(x) eˣ/√(1 − x²)` were already decided on main (`uDecideRtX`,
`asTqS`).

**30c. a155's slow refusals.** Traced with `dbgTrace` at every step of `refTextE` (a temporary
build). Both come from the second chain run of `a155RadText` on the read expression `q`:

* `(3√(1 − x²)√(4 − x²)(asin(x/2) + asin x) cos(3x + 2) + …)`: on `q` (`√(1 − x²/4)` read as
  `½√(4 − x²)`) the route `trx`/`viaS` (`trxS`, a candidate search, E only) runs 10.3 s; on the
  input it stops at once. The same 10.6 s is spent on the hand-unified input at top level.
* A0517: on `q` the asinh's `√((x/2)² + 1)` becomes `½√(x² + 4)`; with one radical `√(x² + c)`
  left beside `√(x log(−x − 2) + 1)`, Euler's substitution (`uDecideEuler` with the tool's
  search) runs past 60 s.

Fix (`a160RadGate`, tool order only): the reading is decided only if, beside sines and cosines,
one radical is left, and no radical has a logarithm in its radicand. All 19 of a155's decisions
pass (measured: same answers, 0.2–7.6 s). After: the trigonometric input 0.12 s (`--ref`, outside;
default 4.6 s, main 14.8 s), A0517 2.7 s (`--ref`, outside; main more than 60 s). In the default
mode A0517 still takes 16 s, as on main (its own default-mode routes, not the late reading).

**30d. Not done.** `x = tan t` for `cos(atan x)`, `tan(atan … )`-style sines of arctangents: in
the semantics of `Realizes`, `exp(i atan x)` only satisfies `T² = c (1 + ix)/(1 − ix)` for some
constant `c`, so `x` is in the field of `t`, `T` only with `c` known: it needs a named hypothesis
(`exp(2i atan x) = (1 + ix)/(1 − ix)`, true for real `x`) or a proof that the decision does not
depend on `c`. `exp(asinh x) tan(asinh x)` (the node `exp(asinh x)`, read by main as `x + √(x² + 1)`
only in another route) and `e^{−√x} asin(x)/√x` (`r = 2e^{−w}` times `w/w`: `antiEP` does not
cancel) stay outside. `antiEP` covers one exponential of a linear argument only.

### 31. `L = tan u`, compositions with inverse functions, a cancelled by-parts candidate (a163)

**31a. Why no hypothesis on `exp(2i atan x)` was needed.** The task proposed reading the sines and
cosines of `atan x` through `T = exp(i atan x)` and adding a named hypothesis
`T² = (1 + ix)/(1 − ix)`, because `Realizes` only gives `T² = c(1 + ix)/(1 − ix)` for some
constant `c`. The decision does depend on `c` (for `c ≠ 1` the element `T` is transcendental
over `ℚ(i)(x)`, for `c = 1` it is algebraic), so that route needs the hypothesis. Two routes
without any hypothesis were taken instead:

* the **real identities** `cos(k atan L) = C_k(L)/√(1 + L²)^k`, `sin(k atan L) = S_k(L)/√(1 + L²)^k`
  (`C₀ = 1`, `S₀ = 0`, `C_{k+1} = C_k − L S_k`, `S_{k+1} = S_k + L C_k`: the real and imaginary
  parts of `(1 + iL)^k`) and `tan(atan(L)/2) = (√(1 + L²) − 1)/L` (`Mixed/InvCompRead.lean`,
  `RM.cosAt_rv`, `RM.sinAt_rv`, `RM.tanHalf_rv`; at `L = 0` both sides of the last are `0`).
  After them the input has no trigonometric function, and the existing routes decide it;
* the **substitution `L = tan u`** in the other direction (31b): from the radicals to the
  trigonometric functions, in the same field.

**31b. `L = tan u` (`Mixed/TanSub.lean`, namespace `Uni.TN`).** `atan L` (`L = q + p x`, `p ≠ 0`,
`AT.linOf`) a node of `e` and `C = root(2, R)` a node, `R ≡ 1 + L²` as polynomials. With
`D = (C²/p) d/dx`: `D atan L = 1`, and `S = L/C`, `K = 1/C` satisfy `D S = K`, `D K = −S`,
`S² + K² = 1` (from `C² = 1 + L²`: `D L = C²`, `D C = L C`). `sgT` reads `e` as a `UT` term
(the trigonometric terms of `UnifiedTrig.lean`) over the variable `u = atan L`: `x ↦ (S/K − q)/p`,
`C ↦ 1/K`, the other nodes read by `sgL` with `atan L ↦ u` (structural, refused when a node would
contain `x` or `C` in a way the reading back `tauL` does not return). The input times
`dx/du = 1/(p K²)` (`fac`) is decided by `tnDec`: `tDecideRt k .x` for the roots `root(k, u)` of
the read term (the variable `w = u^{1/k}`), else `tDecide .x`.

* `TN.sgT_val`: the value of the `UT` term, with `S`, `K` as sine and cosine and the nodes
  `ρ' n = val (tauL n)`, is the value of `e`.
* `TN.tnCore_spec`: the nodes realize the read term for `D` (`Realizes`, five clauses), and
  `S`, `K`, `x`, the nodes generate the field (`x = (S/K − q)/p`, `C = 1/K`, `atan L = u`).
* **`TN.tnD_ok : UTOK D → UOK (tnD D)`**, `TN.tnDecide_spec` (axioms: propext, choice,
  Quot.sound). The rescaling is `hasElementaryIntegral_rescale_iff` as in a160's `SinhSub`.

CLI: `a163TanText` in `a163Late`, after `a160Late`, only without a decision (`a155Decided`). The
radicand is split first: `root(2, c(1 + L²)) = root(2, c)·root(2, 1 + L²)` for `c > 0` (`rootMul_rv`
of `Mixed/ConstReadRw.lean`), with `c` read by comparing polynomials (`PE.a163Split`). The factors
of the product without `x` are dropped (`HasElementaryIntegral.const_mul`). For `asinh L` the
radicand is spelled as in the node, `L² + 1`, and when `tnDecide` gives no answer after the split,
a160's `L = sinh t` runs on the split tree (r701).

**31c. Compositions with inverse functions (`Mixed/InvCompRead.lean`).** Real identities of
`RM.rv`, at every real point: `atanh(tanh u) = u` (`atanhTanh_rv`; the parser's
`atanh w = ½ log((1 + w)/(1 − w))`, `tanh u = (eᵘ − e⁻ᵘ)/(eᵘ + e⁻ᵘ)`), `asinh(sinh u) = u`
(`asinhSinh_rv`) and `acoth(coth u) = u` (`acothCoth_rv`, every real `u`, with `rv`'s convention `1/0 = 0`). `PE.a163Rd` rewrites the parsed tree with them and with 31a's
identities. `a163Pre` (in `Main.answer`, before every mode) prints the read text, parses it back
and checks both against the input at sample points (`peGuard`). The answer is the answer for the
read expression, and the line `read as … with …` names the identities used. No vector of the suite
contains these compositions.

**31d. `e^{−√x} asin(x)/√x` (`Mixed/IbpAtan2.lean`).** After `x = w²` the coefficient of the
arctangent is `2w · e^{−w} · (1/w)`. a160's candidate `antiEP` needs a polynomial times one
exponential, and `polyOf` does not cancel `w · (1/w)`. `antiEP2` removes the pairs `f`, `1/f` of each
product (`cancelInv`) and then calls `antiEP`. The candidate is untrusted (`eqCheck` checks
`R′ = r`), so `ibpAG2_ok`, `ibpADecide2_ok` and `ibpADecide2_spec` are a160's proofs with the new
candidate. CLI: `a163IbpAText`, in `a163Late` after `a163TanText`.

**Timings** (`rtb --ref`, Mac mini, main 34c767e → this change):

| input | before | after |
|---|---|---|
| `cos(atan(x))` | outside | E 8 ms |
| `sin(2*atan(x))/(1+x^2)^(3/2)` | E 307 ms | E 11 ms |
| `exp(atan(x))*cos(atan(x))` | outside | N 33 ms |
| `tan(atan(x)/2)` | outside | E 10 ms |
| `x/sqrt(1+x^2)*atan(x)` | E 53 ms | E 50 ms (unchanged route) |
| r500 `(12*x^2 + 3)^(5/2)*sqrt(atan(2*x))` | outside 513 ms | N 906 ms |
| r502 | outside 762 ms | N 1001 ms |
| r506 | outside 691 ms | N 609 ms |
| r508 | outside 570 ms | N 1303 ms |
| r509 | outside 559 ms | N 1647 ms |
| r701 `1/((12*x^2 + 3)^(5/2)*asinh(2*x)^(5/2))` | outside 305 ms | N 389 ms |
| r702 `sqrt(atanh(tanh(3*x + 2)))/x^(11/2)` | timeout > 30 s | E 30 ms |
| r704 | timeout > 30 s | E 10 ms |
| r705 | timeout > 30 s | E 18 ms |
| r707 | timeout > 30 s | E 55 ms |
| r709 | timeout > 30 s | E 28 ms |
| `exp(-sqrt(x))*asin(x)/sqrt(x)` | outside 426 ms | N 3371 ms |
| `asinh(sinh(x))*exp(x)` | outside 229 ms | E 4 ms |
| `acoth(coth(2*x+1))/x^2*x` | outside 3304 ms | E 1 ms |
| `exp(atan(x))*sin(2*atan(x))` | outside | N 78 ms |

**Not done.** r700 and r706 (`acosh(2x)` beside `√(3 − 12x²)`): the real function is defined only
at `x = 1/2`, where `acosh(2x)` is real only for `x ≥ 1/2` and the radical only for `|x| ≤ 1/2`.
No real branch exists on an interval, so the label N has no real reading. r501, r504 and r507
(`asin`, `acos` beside a radical of another polynomial, a cube root of `1 + L²`) are outside
`L = tan u`, which needs `√(1 + L²)` of the same `L`. f025, f044, f063 and f082 (asech, acsch)
were not attempted. The substitution needs the node `C = √(1 + L²)` in `e`. Without it (`atan(x)`
times a rational function) the existing routes already decide.
