import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.UnifiedTrigArg
import RischTragerBronstein.Mixed.UnifiedTrigRtN
import RischTragerBronstein.Mixed.StepExt
import RischTragerBronstein.Computable.Tree3All

/-!
# `atan` as a logarithm over `ℚ(i)`, height-three logarithmic towers over `ℚ(i)`, and root readings

Over `E(i)` (`i² = −1`, `i′ = 0`), an arctangent node `A = atan u` (`A′ = u′ / (1 + u²)`,
`1 + u² ≠ 0`) satisfies `(1 + i u)(1 − i u) = 1 + u² ≠ 0` and
`(2 i A)′ = w′ / w` for `w = (1 + i u) / (1 − i u)`. Replacing every `atan u` recursively by
`(1 / (2 i)) log((1 + i u) / (1 − i u))` (`aliSub`) turns arctangents of transcendental or nested
arguments into logarithms over `ℚ(i) = NFC.NF [1, 0, 1]`.

Combined with:
* generic height-three logarithmic code bridges `Tower.log_w₃`, `Tower.decide3_primExp_code`,
  `Tower.decide3_nestedLog_code`, `Tower.decide3_primHexp_code` over any computable constant field
  `R` (instantiated at `R = ℚ(i)` with rational arguments `u₁ ∈ ℚ(i)(x)` via `aliRatK`),
* the variable-change combinator `aliRtVarRun` (`w = root(k, x)`, `x = wᵏ`, `dx = k w^{k−1} dw`,
  `UOK` → `UOK`), and `uDecideLGw` (`u = log x`),

this decides `atan(exp x) / √x`, `x^{1/4} atan(log x)`, `atan(exp(x²))`, `atan(atan x)`,
`atan(log(x² + 1))`, `atan(exp(1/x))` (both elementary and non-elementary integrands) unconditionally
(`uDecideAtanLogI_ok : UOK uDecideAtanLogI`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Tower

open CPoly GenAnti

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable [HasNatTest R] [HasRatRoots R]
variable {L : Type} [Field L] [Differential L] [CharZero L]

/-- **The codes `(W, U)` of `t₂ = log u`, `u ∈ R(x)(t₁)`** compiled from an expression tree `tU`
at the second level `(ops₁g R).monomial w`: `U` is the code of `u` and `W = U′ / U`. -/
def logCodeW (w : GPoly (GFrac R)) (cs : ℕ → R) (tU : ME) :
    GFrac (GFrac R) × GFrac (GFrac R) :=
  let O₂ := (ops₁g R).monomial w
  let U := tU.comp O₂ (atom2 cs)
  (O₂.mul (O₂.deriv U) (O₂.inv U), U)

set_option maxHeartbeats 3200000 in
/-- **`t₂ = log v`, `v` the value of a tree `tU` over `R(x)(t₁)`**: through every pair of
embeddings of the canonical levels, `t₂′` is the image of `W = (logCodeW w cs tU).1`. -/
theorem log_w₃ (h0 : ∀ r : R, r′ = 0) (w : GPoly (GFrac R)) (cs : ℕ → R) (tU : ME)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (inj₁ : ∀ P : R[X], eval₂ ι x P = 0 → P = 0)
    (inj₂ : ∀ P : (RatFunc R)[X], eval₂ (liftT ι x inj₁) t₁ P = 0 → P = 0)
    (ht₁ : t₁′ = eval₂ (liftT ι x inj₁) t₁ (polyVal (val₁ (RatFunc R)) w))
    (ht₂ : t₂′ = (tU.ev (envA ι x t₁ cs))′ / tU.ev (envA ι x t₁ cs)) :
    t₂′ = liftT (liftT ι x inj₁) t₁ inj₂
      (val₂ (RatFunc R) (RatFunc (RatFunc R)) (logCodeW w cs tU).1) := by
  classical
  let _ : Differential R[X] := polynomialOfDeriv (1 : R[X])
  let _ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  have hDA0 : DifferentialAlgebra R[X] (RatFunc R) := differentialAlgebra_ofFractionRing _ _
  have hD : ∀ P : R[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial h0 P
  have hval₁ : ∀ q : GFrac R, CPoly.ev (RatFunc R) (RingHom.id R) q = val₁ (RatFunc R) q :=
    fun q ↦ by rw [CPoly.ev, val₁, Polynomial.map_id, Polynomial.map_id]
  set M₁ := M₁In (K₁ := RatFunc R) (RingHom.id R) h0 hD with hM₁
  let _ : Differential (RatFunc R)[X] := polynomialOfDeriv (GPoly.toPoly M₁ w)
  let _ : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv (GPoly.toPoly M₁ w)
  have hDA1' : DifferentialAlgebra (RatFunc R)[X] (RatFunc (RatFunc R)) :=
    differentialAlgebra_ofFractionRing _ _
  set M₂ := M₁.monomialIn w (RatFunc (RatFunc R)) (fun _ ↦ rfl) with hM₂
  have hs₁ : ∀ q : GFrac R, M₁.sem q = val₁ (RatFunc R) q := fun q ↦ by
    rw [hM₁, sem_M₁In, hval₁]
  have hp₁ : ∀ p : GPoly (GFrac R), GPoly.toPoly M₁ p = polyVal (val₁ (RatFunc R)) p :=
    toPoly_eq_polyVal _ _ hs₁
  have hs₂ : ∀ q : GFrac (GFrac R), M₂.sem q = val₂ (RatFunc R) (RatFunc (RatFunc R)) q :=
    fun q ↦ by rw [val₂, ← hp₁, ← hp₁]; rfl
  set φ₁ := liftT ι x inj₁ with hφ₁
  set φ₂ := liftT φ₁ t₁ inj₂ with hφ₂
  have hφ₁d : ∀ z : RatFunc R, (φ₁ z)′ = φ₁ z′ :=
    liftT_deriv ι x inj₁ (fun r ↦ by rw [hι, h0, map_zero]) (1 : R[X])
      (by rw [eval₂_one]; exact hx)
  have ht₁' : t₁′ = eval₂ φ₁ t₁ (GPoly.toPoly M₁ w) := by rw [hp₁]; exact ht₁
  have hφ₂d : ∀ z : RatFunc (RatFunc R), (φ₂ z)′ = φ₂ z′ :=
    liftT_deriv φ₁ t₁ inj₂ hφ₁d (GPoly.toPoly M₁ w) ht₁'
  set U := tU.comp ((ops₁g R).monomial w) (atom2 cs) with hU
  have hsemU : M₂.sem U = tU.ev (fun i ↦ M₂.sem (atom2 cs i)) := by
    rw [hU]
    exact @sem_comp _ _ _ _
      (charZero_of_injective_algebraMap (algebraMap R (RatFunc (RatFunc R))).injective) _ M₂
      (atom2 cs) _ (fun _ ↦ rfl) tU
  have hlift : ∀ c : GFrac R, φ₂ (M₂.sem (liftC (ops₁g R) c)) = φ₁ (M₁.sem c) := fun c ↦ by
    change φ₂ (algebraMap (RatFunc R)[X] (RatFunc (RatFunc R))
        (GPoly.toPoly M₁ (liftC (ops₁g R) c).1) /
      algebraMap (RatFunc R)[X] (RatFunc (RatFunc R))
        (GPoly.toPoly M₁ (liftC (ops₁g R) c).2)) = _
    simp only [liftC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, mul_zero, add_zero,
      map_one, div_one, hφ₂, liftT_algebraMap, eval₂_C]
  have hcst : ∀ p : CPoly R, φ₁ (M₁.sem (p, [1])) = eval₂ ι x (toPoly p) := fun p ↦ by
    rw [hs₁, val₁, map_div₀, hφ₁, liftT_algebraMap, liftT_algebraMap]
    simp [CPoly.toPoly]
  have hatoms : (fun i ↦ φ₂ (M₂.sem (atom2 cs i))) = envA ι x t₁ cs := by
    funext i
    match i with
    | 0 =>
      change φ₂ (M₂.sem (liftC _ _)) = x
      rw [hlift, hcst]; simp [CPoly.toPoly]
    | 1 =>
      change φ₂ (M₂.sem (tC _)) = t₁
      change φ₂ (algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ (tC _).1) /
        algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ (tC _).2)) = t₁
      simp only [tC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, M₁.sem_zero, mul_zero,
        add_zero, C_0, zero_add, mul_one, map_one, div_one, hφ₂, liftT_algebraMap, eval₂_X]
    | 2 =>
      change φ₂ (M₂.sem (tC _)) = t₁
      change φ₂ (algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ (tC _).1) /
        algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ (tC _).2)) = t₁
      simp only [tC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, M₁.sem_zero, mul_zero,
        add_zero, C_0, zero_add, mul_one, map_one, div_one, hφ₂, liftT_algebraMap, eval₂_X]
    | n + 3 =>
      change φ₂ (M₂.sem (liftC _ _)) = ι (cs n)
      rw [hlift, hcst]; simp [CPoly.toPoly]
  have hvU : φ₂ (M₂.sem U) = tU.ev (envA ι x t₁ cs) := by
    rw [hsemU, ME.map_ev, hatoms]
  rw [ht₂, ← hvU, hφ₂d, div_eq_mul_inv, ← map_inv₀, ← map_mul, ← hs₂]
  congr 1
  change (M₂.sem U)′ * (M₂.sem U)⁻¹ = M₂.sem (logCodeW w cs tU).1
  simp only [logCodeW, ← hU, M₂.sem_mul, M₂.sem_deriv, M₂.sem_inv]

/-- **`log u`, `u ∈ R(x)(exp a₁)` given by a tree `tU`, in any differential field**: the tree
decision of the shape `primExp`. -/
theorem decide3_primExp_code (h0 : ∀ r : R, r′ = 0) (a₁ : CPoly R) (cs : ℕ → R) (tU : ME)
    (hc : (Tower3Spec.primExp a₁ (logCodeW (expW a₁) cs tU).1
      (logCodeW (expW a₁) cs tU).2).certs = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (derivative (toPoly a₁)) * t₁) (h₁ : t₁ ≠ 0)
    (ht₂ : t₂′ = (tU.ev (envA ι x t₁ cs))′ / tU.ev (envA ι x t₁ cs))
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.primExp a₁ (logCodeW (expW a₁) cs tU).1 (logCodeW (expW a₁) cs tU).2) cs e =
        true := by
  set WU := logCodeW (expW a₁) cs tU
  have hc' := hc
  simp only [Tower3Spec.certs, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, _⟩, _⟩ := hc'
  have tr₂ :
      letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
      (∃ η : RatFunc R, (Tower3Spec.primExp a₁ WU.1 WU.2).w₂ = C η ∧ ∀ v : RatFunc R, v′ ≠ η) ∨
      (∃ η : RatFunc R, (Tower3Spec.primExp a₁ WU.1 WU.2).w₂ = C η * X ∧ t₁ ≠ 0 ∧
        ∀ n : ℕ, 0 < n → ∀ u : RatFunc R, u′ = n * η * u → u = 0) :=
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    Or.inr ⟨_, rfl, h₁, tr2_exp h0 a₁ hc1⟩
  have tr₃ :
      letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
      letI : Differential (RatFunc (RatFunc R)) :=
        ratFuncOfDeriv (Tower3Spec.primExp a₁ WU.1 WU.2).w₂
      (∃ η : RatFunc (RatFunc R), (Tower3Spec.primExp a₁ WU.1 WU.2).w₃ = C η ∧
        ∀ v : RatFunc (RatFunc R), v′ ≠ η) ∨
      (∃ η : RatFunc (RatFunc R), (Tower3Spec.primExp a₁ WU.1 WU.2).w₃ = C η * X ∧ t₂ ≠ 0 ∧
        ∀ n : ℕ, 0 < n → ∀ u : RatFunc (RatFunc R), u′ = n * η * u → u = 0) :=
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    Or.inl ⟨_, rfl, W_not_deriv_exp h0 a₁ hc1 WU.1 hc2 hc3⟩
  have ht₁' : ∀ inj₁, t₁′ = eval₂ (liftT ι x inj₁) t₁ (Tower3Spec.primExp a₁ WU.1 WU.2).w₂ :=
    fun inj₁ ↦ by
      change _ = eval₂ _ _ (C (algebraMap R[X] (RatFunc R) (derivative (toPoly a₁))) * X)
      rw [eval₂_mul, eval₂_C, eval₂_X, liftT_algebraMap]
      exact ht₁
  have ht₂' : ∀ inj₁ inj₂,
      t₂′ = eval₂ (liftT (liftT ι x inj₁) t₁ inj₂) t₂ (Tower3Spec.primExp a₁ WU.1 WU.2).w₃ :=
    fun inj₁ inj₂ ↦ by
      change t₂′ = eval₂ _ t₂ (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) WU.1))
      rw [eval₂_C]
      refine log_w₃ h0 (expW a₁) cs tU ι x t₁ t₂ hι hx inj₁ inj₂ ?_ ht₂
      rw [expW, polyVal, polyVal, polyVal, val₁, val₁]
      simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, map_div₀, liftT_algebraMap, ht₁]
      have hz : toPoly (ops₁g R).zero.1 = 0 := by
        simp [ops₁g, COps.normalizeBy, COps.monomial, COps.ofDecidableField]
      simp [hz, mul_comm]
  obtain ⟨T, e1, e2, e3, e4⟩ := exists_towerReal h0 _ _ ι x t₁ t₂ hι hx ht₁' ht₂' tr₂ tr₃ gen
  have := decide3_spec_real h0 (.primExp a₁ WU.1 WU.2) hc T cs e
  rw [e1, e2, e3, e4] at this
  exact this

/-- **`log u`, `u ∈ R(x)(t₁)` given by a tree `tU` over a primitive `t₁′ = En₁/Ed₁`**: the tree
decision of the shape `nestedLog`. -/
theorem decide3_nestedLog_code (h0 : ∀ r : R, r′ = 0) (En₁ Ed₁ : CPoly R)
    (Iη₁ : RationalIntegral R) (cs : ℕ → R) (tU : ME)
    (hc : (Tower3Spec.nestedLog En₁ Ed₁ Iη₁ (logCodeW [(En₁, Ed₁)] cs tU).1
      (logCodeW [(En₁, Ed₁)] cs tU).2).certs = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly En₁) / eval₂ ι x (toPoly Ed₁))
    (ht₂ : t₂′ = (tU.ev (envA ι x t₁ cs))′ / tU.ev (envA ι x t₁ cs))
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.nestedLog En₁ Ed₁ Iη₁ (logCodeW [(En₁, Ed₁)] cs tU).1
        (logCodeW [(En₁, Ed₁)] cs tU).2) cs e = true := by
  set WU := logCodeW [(En₁, Ed₁)] cs tU
  have hc' := hc
  simp only [Tower3Spec.certs, Bool.and_eq_true, Bool.not_eq_true'] at hc'
  obtain ⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, _⟩, hc5⟩, _⟩, _⟩ := hc'
  have tr₂ :
      letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
      (∃ η : RatFunc R, (Tower3Spec.nestedLog En₁ Ed₁ Iη₁ WU.1 WU.2).w₂ = C η ∧
        ∀ v : RatFunc R, v′ ≠ η) ∨
      (∃ η : RatFunc R, (Tower3Spec.nestedLog En₁ Ed₁ Iη₁ WU.1 WU.2).w₂ = C η * X ∧ t₁ ≠ 0 ∧
        ∀ n : ℕ, 0 < n → ∀ u : RatFunc R, u′ = n * η * u → u = 0) :=
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    Or.inl ⟨_, rfl, primEta_not_deriv h0 En₁ Ed₁ Iη₁ hc1 hc2⟩
  have tr₃ :
      letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
      letI : Differential (RatFunc (RatFunc R)) :=
        ratFuncOfDeriv (Tower3Spec.nestedLog En₁ Ed₁ Iη₁ WU.1 WU.2).w₂
      (∃ η : RatFunc (RatFunc R), (Tower3Spec.nestedLog En₁ Ed₁ Iη₁ WU.1 WU.2).w₃ = C η ∧
        ∀ v : RatFunc (RatFunc R), v′ ≠ η) ∨
      (∃ η : RatFunc (RatFunc R), (Tower3Spec.nestedLog En₁ Ed₁ Iη₁ WU.1 WU.2).w₃ = C η * X ∧
        t₂ ≠ 0 ∧ ∀ n : ℕ, 0 < n → ∀ u : RatFunc (RatFunc R), u′ = n * η * u → u = 0) :=
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    Or.inl ⟨_, rfl, W_not_deriv_prim h0 En₁ Ed₁ Iη₁ hc1 hc2 WU.1 hc3 hc5⟩
  have ht₁' : ∀ inj₁,
      t₁′ = eval₂ (liftT ι x inj₁) t₁ (Tower3Spec.nestedLog En₁ Ed₁ Iη₁ WU.1 WU.2).w₂ :=
    fun inj₁ ↦ by
      change _ = eval₂ _ _ (C (primEta En₁ Ed₁))
      rw [eval₂_C, primEta, map_div₀, liftT_algebraMap, liftT_algebraMap]
      exact ht₁
  have ht₂' : ∀ inj₁ inj₂, t₂′ = eval₂ (liftT (liftT ι x inj₁) t₁ inj₂) t₂
      (Tower3Spec.nestedLog En₁ Ed₁ Iη₁ WU.1 WU.2).w₃ :=
    fun inj₁ inj₂ ↦ by
      change t₂′ = eval₂ _ t₂ (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) WU.1))
      rw [eval₂_C]
      refine log_w₃ h0 [(En₁, Ed₁)] cs tU ι x t₁ t₂ hι hx inj₁ inj₂ ?_ ht₂
      rw [polyVal, polyVal, val₁]
      simp [map_div₀, liftT_algebraMap, ht₁]
  obtain ⟨T, e1, e2, e3, e4⟩ := exists_towerReal h0 _ _ ι x t₁ t₂ hι hx ht₁' ht₂' tr₂ tr₃ gen
  have := decide3_spec_real h0 (.nestedLog En₁ Ed₁ Iη₁ WU.1 WU.2) hc T cs e
  rw [e1, e2, e3, e4] at this
  exact this

/-- **`log u`, `u ∈ R(x)(t₁)` given by a tree `tU` over a hyperexponential `t₁′ = (Hn/Hd) t₁`**:
the tree decision of the shape `primHexp`. -/
theorem decide3_primHexp_code (h0 : ∀ r : R, r′ = 0) (Hn Hd μ : CPoly R) (cs : ℕ → R) (tU : ME)
    (hc : (Tower3Spec.primHexp Hn Hd μ (logCodeW (hexpW Hn Hd) cs tU).1
      (logCodeW (hexpW Hn Hd) cs tU).2).certs = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) * t₁) (h₁ : t₁ ≠ 0)
    (ht₂ : t₂′ = (tU.ev (envA ι x t₁ cs))′ / tU.ev (envA ι x t₁ cs))
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.primHexp Hn Hd μ (logCodeW (hexpW Hn Hd) cs tU).1
        (logCodeW (hexpW Hn Hd) cs tU).2) cs e = true := by
  set WU := logCodeW (hexpW Hn Hd) cs tU
  have hc' := hc
  simp only [Tower3Spec.certs, Bool.and_eq_true, Bool.not_eq_true'] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, _⟩, _⟩ := hc'
  have tr₂ :
      letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
      (∃ η : RatFunc R, (Tower3Spec.primHexp Hn Hd μ WU.1 WU.2).w₂ = C η ∧
        ∀ v : RatFunc R, v′ ≠ η) ∨
      (∃ η : RatFunc R, (Tower3Spec.primHexp Hn Hd μ WU.1 WU.2).w₂ = C η * X ∧ t₁ ≠ 0 ∧
        ∀ n : ℕ, 0 < n → ∀ u : RatFunc R, u′ = n * η * u → u = 0) :=
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    Or.inr ⟨_, rfl, h₁, tr2_hexp h0 Hn Hd μ (ne_zero_of_isZero_false hc1)
      (ne_zero_of_isZero_false hc2) (coprimeCheck_sound hc3) hc4⟩
  have tr₃ :
      letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
      letI : Differential (RatFunc (RatFunc R)) :=
        ratFuncOfDeriv (Tower3Spec.primHexp Hn Hd μ WU.1 WU.2).w₂
      (∃ η : RatFunc (RatFunc R), (Tower3Spec.primHexp Hn Hd μ WU.1 WU.2).w₃ = C η ∧
        ∀ v : RatFunc (RatFunc R), v′ ≠ η) ∨
      (∃ η : RatFunc (RatFunc R), (Tower3Spec.primHexp Hn Hd μ WU.1 WU.2).w₃ = C η * X ∧ t₂ ≠ 0 ∧
        ∀ n : ℕ, 0 < n → ∀ u : RatFunc (RatFunc R), u′ = n * η * u → u = 0) :=
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    Or.inl ⟨_, rfl, W_not_deriv_hexp h0 Hn Hd μ (ne_zero_of_isZero_false hc1)
      (ne_zero_of_isZero_false hc2) (coprimeCheck_sound hc3) hc4 WU.1 hc5 hc6⟩
  have ht₁' : ∀ inj₁,
      t₁′ = eval₂ (liftT ι x inj₁) t₁ (Tower3Spec.primHexp Hn Hd μ WU.1 WU.2).w₂ :=
    fun inj₁ ↦ by
      change _ = eval₂ _ _
        (C (algebraMap R[X] (RatFunc R) (toPoly Hn) / algebraMap R[X] (RatFunc R) (toPoly Hd)) * X)
      rw [eval₂_mul, eval₂_C, eval₂_X, map_div₀, liftT_algebraMap, liftT_algebraMap]
      exact ht₁
  have ht₂' : ∀ inj₁ inj₂, t₂′ = eval₂ (liftT (liftT ι x inj₁) t₁ inj₂) t₂
      (Tower3Spec.primHexp Hn Hd μ WU.1 WU.2).w₃ :=
    fun inj₁ inj₂ ↦ by
      change t₂′ = eval₂ _ t₂ (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) WU.1))
      rw [eval₂_C]
      refine log_w₃ h0 (hexpW Hn Hd) cs tU ι x t₁ t₂ hι hx inj₁ inj₂ ?_ ht₂
      rw [hexpW, polyVal, polyVal, polyVal, val₁, val₁]
      simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, map_div₀, liftT_algebraMap, ht₁]
      have hz : toPoly (ops₁g R).zero.1 = 0 := by
        simp [ops₁g, COps.normalizeBy, COps.monomial, COps.ofDecidableField]
      simp [hz, mul_comm]
  obtain ⟨T, e1, e2, e3, e4⟩ := exists_towerReal h0 _ _ ι x t₁ t₂ hι hx ht₁' ht₂' tr₂ tr₃ gen
  have := decide3_spec_real h0 (.primHexp Hn Hd μ WU.1 WU.2) hc T cs e
  rw [e1, e2, e3, e4] at this
  exact this

end Tower

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Part 1: Differential-field bridge `atan u = (1 / (2 i)) log((1 + i u) / (1 − i u))` -/

/-- `(1 + i u') / (1 − i u')`, with `i = UT.kap = root 2 (-1)`. -/
def aliLogArg (u' : UE) : UE :=
  .mul (.add (.cst 1) (.mul UT.kap u')) (.inv (.add (.cst 1) (.neg (.mul UT.kap u'))))

/-- `(1 / (2 i)) log((1 + i u') / (1 − i u'))`. -/
def aliAtanImg (u' : UE) : UE :=
  .mul (.mul (.cst (1 / 2)) (.inv UT.kap)) (.log (aliLogArg u'))

/-- **Recursive rewriting of every `atan` node** as `(1/(2i)) log((1+iu)/(1−iu))`. -/
def aliSub : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (aliSub a) (aliSub b)
  | .mul a b => .mul (aliSub a) (aliSub b)
  | .neg a => .neg (aliSub a)
  | .inv a => .inv (aliSub a)
  | .root n a => .root n (aliSub a)
  | .exp a => .exp (aliSub a)
  | .log a => .log (aliSub a)
  | .atan a => aliAtanImg (aliSub a)

/-- The node in `aliSub e` corresponding to an original node of `e`. -/
def aliNodeImg : UE → UE
  | .atan a => .log (aliLogArg (aliSub a))
  | .root n a => .root n (aliSub a)
  | .exp a => .exp (aliSub a)
  | .log a => .log (aliSub a)
  | s => aliSub s

lemma aliSub_cst : ∀ (a : UE) (c : ℚ), aliSub a = .cst c → a = .cst c
  | .cst _, _, h => h
  | .x, _, h => by simp [aliSub] at h
  | .add _ _, _, h => by simp [aliSub] at h
  | .mul _ _, _, h => by simp [aliSub] at h
  | .neg _, _, h => by simp [aliSub] at h
  | .inv _, _, h => by simp [aliSub] at h
  | .root _ _, _, h => by simp [aliSub] at h
  | .exp _, _, h => by simp [aliSub] at h
  | .log _, _, h => by simp [aliSub] at h
  | .atan _, _, h => by simp [aliSub, aliAtanImg] at h

lemma aliLogArg_ne_cst (u' : UE) (c : ℚ) : aliLogArg u' ≠ .cst c := by
  simp [aliLogArg]

lemma ali_nodes_sub : ∀ (t n : UE), n ∈ t.nodes → ∀ s ∈ n.nodes, s ∈ t.nodes
  | .x, _, h => by simp [nodes] at h
  | .cst _, _, h => by simp [nodes] at h
  | .add a b, n, h => fun s hs ↦ by
    simp only [nodes, List.mem_append] at h ⊢
    exact h.imp (fun h1 ↦ ali_nodes_sub a n h1 s hs) (fun h2 ↦ ali_nodes_sub b n h2 s hs)
  | .mul a b, n, h => fun s hs ↦ by
    simp only [nodes, List.mem_append] at h ⊢
    exact h.imp (fun h1 ↦ ali_nodes_sub a n h1 s hs) (fun h2 ↦ ali_nodes_sub b n h2 s hs)
  | .neg a, n, h => ali_nodes_sub a n h
  | .inv a, n, h => ali_nodes_sub a n h
  | .root k a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .root k a) with h' | rfl
    · exact List.mem_append_left _ (ali_nodes_sub a n h' s hs)
    · exact hs
  | .exp a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .exp a) with h' | rfl
    · exact List.mem_append_left _ (ali_nodes_sub a n h' s hs)
    · exact hs
  | .log a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .log a) with h' | rfl
    · exact List.mem_append_left _ (ali_nodes_sub a n h' s hs)
    · exact hs
  | .atan a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .atan a) with h' | rfl
    · exact List.mem_append_left _ (ali_nodes_sub a n h' s hs)
    · exact hs

lemma aliSub_nodes : ∀ (t m : UE), m ∈ (aliSub t).nodes →
    m = UT.kap ∨ ∃ n ∈ t.nodes, m = aliNodeImg n
  | .x, _, h => by simp [aliSub, nodes] at h
  | .cst _, _, h => by simp [aliSub, nodes] at h
  | .add a b, m, h => by
    simp only [aliSub, nodes, List.mem_append] at h
    rcases h with h | h
    · rcases aliSub_nodes a m h with rfl | ⟨n, hn, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, List.mem_append_left _ hn, rfl⟩
    · rcases aliSub_nodes b m h with rfl | ⟨n, hn, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, List.mem_append_right _ hn, rfl⟩
  | .mul a b, m, h => by
    simp only [aliSub, nodes, List.mem_append] at h
    rcases h with h | h
    · rcases aliSub_nodes a m h with rfl | ⟨n, hn, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, List.mem_append_left _ hn, rfl⟩
    · rcases aliSub_nodes b m h with rfl | ⟨n, hn, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, List.mem_append_right _ hn, rfl⟩
  | .neg a, m, h => by
    simp only [aliSub, nodes] at h
    exact aliSub_nodes a m h
  | .inv a, m, h => by
    simp only [aliSub, nodes] at h
    exact aliSub_nodes a m h
  | .root k a, m, h => by
    simp only [aliSub, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases aliSub_nodes a m h with rfl | ⟨n, hn, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, List.mem_append_left _ hn, rfl⟩
    · exact Or.inr ⟨.root k a, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
  | .exp a, m, h => by
    simp only [aliSub, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases aliSub_nodes a m h with rfl | ⟨n, hn, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, List.mem_append_left _ hn, rfl⟩
    · exact Or.inr ⟨.exp a, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
  | .log a, m, h => by
    simp only [aliSub, nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases aliSub_nodes a m h with rfl | ⟨n, hn, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, List.mem_append_left _ hn, rfl⟩
    · exact Or.inr ⟨.log a, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
  | .atan a, m, h => by
    simp only [aliSub, aliAtanImg, aliLogArg, UT.kap, nodes, List.mem_append,
      List.mem_singleton, List.nil_append, or_assoc] at h
    rcases h with rfl | rfl | h | rfl | h | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rcases aliSub_nodes a m h with rfl | ⟨n, hn, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, List.mem_append_left _ hn, rfl⟩
    · exact Or.inl rfl
    · rcases aliSub_nodes a m h with rfl | ⟨n, hn, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, List.mem_append_left _ hn, rfl⟩
    · exact Or.inr ⟨.atan a, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩

lemma aliSub_mem : ∀ (t n : UE), n ∈ t.nodes → aliNodeImg n ∈ (aliSub t).nodes
  | .x, _, h => by simp [nodes] at h
  | .cst _, _, h => by simp [nodes] at h
  | .add a b, n, h => by
    simp only [aliSub, nodes, List.mem_append] at h ⊢
    exact h.imp (aliSub_mem a n) (aliSub_mem b n)
  | .mul a b, n, h => by
    simp only [aliSub, nodes, List.mem_append] at h ⊢
    exact h.imp (aliSub_mem a n) (aliSub_mem b n)
  | .neg a, n, h => aliSub_mem a n h
  | .inv a, n, h => aliSub_mem a n h
  | .root k a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [aliSub, nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (aliSub_mem a n h)
    · exact Or.inr rfl
  | .exp a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [aliSub, nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (aliSub_mem a n h)
    · exact Or.inr rfl
  | .log a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    simp only [aliSub, nodes, List.mem_append, List.mem_singleton]
    rcases h with h | rfl
    · exact Or.inl (aliSub_mem a n h)
    · exact Or.inr rfl
  | .atan a, n, h => by
    simp only [nodes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have hm := aliSub_mem a n h
      simp only [aliSub, aliAtanImg, aliLogArg, UT.kap, nodes, List.mem_append,
        List.mem_singleton, List.nil_append, or_assoc]
      exact Or.inr (Or.inr (Or.inl hm))
    · simp [aliSub, aliAtanImg, aliNodeImg, nodes]

/-- Node-injectivity and presence of at least one `atan` node. -/
def aliInj (e : UE) : Bool :=
  e.nodes.any (fun n ↦ match n with | .atan _ => true | _ => false) &&
  e.nodes.all (fun n ↦ decide (n = UT.kap) || !decide (aliNodeImg n = UT.kap)) &&
  e.nodes.all (fun n₁ ↦ e.nodes.all fun n₂ ↦
    !decide (aliNodeImg n₁ = aliNodeImg n₂) || decide (n₁ = n₂))

/-- The realization of `aliSub e` in an extension `E'` containing `iM` (`iM² = −1`). -/
noncomputable def aliRho {F E' : Type*} [Field F] [Field E'] (φ : F →+* E') (iM : E')
    (e : UE) (ρ : UE → F) (m : UE) : E' :=
  if m = UT.kap then iM
  else match e.nodes.find? (fun n ↦ decide (aliNodeImg n = m)) with
    | some (.atan u) => 2 * iM * φ (ρ (.atan u))
    | some n => φ (ρ n)
    | none => 0

lemma aliRho_kap {F E' : Type*} [Field F] [Field E'] (φ : F →+* E') (iM : E')
    (e : UE) (ρ : UE → F) : aliRho φ iM e ρ UT.kap = iM := by
  simp [aliRho]

lemma aliRho_node {F E' : Type*} [Field F] [Field E'] (φ : F →+* E') (iM : E')
    (e : UE) (ρ : UE → F)
    (hkap : UT.kap ∈ e.nodes → iM = φ (ρ UT.kap))
    (hnk : ∀ n ∈ e.nodes, n ≠ UT.kap → aliNodeImg n ≠ UT.kap)
    (hinj : ∀ n₁ ∈ e.nodes, ∀ n₂ ∈ e.nodes, aliNodeImg n₁ = aliNodeImg n₂ → n₁ = n₂)
    {n : UE} (hn : n ∈ e.nodes) :
    aliRho φ iM e ρ (aliNodeImg n) =
      match n with
      | .atan u => 2 * iM * φ (ρ (.atan u))
      | _ => φ (ρ n) := by
  by_cases hk : n = UT.kap
  · subst hk
    have h1 : aliNodeImg UT.kap = UT.kap := rfl
    rw [h1, aliRho_kap, hkap hn]
    rfl
  · have hne : aliNodeImg n ≠ UT.kap := hnk n hn hk
    unfold aliRho
    simp only [hne, ↓reduceIte]
    have hfind : (e.nodes.find? (fun s ↦ decide (aliNodeImg s = aliNodeImg n))).isSome := by
      rw [List.find?_isSome]
      exact ⟨n, hn, by simp⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hfind
    rw [hs]
    have hsm := List.mem_of_find?_eq_some hs
    have hse := of_decide_eq_true
      (List.find?_some (p := fun s ↦ decide (aliNodeImg s = aliNodeImg n)) hs)
    have hsn := hinj s hsm n hn hse
    subst hsn
    cases s <;> rfl

lemma aliSub_val {F E' : Type*} [Field F] [CharZero F] [Field E'] [CharZero E']
    (φ : F →+* E') (iM : E') (hi0 : iM ≠ 0) (x : F) (ρ : UE → F) (e : UE)
    (hkap : UT.kap ∈ e.nodes → iM = φ (ρ UT.kap))
    (hnk : ∀ n ∈ e.nodes, n ≠ UT.kap → aliNodeImg n ≠ UT.kap)
    (hinj : ∀ n₁ ∈ e.nodes, ∀ n₂ ∈ e.nodes, aliNodeImg n₁ = aliNodeImg n₂ → n₁ = n₂) :
    ∀ t : UE, (∀ s ∈ t.nodes, s ∈ e.nodes) →
      UE.val (φ x) (aliRho φ iM e ρ) (aliSub t) = φ (UE.val x ρ t)
  | .x, _ => rfl
  | .cst q, _ => by simp [aliSub, UE.val, map_ratCast]
  | .add a b, h => by
    simp only [aliSub, UE.val, map_add,
      aliSub_val φ iM hi0 x ρ e hkap hnk hinj a (fun s hs ↦ h s (List.mem_append_left _ hs)),
      aliSub_val φ iM hi0 x ρ e hkap hnk hinj b (fun s hs ↦ h s (List.mem_append_right _ hs))]
  | .mul a b, h => by
    simp only [aliSub, UE.val, map_mul,
      aliSub_val φ iM hi0 x ρ e hkap hnk hinj a (fun s hs ↦ h s (List.mem_append_left _ hs)),
      aliSub_val φ iM hi0 x ρ e hkap hnk hinj b (fun s hs ↦ h s (List.mem_append_right _ hs))]
  | .neg a, h => by
    simp only [aliSub, UE.val, map_neg, aliSub_val φ iM hi0 x ρ e hkap hnk hinj a h]
  | .inv a, h => by
    simp only [aliSub, UE.val, map_inv₀, aliSub_val φ iM hi0 x ρ e hkap hnk hinj a h]
  | .root k a, h => by
    have hm : UE.root k a ∈ e.nodes := h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hr := aliRho_node φ iM e ρ hkap hnk hinj hm
    simpa [aliSub, aliNodeImg, UE.val] using hr
  | .exp a, h => by
    have hm : UE.exp a ∈ e.nodes := h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hr := aliRho_node φ iM e ρ hkap hnk hinj hm
    simpa [aliSub, aliNodeImg, UE.val] using hr
  | .log a, h => by
    have hm : UE.log a ∈ e.nodes := h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hr := aliRho_node φ iM e ρ hkap hnk hinj hm
    simpa [aliSub, aliNodeImg, UE.val] using hr
  | .atan a, h => by
    have hm : UE.atan a ∈ e.nodes := h _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have hr := aliRho_node φ iM e ρ hkap hnk hinj hm
    simp only [aliNodeImg] at hr
    simp only [aliSub, aliAtanImg, UT.kap, UE.val]
    change _ * (aliRho φ iM e ρ UT.kap)⁻¹ * _ = _
    rw [aliRho_kap, hr]
    push_cast
    have h20 : (2 : E') ≠ 0 := two_ne_zero
    field_simp

/-- Existence of a finite differential extension `E' = F(i) ⊇ F` containing `i` (`i² = −1`,
`i′ = 0`), generated over `F` by `i` and agreeing with `ρ UT.kap` when `UT.kap ∈ e.nodes`. -/
lemma ali_exists_ext_i {F : Type} [Field F] [CharZero F] [Differential F]
    (x : F) (ρ : UE → F) (e : UE) (hR : Realizes x ρ e) :
    ∃ (E' : Type) (_ : Field E') (_ : CharZero E') (_ : Differential E')
      (_ : Algebra F E') (_ : DifferentialAlgebra F E') (_ : FiniteDimensional F E')
      (iM : E'), iM ^ 2 = -1 ∧ iM′ = 0 ∧
      (UT.kap ∈ e.nodes → iM = algebraMap F E' (ρ UT.kap)) ∧
      (∀ z : E', ∃ P : F[X], aeval iM P = z) := by
  classical
  by_cases hkm : UT.kap ∈ e.nodes
  · have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : F) := hR.1 2 (.cst (-1)) hkm
    have hi2 : ρ UT.kap ^ 2 = -1 := by rw [hκn]; push_cast; ring
    have hi' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
    have hDA : DifferentialAlgebra F F := ⟨fun _ ↦ rfl⟩
    exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, hDA,
      FiniteDimensional.finiteDimensional_self F, ρ UT.kap, hi2, hi', fun _ ↦ rfl,
      fun z ↦ ⟨Polynomial.C z, aeval_C _ z⟩⟩
  · set P : F[X] := X ^ 2 - Polynomial.C ((-1 : ℚ) : F) with hP
    have hPdeg : P.natDegree = 2 := by rw [hP]; exact natDegree_X_pow_sub_C
    have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hPdeg; omega
    have hPu : ¬IsUnit P := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
    obtain ⟨g, hg, hgP⟩ := WfDvdMonoid.exists_irreducible_factor hPu hP0
    haveI : Fact (Irreducible g) := ⟨hg⟩
    haveI : FiniteDimensional F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
    letI : Differential (AdjoinRoot g) := differentialFiniteDimensional F (AdjoinRoot g)
    haveI hDA : DifferentialAlgebra F (AdjoinRoot g) := differentialAlgebraFiniteDimensional
    haveI hCZ : CharZero (AdjoinRoot g) :=
      charZero_of_injective_algebraMap (algebraMap F (AdjoinRoot g)).injective
    set γ : AdjoinRoot g := AdjoinRoot.root g
    have hγP : aeval γ P = 0 := by
      obtain ⟨q, hq⟩ := hgP
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    have hγ2 : γ ^ 2 = -1 := by
      have e1 : aeval γ P = γ ^ 2 - (algebraMap F (AdjoinRoot g)) ((-1 : ℚ) : F) := by
        rw [hP, map_sub, map_pow, aeval_X, aeval_C]
      rw [e1, map_ratCast, sub_eq_zero] at hγP
      rw [hγP]; push_cast; ring
    have hγ' : γ′ = 0 := by
      apply deriv_eq_zero_of_isAlgebraic
      refine ⟨X ^ 2 - Polynomial.C (-1 : ℚ), fun h0 ↦ ?_, ?_⟩
      · have := congrArg natDegree h0
        rw [natDegree_X_pow_sub_C, natDegree_zero] at this
        omega
      · rw [map_sub, map_pow, aeval_X, aeval_C, hγ2, eq_ratCast]; push_cast; ring
    exact ⟨AdjoinRoot g, inferInstance, hCZ, inferInstance, inferInstance, hDA, inferInstance,
      γ, hγ2, hγ', fun h ↦ absurd h hkm, fun z ↦ by
        obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
        exact ⟨q, AdjoinRoot.aeval_eq q⟩⟩

/-- **`D` applied after rewriting every `atan u` as `(1/(2i)) log((1 + i u)/(1 − i u))`.** -/
def atanLogRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  if aliInj e then D (aliSub e) else none

set_option maxHeartbeats 3200000 in
/-- **Differential-field soundness of `atanLogRun`**: for every `UOK` decider `D`, rewriting
`atan u ↦ (1/(2i)) log((1 + i u)/(1 − i u))` yields a `UOK` decider. -/
theorem atanLogRun_ok (D : UE → Option Bool) (hD : UOK D) : UOK (atanLogRun D) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  classical
  unfold atanLogRun at h
  split_ifs at h with hinjB
  simp only [aliInj, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hinjB
  obtain ⟨⟨⟨n₀, hn₀, hAt0⟩, hnk0⟩, hinj0⟩ := hinjB
  have hnk : ∀ n ∈ e.nodes, n ≠ UT.kap → aliNodeImg n ≠ UT.kap := fun n hn hne ↦ by
    rcases hnk0 n hn with rfl | h2
    · exact absurd rfl hne
    · exact h2
  have hinj : ∀ n₁ ∈ e.nodes, ∀ n₂ ∈ e.nodes, aliNodeImg n₁ = aliNodeImg n₂ → n₁ = n₂ :=
    fun n₁ h₁ n₂ h₂ heq ↦ (hinj0 n₁ h₁ n₂ h₂).resolve_left (not_not.mpr heq)
  obtain ⟨E', iFE, iCZE, iDE, iAE, iDAE, iFin, iM, hi2, hi', hkap, hgenI⟩ :=
    ali_exists_ext_i x ρ e hR
  set φ : F →+* E' := algebraMap F E'
  have hφd : ∀ z : F, (φ z)′ = φ z′ := fun z ↦ deriv_algebraMap z
  have hi0 : iM ≠ 0 := fun h0 ↦ by rw [h0] at hi2; norm_num at hi2
  have h2' : (2 : E')′ = 0 := by
    rw [show (2 : E') = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]
  set x' : E' := φ x
  set ρ' : UE → E' := aliRho φ iM e ρ
  have hx' : x'′ = 1 := by change (φ x)′ = 1; rw [hφd, hx, map_one]
  have hval : ∀ t : UE, (∀ s ∈ t.nodes, s ∈ e.nodes) →
      UE.val x' ρ' (aliSub t) = φ (UE.val x ρ t) :=
    aliSub_val φ iM hi0 x ρ e hkap hnk hinj
  have hR' : Realizes x' ρ' (aliSub e) := by
    refine ⟨fun k b' hm ↦ ?_, fun b' hm ↦ ?_, fun b' hm ↦ ?_, fun b' hm ↦ ?_,
      fun c hm hc1 P hP ↦ ?_⟩
    · rcases aliSub_nodes e _ hm with hkeq | ⟨n, hn, hmeq⟩
      · injection hkeq with hk1 hk2
        subst hk1 hk2
        change (aliRho φ iM e ρ UT.kap) ^ 2 = UE.val x' ρ' (.cst (-1))
        rw [aliRho_kap, hi2]; simp [UE.val]
      · cases n <;> simp only [aliNodeImg] at hmeq <;> try cases hmeq
        rename_i a₀
        have hr := aliRho_node φ iM e ρ hkap hnk hinj hn
        simp only [aliNodeImg] at hr
        change ρ' (.root k (aliSub a₀)) = _ at hr
        rw [hr, ← map_pow, hR.1 k a₀ hn,
          hval a₀ (fun s hs ↦ ali_nodes_sub e (.root k a₀) hn s (List.mem_append_left _ hs))]
    · rcases aliSub_nodes e _ hm with hkeq | ⟨n, hn, hmeq⟩
      · cases hkeq
      · cases n <;> simp only [aliNodeImg] at hmeq <;> try cases hmeq
        rename_i a₀
        have hr := aliRho_node φ iM e ρ hkap hnk hinj hn
        simp only [aliNodeImg] at hr
        change ρ' (.exp (aliSub a₀)) = _ at hr
        obtain ⟨h1, h2⟩ := hR.2.1 a₀ hn
        have hva := hval a₀ (fun s hs ↦ ali_nodes_sub e (.exp a₀) hn s (List.mem_append_left _ hs))
        refine ⟨?_, ?_⟩
        · rw [hr, hva, hφd, hφd, h1, map_mul]
        · rw [hr]; exact (map_ne_zero φ).mpr h2
    · rcases aliSub_nodes e _ hm with hkeq | ⟨n, hn, hmeq⟩
      · cases hkeq
      · cases n <;> simp only [aliNodeImg] at hmeq <;> try cases hmeq
        · rename_i a₀
          have hr := aliRho_node φ iM e ρ hkap hnk hinj hn
          simp only [aliNodeImg] at hr
          change ρ' (.log (aliSub a₀)) = _ at hr
          obtain ⟨h1, h2⟩ := hR.2.2.1 a₀ hn
          have hva := hval a₀
            (fun s hs ↦ ali_nodes_sub e (.log a₀) hn s (List.mem_append_left _ hs))
          refine ⟨?_, ?_⟩
          · rw [hr, hva, hφd, hφd, h1, map_div₀]
          · rw [hva]; exact (map_ne_zero φ).mpr h2
        · rename_i a₀
          have hr := aliRho_node φ iM e ρ hkap hnk hinj hn
          simp only [aliNodeImg] at hr
          change ρ' (.log (aliLogArg (aliSub a₀))) = _ at hr
          obtain ⟨h1, h2⟩ := hR.2.2.2.1 a₀ hn
          have hva := hval a₀
            (fun s hs ↦ ali_nodes_sub e (.atan a₀) hn s (List.mem_append_left _ hs))
          set A : E' := φ (UE.val x ρ a₀) with hAdef
          have hA1 : 1 + A ^ 2 ≠ 0 := by
            intro h0
            apply h2
            apply φ.injective
            rw [map_add, map_one, map_pow, map_zero, ← hAdef, h0]
          have hpq : (1 + iM * A) * (1 - iM * A) = 1 + A ^ 2 := by
            linear_combination (-A ^ 2) * hi2
          have hp : 1 + iM * A ≠ 0 := fun h0 ↦ hA1 (by rw [← hpq, h0, zero_mul])
          have hq : 1 - iM * A ≠ 0 := fun h0 ↦ hA1 (by rw [← hpq, h0, mul_zero])
          have hvarg : UE.val x' ρ' (aliLogArg (aliSub a₀)) = (1 + iM * A) / (1 - iM * A) := by
            simp only [aliLogArg, UT.kap, UE.val, hva]
            change (((1 : ℚ) : E') + aliRho φ iM e ρ UT.kap * A) *
              (((1 : ℚ) : E') + -(aliRho φ iM e ρ UT.kap * A))⁻¹ = _
            rw [aliRho_kap]
            push_cast
            rw [← sub_eq_add_neg, div_eq_mul_inv]
          set w : E' := (1 + iM * A) / (1 - iM * A) with hwdef
          have hw0 : w ≠ 0 := div_ne_zero hp hq
          have hp' : (1 + iM * A)′ = iM * A′ := by
            rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, hi', smul_zero,
              add_zero, smul_eq_mul]
          have hq' : (1 - iM * A)′ = -(iM * A′) := by
            rw [map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz, hi', smul_zero,
              add_zero, smul_eq_mul]
          have hsq : w * (1 - iM * A) = 1 + iM * A := by rw [hwdef, div_mul_cancel₀ _ hq]
          have hd := congrArg (fun z : E' ↦ z′) hsq
          simp only [Derivation.leibniz, smul_eq_mul, hp', hq'] at hd
          have hw' : w′ = (iM * A′ + w * (iM * A′)) / (1 - iM * A) := by
            rw [eq_div_iff hq]; linear_combination hd
          have hG' : (φ (ρ (.atan a₀)))′ = A′ / (1 + A ^ 2) := by
            rw [hφd, h1, map_div₀, map_add, map_one, map_pow, hAdef, ← hφd]
          refine ⟨?_, ?_⟩
          · rw [hr, hvarg, Derivation.leibniz, Derivation.leibniz, hi', h2', hG']
            simp only [smul_eq_mul, mul_zero, add_zero]
            rw [hw', hwdef]
            field_simp
            linear_combination (-2 * A′ * A ^ 2) * hi2
          · rw [hvarg]; exact hw0
    · rcases aliSub_nodes e _ hm with hkeq | ⟨n, hn, hmeq⟩
      · cases hkeq
      · cases n <;> simp [aliNodeImg, aliSub] at hmeq
    · rcases aliSub_nodes e _ hm with hkeq | ⟨n, hn, hmeq⟩
      · cases hkeq
      · cases n <;> simp only [aliNodeImg, aliSub] at hmeq <;> try cases hmeq
        rename_i a₀
        injection hmeq with hk1
        obtain rfl := aliSub_cst a₀ c hk1.symm
        have hr := aliRho_node φ iM e ρ hkap hnk hinj hn
        simp only [aliNodeImg, aliSub] at hr
        change P.eval₂ (algebraMap ℚ E') (aliRho φ iM e ρ (.log (.cst c))) ≠ 0
        rw [hr]
        have e1 : P.eval₂ (algebraMap ℚ E') (φ (ρ (.log (.cst c)))) =
            φ (P.eval₂ (algebraMap ℚ F) (ρ (.log (.cst c)))) := by
          rw [Polynomial.hom_eval₂]
          congr 1
          exact RingHom.ext_rat _ _
        rw [e1]
        exact (map_ne_zero φ).mpr (hR.2.2.2.2 c hn hc1 P hP)
  letI : Differential (constants E') := ⟨0⟩
  haveI hDAc : DifferentialAlgebra (constants E') E' := ⟨fun c ↦ c.2⟩
  have hCc : ∀ c : constants E', c′ = 0 := fun _ ↦ rfl
  haveI hcharC : CharZero (constants E') := ⟨fun a b hab ↦ by
    have := congrArg (fun z : constants E' ↦ (z : E')) hab
    simpa using this⟩
  have hconstc : ∀ z : E', z′ = 0 → z ∈ Set.range (algebraMap (constants E') E') :=
    fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hG' : Gen (constants E') x' ρ' (aliSub e) := by
    intro z
    set M := adjoin (constants E') (insert x' (ρ' '' {t | t ∈ (aliSub e).nodes})) with hM
    have hconstM : ∀ c : E', c′ = 0 → c ∈ M := fun c hc ↦ by
      obtain ⟨c', rfl⟩ := hconstc c hc
      exact M.algebraMap_mem c'
    have hiM : iM ∈ M := hconstM iM hi'
    have h2M : (2 : E') ∈ M := hconstM 2 h2'
    have hnM : ∀ s ∈ (aliSub e).nodes, ρ' s ∈ M := fun s hs ↦
      subset_adjoin _ _ (Or.inr ⟨s, hs, rfl⟩)
    let M₀ : IntermediateField K F :=
      (M.toSubfield.comap φ).toIntermediateField fun c ↦ by
        change φ (algebraMap K F c) ∈ M
        apply hconstM
        rw [hφd, deriv_algebraMap, hC c, map_zero, map_zero]
    have hFM : ∀ w : F, φ w ∈ M := by
      intro w
      have hle : adjoin K (insert x (ρ '' {t | t ∈ e.nodes})) ≤ M₀ := by
        rw [adjoin_le_iff]
        rintro v (rfl | ⟨n, hn, rfl⟩)
        · exact subset_adjoin _ _ (Or.inl rfl)
        · change φ (ρ n) ∈ M
          have hmem' := aliSub_mem e n hn
          have hr := aliRho_node φ iM e ρ hkap hnk hinj hn
          cases n with
          | atan u =>
            simp only at hr
            have hprod : 2 * iM * φ (ρ (.atan u)) ∈ M := by
              rw [← hr]; exact hnM _ hmem'
            have hdiv := div_mem hprod (mul_mem h2M hiM)
            have h20 : (2 : E') ≠ 0 := two_ne_zero
            rwa [show 2 * iM * φ (ρ (.atan u)) / (2 * iM) = φ (ρ (.atan u)) by field_simp] at hdiv
          | _ =>
            simp only at hr
            rw [← hr]; exact hnM _ hmem'
      exact hle (hG w)
    obtain ⟨q, rfl⟩ := hgenI z
    induction q using Polynomial.induction_on with
    | C c => rw [aeval_C]; exact hFM c
    | add q s hq hs => rw [map_add]; exact add_mem hq hs
    | monomial k c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      exact mul_mem ih hiM
  have key := hD (aliSub e) ans h (constants E') E' hCc hconstc x' ρ' hx' hR' hG'
  have hve : UE.val x' ρ' (aliSub e) = φ (UE.val x ρ e) := hval e (fun _ hs ↦ hs)
  rw [hve] at key
  rw [key]
  exact hasElementaryIntegral_elementary_iff (K := E')
    isElementaryExtension_of_finiteDimensional (UE.val x ρ e)

/-! ### Part 2: Variable-change combinator `w = root(k, x)` (`UOK` → `UOK`) -/

/-- **`D` applied in the variable `w = root(k, x)`** (`x = wᵏ`, `dx = k w^{k−1} dw`). -/
def aliRtVarRun (D : UE → Option Bool) (k : ℕ) (e : UE) : Option Bool :=
  (rtSigN k e).bind fun e' ↦
    if rtOK k e.nodes then D (.mul (rtFac k) e') else none

set_option maxHeartbeats 3200000 in
/-- **`aliRtVarRun` preserves `UOK`.** -/
theorem aliRtVarRun_ok (D : UE → Option Bool) (hD : UOK D) (k : ℕ) : UOK (aliRtVarRun D k) := by
  intro e ans h Kc E _ _ _ _ dE _ _ _ hC hconst x ρ hx hR hG
  classical
  unfold aliRtVarRun at h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [rtOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hk, hroot⟩, hinj⟩ := hchk
  set w : E := ρ (.root k .x) with hwd
  have hw : w ^ k = x := hR.1 k .x hroot
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx; exact zero_ne_one hx
  have hw0 : w ≠ 0 := fun h0 ↦ hx0 (by rw [← hw, h0, zero_pow hk.ne'])
  set c : E := (k : E) * w ^ (k - 1) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ hw0)
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun _ ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun a ↦ by
      change c * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE c).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp hz).resolve_left hc0)
  have hw1 : (rescale dE c).deriv w = 1 := by
    have h1 : (w ^ k)′ = 1 := by rw [hw, hx]
    rw [Derivation.leibniz_pow] at h1
    simp only [nsmul_eq_mul, smul_eq_mul] at h1
    rw [hd, hc]; linear_combination h1
  set ρ' : UE → E := rtRho k e.nodes ρ
  have hρn : ∀ n ∈ e.nodes, n ≠ .root k .x → ∀ n', rtSigN k n = some n' → ρ' n' = ρ n :=
    rtRho_spec k e.nodes ρ hinj
  have hvsub : ∀ m : UE, (∀ s ∈ m.nodes, s ∈ e.nodes) → ∀ m',
      rtSigN k m = some m' → UE.val w ρ' m' = UE.val x ρ m := fun m hm m' hs ↦
    rtSigN_val k x w ρ ρ' hw hwd.symm m m' hs fun n hn ↦ hρn n (hm n hn)
  set e'' : UE := .mul (rtFac k) e' with he''
  have hsh : e''.nodes = e'.nodes := by
    simp [he'', UE.nodes, rtFac, pw_x_nodes]
  have hback : ∀ n' ∈ e''.nodes, ∃ n ∈ e.nodes, n ≠ .root k .x ∧ rtSigN k n = some n' :=
    fun n' hn' ↦ rtSigN_nodes k e e' he' n' (hsh ▸ hn')
  have hR' : @Realizes E _ _ (rescale dE c) w ρ' e'' := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun j a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀, -⟩ := rtSigN_root hk hsn
      rw [hρn _ hn hnr _ hsn, hvsub a (fun s hs ↦ ali_nodes_sub e (.root j a) hn s
        (List.mem_append_left _ hs)) a' ha₀]
      exact hRr j a hn
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_exp hk hsn
      have hv := hvsub a (fun s hs ↦ ali_nodes_sub e (.exp a) hn s
        (List.mem_append_left _ hs)) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_log hk hsn
      have hv := hvsub a (fun s hs ↦ ali_nodes_sub e (.log a) hn s
        (List.mem_append_left _ hs)) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRl a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_atan hk hsn
      have hv := hvsub a (fun s hs ↦ ali_nodes_sub e (.atan a) hn s
        (List.mem_append_left _ hs)) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRa a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_log hk hsn
      obtain rfl := rtSigN_cst hk ha₀
      rw [hρn _ hn hnr _ hsn]
      exact hRt q hn hq P hP
  have hG' : UE.Gen Kc w ρ' e'' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hwM : w ∈ adjoin Kc (insert w (ρ' '' {s | s ∈ e''.nodes})) :=
      subset_adjoin Kc _ (Or.inl rfl)
    rintro v (rfl | ⟨n, hn, rfl⟩)
    · rw [← hw]; exact pow_mem hwM k
    · by_cases hnr : n = .root k .x
      · rw [hnr, ← hwd]; exact hwM
      · obtain ⟨n', hsn, hn'⟩ := (rtSigN_nodes_fwd k e e' he' n hn).resolve_left hnr
        rw [← hρn n hn hnr n' hsn]
        exact subset_adjoin Kc _ (Or.inr ⟨n', by rw [hsh]; exact hn', rfl⟩)
  have key := @hD e'' ans h Kc E _ _ _ _ (rescale dE c) hDA _ _ hC hconst' w ρ' hw1 hR' hG'
  have hval : UE.val w ρ' e'' = c * UE.val x ρ e := by
    rw [he'']
    simp only [UE.val, rtFac, val_pw, hvsub e (fun _ hs ↦ hs) e' he', hc]
    push_cast; ring
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0

/-- The orders `k ≥ 2` of roots `root(k, x)` occurring in `e`. -/
def aliRootKs (e : UE) : List ℕ :=
  (e.nodes.filterMap fun s ↦ match s with
    | .root k .x => if 2 ≤ k then some k else none
    | _ => none).eraseDups

/-- Try `aliRtVarRun D k` for a list of orders `ks`. -/
def aliRtVarList (D : UE → Option Bool) : List ℕ → UE → Option Bool
  | [], _ => none
  | k :: ks, e => (aliRtVarRun D k e).orElse fun _ ↦ aliRtVarList D ks e

lemma aliRtVarList_ok (D : UE → Option Bool) (hD : UOK D) :
    ∀ ks : List ℕ, UOK (aliRtVarList D ks)
  | [] => fun _ _ h ↦ by cases h
  | k :: ks => (aliRtVarRun_ok D hD k).orElse (aliRtVarList_ok D hD ks)

/-- Try `aliRtVarRun D k` for every `root(k, x)` node of `e`. -/
def aliRtVarAll (D : UE → Option Bool) (e : UE) : Option Bool :=
  aliRtVarList D (aliRootKs e) e

theorem aliRtVarAll_ok (D : UE → Option Bool) (hD : UOK D) : UOK (aliRtVarAll D) :=
  fun e₀ ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    aliRtVarList_ok D hD (aliRootKs e₀) e₀ ans h K' F' hC hc x ρ hx hR hG

/-! ### Part 3: Height-three logarithmic towers over `ℚ(i)` (`primExp`, `nestedLog`, `primHexp`) -/

/-- A rational expression in `x` over `ℚ(κ)` (`κ = rκ`), with non-zero denominator. -/
def aliRatK (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ : UE) :
    UE → Option (CPoly (NFC.NF f) × CPoly (NFC.NF f))
  | .x => some ([0, 1], [1])
  | .cst q => some ([((q : ℚ) : NFC.NF f)], [1])
  | .add a b =>
    (aliRatK f rκ a).bind fun p ↦ (aliRatK f rκ b).map fun q ↦
      (CPoly.add (CPoly.mul p.1 q.2) (CPoly.mul q.1 p.2), CPoly.mul p.2 q.2)
  | .mul a b =>
    (aliRatK f rκ a).bind fun p ↦ (aliRatK f rκ b).map fun q ↦
      (CPoly.mul p.1 q.1, CPoly.mul p.2 q.2)
  | .neg a => (aliRatK f rκ a).map fun p ↦ (CPoly.neg p.1, p.2)
  | .inv a =>
    (aliRatK f rκ a).bind fun p ↦
      if CPoly.isZero p.1 then none else some (p.2, p.1)
  | .root n a => if UE.root n a = rκ then some ([NFC.mk f [0, 1]], [1]) else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

private lemma ali_isZero_one {R : Type*} [Field R] [DecidableEq R] :
    CPoly.isZero ([1] : CPoly R) = false := by
  rw [Bool.eq_false_iff]
  intro hz
  have h1 : toPoly ([1] : CPoly R) = 0 := (CPoly.isZero_iff _).mp hz
  simp [CPoly.toPoly] at h1

private lemma ali_isZero_mul_false {R : Type*} [Field R] [DecidableEq R] {p q : CPoly R}
    (hp : CPoly.isZero p = false) (hq : CPoly.isZero q = false) :
    CPoly.isZero (CPoly.mul p q) = false := by
  rw [Bool.eq_false_iff]
  intro hz
  have h0 : toPoly (CPoly.mul p q) = 0 := (CPoly.isZero_iff _).mp hz
  rw [toPoly_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · rw [(CPoly.isZero_iff _).mpr h0] at hp; cases hp
  · rw [(CPoly.isZero_iff _).mpr h0] at hq; cases hq

lemma aliRatK_den (f : CPoly ℚ) [Fact (Irreducible (toPoly f))] (rκ : UE) :
    ∀ (u : UE) (p : CPoly (NFC.NF f) × CPoly (NFC.NF f)),
      aliRatK f rκ u = some p → CPoly.isZero p.2 = false
  | .x, p, h => by obtain rfl := Option.some.inj h; exact ali_isZero_one
  | .cst _, p, h => by obtain rfl := Option.some.inj h; exact ali_isZero_one
  | .add a b, p, h => by
    simp only [aliRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ali_isZero_mul_false (aliRatK_den f rκ a p₁ h₁) (aliRatK_den f rκ b p₂ h₂)
  | .mul a b, p, h => by
    simp only [aliRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ali_isZero_mul_false (aliRatK_den f rκ a p₁ h₁) (aliRatK_den f rκ b p₂ h₂)
  | .neg a, p, h => by
    simp only [aliRatK] at h
    obtain ⟨p₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    exact aliRatK_den f rκ a p₁ h₁
  | .inv a, p, h => by
    simp only [aliRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    simpa using hz
  | .root n a, p, h => by
    simp only [aliRatK] at h
    split_ifs at h
    obtain rfl := Option.some.inj h; exact ali_isZero_one
  | .exp _, _, h => by cases h
  | .log _, _, h => by cases h
  | .atan _, _, h => by cases h

lemma ali_eval₂_ne_zero {R E : Type*} [Field R] [DecidableEq R] [CharZero R] [Differential R]
    [Field E] [Differential E] [CharZero E] (h0 : ∀ r : R, r′ = 0)
    (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1)
    {p : CPoly R} (hp : CPoly.isZero p = false) :
    eval₂ ι x (toPoly p) ≠ 0 := by
  intro hev
  have hp0 : toPoly p = 0 := Tower.transc_x h0 ι hι x hx (toPoly p) hev
  rw [(CPoly.isZero_iff p).mpr hp0] at hp
  cases hp

lemma aliRatK_val {E : Type*} [Field E] [CharZero E] [Differential E] (f : CPoly ℚ)
    [Fact (Irreducible (toPoly f))] (rκ : UE) (ρ : UE → E) (ι : NFC.NF f →+* E)
    (hιg : ι (NFC.mk f [0, 1]) = ρ rκ) (hιc : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) :
    ∀ (u : UE) (p : CPoly (NFC.NF f) × CPoly (NFC.NF f)),
      aliRatK f rκ u = some p →
      UE.val x ρ u = eval₂ ι x (toPoly p.1) / eval₂ ι x (toPoly p.2)
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, CPoly.toPoly]
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, CPoly.toPoly]
  | .add a b, p, h => by
    letI : Differential (NFC.NF f) := ⟨0⟩
    simp only [aliRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    have hd₁ := ali_eval₂_ne_zero (fun _ ↦ rfl) ι hιc x hx (aliRatK_den f rκ a p₁ h₁)
    have hd₂ := ali_eval₂_ne_zero (fun _ ↦ rfl) ι hιc x hx (aliRatK_den f rκ b p₂ h₂)
    rw [UE.val, aliRatK_val f rκ ρ ι hιg hιc x hx a p₁ h₁,
      aliRatK_val f rκ ρ ι hιg hιc x hx b p₂ h₂, toPoly_add, toPoly_mul, toPoly_mul, toPoly_mul,
      eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul]
    field_simp
  | .mul a b, p, h => by
    simp only [aliRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, aliRatK_val f rκ ρ ι hιg hιc x hx a p₁ h₁,
      aliRatK_val f rκ ρ ι hιg hιc x hx b p₂ h₂, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul,
      mul_div_mul_comm]
  | .neg a, p, h => by
    simp only [aliRatK] at h
    obtain ⟨p₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [UE.val, aliRatK_val f rκ ρ ι hιg hιc x hx a p₁ h₁, toPoly_neg, eval₂_neg, neg_div]
  | .inv a, p, h => by
    simp only [aliRatK] at h
    obtain ⟨p₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    rw [UE.val, aliRatK_val f rκ ρ ι hιg hιc x hx a p₁ h₁, inv_div]
  | .root n a, p, h => by
    simp only [aliRatK] at h
    split_ifs at h with heq
    obtain rfl := Option.some.inj h
    rw [UE.val, heq, ← hιg]
    simp [CPoly.toPoly]
  | .exp _, _, h => by cases h
  | .log _, _, h => by cases h
  | .atan _, _, h => by cases h

/-- Decision in `ℚ(i)(x)(exp a₁)(log u₂)` (`Tower3Spec.primExp`). -/
def aliPrimExpK (a1 u2 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp a1, .log u2] then
      (polyK fIae UT.kap a1).bind fun p ↦
      (toMEkp UT.kap (.exp a1) (.exp a1) u2).bind fun tU ↦
        let cs : ℕ → NFC.NF fIae := fun _ ↦ NFC.mk fIae [0, 1]
        let WU := Tower.logCodeW (Tower.expW p) cs tU
        if (Tower.Tower3Spec.primExp p WU.1 WU.2).certs then
          (toMEkp UT.kap (.exp a1) (.log u2) e).map fun t ↦
            Tower.decide3 (.primExp p WU.1 WU.2) cs t
        else none
    else none
  else none

/-- Decision in `ℚ(i)(x)(log u₁)(log u₂)` (`u₁ ∈ ℚ(i)(x)`, `Tower3Spec.nestedLog`). -/
def aliNestedLogK (u1 u2 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .log u1, .log u2] then
      (aliRatK fIae UT.kap u1).bind fun ND ↦
        let En₁ := CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
          (CPoly.mul ND.1 (CPoly.deriv ND.2))
        let Ed₁ := CPoly.mul ND.1 ND.2
        if !CPoly.isZero En₁ && !CPoly.isZero Ed₁ then
          (toMEkp UT.kap (.log u1) (.log u1) u2).bind fun tU ↦
            let cs : ℕ → NFC.NF fIae := fun _ ↦ NFC.mk fIae [0, 1]
            let Iη₁ := CPoly.integrateRational En₁ Ed₁
            let WU := Tower.logCodeW [(En₁, Ed₁)] cs tU
            if (Tower.Tower3Spec.nestedLog En₁ Ed₁ Iη₁ WU.1 WU.2).certs then
              (toMEkp UT.kap (.log u1) (.log u2) e).map fun t ↦
                Tower.decide3 (.nestedLog En₁ Ed₁ Iη₁ WU.1 WU.2) cs t
            else none
        else none
    else none
  else none

/-- Decision in `ℚ(i)(x)(exp h₁)(log u₂)` (`h₁ ∈ ℚ(i)(x)`, `Tower3Spec.primHexp`). -/
def aliPrimHexpK (h1 u2 e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if nodesIn e [UT.kap, .exp h1, .log u2] then
      (aliRatK fIae UT.kap h1).bind fun ND ↦
        let num := CPoly.trim (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
          (CPoly.mul ND.1 (CPoly.deriv ND.2)))
        let den := CPoly.trim (CPoly.mul ND.2 ND.2)
        let g := CPoly.trim (CPoly.egcd num den).1
        let Hn := CPoly.trim (CPoly.divMod num g).1
        let Hd := CPoly.trim (CPoly.divMod den g).1
        let μ := CPoly.findMu (CPoly.simplePart Hd) (CPoly.residuePolyW Hn Hd)
        if !CPoly.isZero Hd &&
            CPoly.isZero (CPoly.sub (CPoly.mul Hn den) (CPoly.mul num Hd)) then
          (toMEkp UT.kap (.exp h1) (.exp h1) u2).bind fun tU ↦
            let cs : ℕ → NFC.NF fIae := fun _ ↦ NFC.mk fIae [0, 1]
            let WU := Tower.logCodeW (Tower.hexpW Hn Hd) cs tU
            if (Tower.Tower3Spec.primHexp Hn Hd μ WU.1 WU.2).certs then
              (toMEkp UT.kap (.exp h1) (.log u2) e).map fun t ↦
                Tower.decide3 (.primHexp Hn Hd μ WU.1 WU.2) cs t
            else none
        else none
    else none
  else none

section TowerKSpec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

private lemma ali_gen3 (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (e n₁ n₂ : UE)
    (hsub : ∀ s ∈ e.nodes, s ∈ [UT.kap, n₁, n₂]) (hκ' : (ρ UT.kap)′ = 0) (hG : Gen Kc x ρ e) :
    ∀ z : E, z ∈ Subfield.closure (({x, ρ n₁, ρ n₂} : Set E) ∪ {c : E | c′ = 0}) := by
  intro z
  have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
      insert x (ρ '' {s | s ∈ e.nodes})) := hG z
  refine Subfield.closure_le.mpr ?_ hz
  rintro w (⟨k, rfl⟩ | hwx | ⟨s, hs, rfl⟩)
  · refine Subfield.subset_closure (Or.inr ?_)
    change (algebraMap Kc E k)′ = 0
    rw [deriv_algebraMap, hC, map_zero]
  · rw [hwx]; exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
  · rcases List.mem_cons.mp (hsub s hs) with rfl | h2
    · exact Subfield.subset_closure (Or.inr hκ')
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · rw [List.mem_singleton.mp h3]
        exact Subfield.subset_closure
          (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))

set_option maxHeartbeats 1600000 in
theorem aliPrimExpK_spec (a1 u2 e : UE) (ans : Bool) (h : aliPrimExpK a1 u2 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold aliPrimExpK at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tU, htU, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp at h
  split_ifs at h with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) (hmem UT.kap List.mem_cons_self)
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; push_cast at hκn; linear_combination hκn
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  have hτ₁ := hR.2.1 a1 (hmem _ (by simp))
  have hL₂ := hR.2.2.1 u2 (hmem _ (by simp))
  have ht₁ : (ρ (.exp a1))′ = eval₂ ι x (derivative (toPoly p)) * ρ (.exp a1) := by
    rw [hτ₁.1, polyK_val x ρ fIae UT.kap ι hιg a1 p hp, deriv_eval₂_const ι hιc x hx]
  have hvu : tU.ev (Tower.envA ι x (ρ (.exp a1)) fun _ ↦ NFC.mk fIae [0, 1]) = UE.val x ρ u2 :=
    toMEkp_val x ρ UT.kap (.exp a1) (.exp a1) _ rfl rfl rfl hιg u2 tU htU
  have ht₂ : (ρ (.log u2))′ =
      (tU.ev (Tower.envA ι x (ρ (.exp a1)) fun _ ↦ NFC.mk fIae [0, 1]))′ /
        tU.ev (Tower.envA ι x (ρ (.exp a1)) fun _ ↦ NFC.mk fIae [0, 1]) := by
    rw [hvu]; exact hL₂.1
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  have key := Tower.decide3_primExp_code (R := NFC.NF fIae) (L := E) (fun _ ↦ rfl) p _ tU hcert
    ι x (ρ (.exp a1)) (ρ (.log u2)) hιc hx ht₁ hτ₁.2 ht₂
    (ali_gen3 hC x ρ e (.exp a1) (.log u2) hsub hκ' hG) t
  rw [toMEkp_val x ρ UT.kap _ _ _ rfl rfl rfl hιg e t ht] at key
  exact key.symm

set_option maxHeartbeats 1600000 in
theorem aliNestedLogK_spec (u1 u2 e : UE) (ans : Bool) (h : aliNestedLogK u1 u2 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold aliNestedLogK at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp at h
  split_ifs at h with hne
  obtain ⟨tU, htU, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) (hmem UT.kap List.mem_cons_self)
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; push_cast at hκn; linear_combination hκn
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  have hL₁ := hR.2.2.1 u1 (hmem _ (by simp))
  have hL₂ := hR.2.2.1 u2 (hmem _ (by simp))
  have hvu₁ := aliRatK_val fIae UT.kap ρ ι hιg hιc x hx u1 ND hND
  have hD₁0 := ali_eval₂_ne_zero (fun _ ↦ rfl) ι hιc x hx (aliRatK_den fIae UT.kap u1 ND hND)
  have hN₁0 : eval₂ ι x (toPoly ND.1) ≠ 0 := fun h0 ↦ hL₁.2 (by rw [hvu₁, h0, zero_div])
  have ht₁ : (ρ (.log u1))′ =
      eval₂ ι x (toPoly (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
        (CPoly.mul ND.1 (CPoly.deriv ND.2)))) /
      eval₂ ι x (toPoly (CPoly.mul ND.1 ND.2)) := by
    rw [hL₁.1, hvu₁, Derivation.leibniz_div, deriv_eval₂_const ι hιc x hx,
      deriv_eval₂_const ι hιc x hx, toPoly_sub, toPoly_mul, toPoly_mul, toPoly_mul,
      toPoly_deriv, toPoly_deriv, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_mul]
    simp only [smul_eq_mul]
    field_simp
  have hvu₂ : tU.ev (Tower.envA ι x (ρ (.log u1)) fun _ ↦ NFC.mk fIae [0, 1]) = UE.val x ρ u2 :=
    toMEkp_val x ρ UT.kap (.log u1) (.log u1) _ rfl rfl rfl hιg u2 tU htU
  have ht₂ : (ρ (.log u2))′ =
      (tU.ev (Tower.envA ι x (ρ (.log u1)) fun _ ↦ NFC.mk fIae [0, 1]))′ /
        tU.ev (Tower.envA ι x (ρ (.log u1)) fun _ ↦ NFC.mk fIae [0, 1]) := by
    rw [hvu₂]; exact hL₂.1
  have key := Tower.decide3_nestedLog_code (R := NFC.NF fIae) (L := E) (fun _ ↦ rfl) _ _ _ _ tU
    hcert ι x (ρ (.log u1)) (ρ (.log u2)) hιc hx ht₁ ht₂
    (ali_gen3 hC x ρ e (.log u1) (.log u2) hsub hκ' hG) t
  rw [toMEkp_val x ρ UT.kap _ _ _ rfl rfl rfl hιg e t ht] at key
  exact key.symm

set_option maxHeartbeats 1600000 in
theorem aliPrimHexpK_spec (h1 u2 e : UE) (ans : Bool) (h : aliPrimHexpK h1 u2 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold aliPrimHexpK at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨ND, hND, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp at h
  split_ifs at h with hchk
  obtain ⟨tU, htU, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨hHd0, hcross⟩ := hchk
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) (hmem UT.kap List.mem_cons_self)
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; push_cast at hκn; linear_combination hκn
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  have hτ₁ := hR.2.1 h1 (hmem _ (by simp))
  have hL₂ := hR.2.2.1 u2 (hmem _ (by simp))
  have hvh₁ := aliRatK_val fIae UT.kap ρ ι hιg hιc x hx h1 ND hND
  have hD₁0 := ali_eval₂_ne_zero (fun _ ↦ rfl) ι hιc x hx (aliRatK_den fIae UT.kap h1 ND hND)
  set num := CPoly.trim (CPoly.sub (CPoly.mul (CPoly.deriv ND.1) ND.2)
    (CPoly.mul ND.1 (CPoly.deriv ND.2)))
  set den := CPoly.trim (CPoly.mul ND.2 ND.2)
  set g := CPoly.trim (CPoly.egcd num den).1
  set Hn := CPoly.trim (CPoly.divMod num g).1
  set Hd := CPoly.trim (CPoly.divMod den g).1
  have hHdE := ali_eval₂_ne_zero (fun _ ↦ rfl) ι hιc x hx hHd0
  have hdenE : eval₂ ι x (toPoly den) ≠ 0 := by
    rw [toPoly_trim, toPoly_mul, eval₂_mul]; exact mul_ne_zero hD₁0 hD₁0
  have hcrP := (CPoly.isZero_iff _).mp hcross
  have hcrE : eval₂ ι x (toPoly Hn) * eval₂ ι x (toPoly den) =
      eval₂ ι x (toPoly num) * eval₂ ι x (toPoly Hd) := by
    have := congrArg (eval₂ ι x) hcrP
    rw [toPoly_sub, toPoly_mul, toPoly_mul, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_zero] at this
    exact sub_eq_zero.mp this
  have hderh : (UE.val x ρ h1)′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) := by
    have h1 : (UE.val x ρ h1)′ = eval₂ ι x (toPoly num) / eval₂ ι x (toPoly den) := by
      rw [hvh₁, Derivation.leibniz_div, deriv_eval₂_const ι hιc x hx,
        deriv_eval₂_const ι hιc x hx, toPoly_trim, toPoly_trim, toPoly_sub, toPoly_mul,
        toPoly_mul, toPoly_mul, toPoly_deriv, toPoly_deriv, eval₂_sub, eval₂_mul, eval₂_mul,
        eval₂_mul]
      simp only [smul_eq_mul]; field_simp
    rw [h1, div_eq_div_iff hdenE hHdE]
    exact hcrE.symm
  have ht₁ : (ρ (.exp h1))′ = eval₂ ι x (toPoly Hn) / eval₂ ι x (toPoly Hd) * ρ (.exp h1) := by
    rw [hτ₁.1, hderh]
  have hvu₂ : tU.ev (Tower.envA ι x (ρ (.exp h1)) fun _ ↦ NFC.mk fIae [0, 1]) = UE.val x ρ u2 :=
    toMEkp_val x ρ UT.kap (.exp h1) (.exp h1) _ rfl rfl rfl hιg u2 tU htU
  have ht₂ : (ρ (.log u2))′ =
      (tU.ev (Tower.envA ι x (ρ (.exp h1)) fun _ ↦ NFC.mk fIae [0, 1]))′ /
        tU.ev (Tower.envA ι x (ρ (.exp h1)) fun _ ↦ NFC.mk fIae [0, 1]) := by
    rw [hvu₂]; exact hL₂.1
  have key := Tower.decide3_primHexp_code (R := NFC.NF fIae) (L := E) (fun _ ↦ rfl) Hn Hd _ _ tU
    hcert ι x (ρ (.exp h1)) (ρ (.log u2)) hιc hx ht₁ hτ₁.2 ht₂
    (ali_gen3 hC x ρ e (.exp h1) (.log u2) hsub hκ' hG) t
  rw [toMEkp_val x ρ UT.kap _ _ _ rfl rfl rfl hιg e t ht] at key
  exact key.symm

end TowerKSpec

/-- Logarithm nodes of `e`. -/
def aliLogNodes (e : UE) : List UE :=
  (e.nodes.filterMap fun s ↦ match s with | .log u => some u | _ => none).eraseDups

/-- Dispatch among `aliPrimExpK`, `aliPrimHexpK`, and `aliNestedLogK` from the nodes of `e`. -/
def aliLogTowerKDecide (e : UE) : Option Bool :=
  match expNodes e, aliLogNodes e with
  | [.exp a1], [u2] => (aliPrimExpK a1 u2 e).orElse fun _ ↦ aliPrimHexpK a1 u2 e
  | [], [u1, u2] => (aliNestedLogK u1 u2 e).orElse fun _ ↦ aliNestedLogK u2 u1 e
  | _, _ => none

theorem aliLogTowerKDecide_ok : UOK aliLogTowerKDecide := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold aliLogTowerKDecide at h
  split at h
  · rename_i a1 u2 _ _
    cases h1 : aliPrimExpK a1 u2 e with
    | some b =>
      rw [h1] at h; obtain rfl := Option.some.inj h
      exact aliPrimExpK_spec a1 u2 e _ h1 hC x ρ hx hR hG
    | none =>
      rw [h1] at h
      exact aliPrimHexpK_spec a1 u2 e ans h hC x ρ hx hR hG
  · rename_i u1 u2 _ _
    cases h1 : aliNestedLogK u1 u2 e with
    | some b =>
      rw [h1] at h; obtain rfl := Option.some.inj h
      exact aliNestedLogK_spec u1 u2 e _ h1 hC x ρ hx hR hG
    | none =>
      rw [h1] at h
      exact aliNestedLogK_spec u2 u1 e ans h hC x ρ hx hR hG
  · cases h

/-- Combined base decider after `atan ↦ (1/(2i)) log(...)`: height-three `ℚ(i)` log towers, then
any `UOK` decider `D` (such as `twrRead (chainC search cert)` for radical/curve towers over
`ℚ(i)`). -/
def aliAfterLogDecideG (D : UE → Option Bool) (e : UE) : Option Bool :=
  (aliLogTowerKDecide e).orElse fun _ ↦ D e

theorem aliAfterLogDecideG_ok (D : UE → Option Bool) (hD : UOK D) :
    UOK (aliAfterLogDecideG D) :=
  aliLogTowerKDecide_ok.orElse hD

/-- **Parameterized `atan`-as-logarithm over `ℚ(i)` decision procedure**: tries the fast
height-three `ℚ(i)` log-tower decider (`aliLogTowerKDecide`) first across direct `atanLogRun`,
`w = root(k, x)` (`atan(exp x)/√x`, `x^{1/4} atan(log x)`), and `u = log x`, then falls back to
the full `D` (`chainC search cert` / `twrRead`) for radical and curve towers over `ℚ(i)`. -/
def uDecideAtanLogIG (D : UE → Option Bool) (e : UE) : Option Bool :=
  let fast := atanLogRun aliLogTowerKDecide
  let full := atanLogRun (aliAfterLogDecideG D)
  (((((fast e).orElse fun _ ↦ aliRtVarAll fast e).orElse fun _ ↦ uDecideLGw fast e).orElse
    fun _ ↦ full e).orElse fun _ ↦ aliRtVarAll full e).orElse fun _ ↦ uDecideLGw full e

theorem uDecideAtanLogIG_ok (D : UE → Option Bool) (hD : UOK D) :
    UOK (uDecideAtanLogIG D) := by
  have hf : UOK (atanLogRun aliLogTowerKDecide) := atanLogRun_ok _ aliLogTowerKDecide_ok
  have hd : UOK (atanLogRun (aliAfterLogDecideG D)) :=
    atanLogRun_ok _ (aliAfterLogDecideG_ok D hD)
  exact ((((hf.orElse (aliRtVarAll_ok _ hf)).orElse (uDecideLGw_ok _ hf)).orElse hd).orElse
    (aliRtVarAll_ok _ hd)).orElse (uDecideLGw_ok _ hd)

/-- **`atan`-as-logarithm over `ℚ(i)` decision procedure** (with `twrRead (chainC ...)` default). -/
def uDecideAtanLogI (e : UE) : Option Bool :=
  uDecideAtanLogIG (twrRead (chainC (fun _ _ _ ↦ none) (fun _ ↦ none))) e

/-- **`uDecideAtanLogI` is a certified `UOK` decider.** -/
theorem uDecideAtanLogI_ok : UOK uDecideAtanLogI :=
  uDecideAtanLogIG_ok _ (twrRead_ok _ (chainC_ok _ _))

end Uni
