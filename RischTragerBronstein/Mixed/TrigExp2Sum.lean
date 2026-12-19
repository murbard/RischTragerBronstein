import RischTragerBronstein.Mixed.UnifiedTrigEPLog
import RischTragerBronstein.Mixed.UnifiedExpSumBase
import RischTragerBronstein.Mixed.UnifiedPadK
import RischTragerBronstein.Computable.RDENonCancelExpBound
import RischTragerBronstein.RDE.ExpArgConstants

/-!
# Sums of exponentials and sines/cosines over a height-2 exponential base `ℚ(i)(x, v₁, v₂)` (a173)

For `c005 = sin(exp(exp x)) cos x` (not elementary) and its elementary counterparts such as
`cos(exp(exp x)) eˣ exp(exp x) sin x + sin(exp(exp x)) cos x`, the reading `PE.trigNestUE`
produces a Laurent polynomial in the top exponentials `tⱼ = exp(i rⱼ)` (`rⱼ ∈ ℚ[x, v₁, v₂]`)
with coefficients in `ℚ(i)(x, v₁)[v₂]`, over the two-level real exponential base
`v₁ = exp(a₁(x))` (`a₁ ∈ ℚ[x]` non-constant) and `v₂ = exp(a₂(x, v₁))` (`a₂ ∈ ℚ[x, v₁]` of
degree `≥ 1` in `v₁`, so `lv₂ = a₂′ ∉ C(x)`).

1. **Transcendence and `BaseOK` on `Fl x [v₂, v₁]`**:
   * `transcendental_exp2Base`: `v₂` is transcendental over `Fl x [v₁]` (`hom_expBase`);
   * `ev3_inj`, `kappa_zero_SQ3`: `x`, `v₁`, `v₂` are algebraically independent over `ℚ`, so
     `i · s = q` with `s, q ∈ ℚ[x, v₁, v₂]` forces `s = 0` and `q = 0`;
   * `hom_exp2Base`: `e′ = (i · s) e` (`s ∈ ℚ[x, v₁, v₂] \ {0}`) has no non-zero solution in
     `Fl x [v₂, v₁]`.
2. **Splitting and polynomial RDE over `C(x, v₁)[v₂]`**:
   * By `Differential.XB.liou_split_dep` (`Mixed/ExpSumBase.lean`), a Liouville form for a sum
     `∑ₖ Aₖ t^{eₖ}` with pairwise distinct characters `χₖ` yields `y ∈ Fl x [v₂, v₁]` solving
     `y′ + χₖ y = Aₖ` for every term with `χₖ ≠ 0`.
   * When `Aₖ ∈ C(x, v₁)[v₂]` and `deg_{v₂}(χₖ) ≥ 1`: `rde_denominator_exp_poly` (`m = 0`,
     `D₁ = 1`) + `exp_arg_no_new_constants` + `kappa_zero_SQ3` force `y` to be a polynomial in
     `v₂`, where `GPoly.rdeNC` (`rdeNC_sound`, `rdeNC_complete`) is both sound and complete.
3. **`Uni.xe2Decide`** (`xe2Decide_ok : UOK xe2Decide`): returns `some true` when every term has
   an explicit antiderivative in the field, and `some false` when the characters are pairwise
   distinct and some term with `deg_{v₂}(χₖ) ≥ 1` has no solution in `GPoly.rdeNC`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP

section Base2

variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

lemma deriv_intCast_zero {L : Type*} [Field L] [CharZero L] [Differential L] (n : ℤ) :
    (n : L)′ = 0 := by
  have hq : (n : L) = ((n : ℚ) : L) := by simp
  rw [hq, Differential.deriv_ratCast_L]

lemma not_int_mul_mem_Fl0 (x lv₂ : E) (hlv₂ : lv₂ ∉ (Fl x [] : Set E))
    (n : ℤ) (hn : n ≠ 0) : (n : E) * lv₂ ∉ (Fl x [] : Set E) := by
  intro hmem
  apply hlv₂
  have hn0 : (n : E) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hc : (n : E)⁻¹ ∈ Fl x [] :=
    inv_mem (const_mem_Fl x [] (deriv_intCast_zero n))
  have h1 := mul_mem hc hmem
  rwa [inv_mul_cancel_left₀ hn0] at h1

/-- `v₂ = exp(a₂(x, v₁))` with `lv₂ = a₂′ ∉ C(x)` is transcendental over `C(x)(v₁)`. -/
lemma transcendental_exp2Base (x : E) (hx : x′ = 1) (v₁ lv₁ : E) (hv₁0 : v₁ ≠ 0)
    (hv₁ : v₁′ = lv₁ * v₁) (hl₁ : lv₁ ∈ PX x) (hl₁0 : lv₁ ≠ 0)
    (hlp₁ : ∃ p ∈ PX x, p′ = lv₁) (v₂ lv₂ : E) (hv₂0 : v₂ ≠ 0) (hv₂ : v₂′ = lv₂ * v₂)
    (hl₂ : lv₂ ∈ PXV x v₁) (hl₂_out : lv₂ ∉ (Fl x [] : Set E)) :
    Transcendental (Fl x [v₁]) v₂ := by
  have hgen₁ : GenP x [(v₁, lv₁)] := fun g hg ↦ by
    rw [List.mem_singleton.mp hg]
    exact ⟨hv₁0, hv₁, hl₁, hlp₁⟩
  have hcl : DerivClosed (Fl x [v₁]) := derivClosed_Fl' x [(v₁, lv₁)] hgen₁ hx
  let _ : Differential (Fl x [v₁]) := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra (Fl x [v₁]) E := differentialAlgebra_of_derivClosed hcl
  have _ : CharZero (Fl x [v₁]) := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
  set η₂ : Fl x [v₁] := ⟨lv₂, PXV_le_Fl x v₁ hl₂⟩
  have hv₂' : v₂′ = algebraMap (Fl x [v₁]) E η₂ * v₂ := hv₂
  refine transcendental_exponential η₂ hv₂0 hv₂' fun n hn b hb ↦ ?_
  have hb' := congrArg Subtype.val hb
  rw [coe_deriv_of_derivClosed] at hb'
  refine Subtype.ext (hom_expBase x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁ ((n : E) * lv₂)
    (mul_mem (natCast_mem _ n) hl₂) (fun k hk ↦ ?_) b.val b.2 ?_)
  · apply not_int_mul_mem_Fl0 x lv₂ hl₂_out (n : ℤ) (by exact_mod_cast hn)
    rw [Int.cast_natCast, hk]
    exact mul_mem (const_mem_Fl x [] (deriv_intCast_zero k)) (PX_le_Fl x [] hl₁)
  · rw [hb']; rfl

/-- `x`, `v₁`, `v₂` are algebraically independent over `ℚ`. -/
lemma ev3_inj (x : E) (hx : x′ = 1) (v₁ lv₁ : E) (hv₁0 : v₁ ≠ 0)
    (hv₁ : v₁′ = lv₁ * v₁) (hl₁ : lv₁ ∈ PX x) (hl₁0 : lv₁ ≠ 0)
    (hlp₁ : ∃ p ∈ PX x, p′ = lv₁) (v₂ lv₂ : E) (hv₂0 : v₂ ≠ 0) (hv₂ : v₂′ = lv₂ * v₂)
    (hl₂ : lv₂ ∈ PXV x v₁) (hl₂_out : lv₂ ∉ (Fl x [] : Set E)) :
    ∀ P : ℚ[X][X][X],
      eval₂ (eval₂RingHom ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v₁) v₂ P = 0 → P = 0 := by
  intro P hP
  have htr := transcendental_exp2Base x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁
    v₂ lv₂ hv₂0 hv₂ hl₂ hl₂_out
  have hinj2 := Uni.ev2_inj x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0
  set ρ₂ : ℚ[X][X] →+* E := eval₂RingHom ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v₁
  have hmem : ∀ q : ℚ[X][X], ρ₂ q ∈ Fl x [v₁] := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add]; exact add_mem hp hr
    | monomial n p =>
      change eval₂ ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v₁ (monomial n p) ∈ Fl x [v₁]
      rw [eval₂_monomial]
      exact mul_mem (Differential.aeval_mem_Fl x [v₁] p)
        (pow_mem (mem_Fl_of_mem x [v₁] (List.mem_singleton_self _)) n)
  let φ : ℚ[X][X] →+* Fl x [v₁] := ρ₂.codRestrict (Fl x [v₁]) hmem
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    exact hinj2 q (congrArg Subtype.val hq)
  have h1 : aeval v₂ (P.map φ) = 0 := by
    have hcomp : (algebraMap (Fl x [v₁]) E).comp φ = ρ₂ := RingHom.ext fun _ ↦ rfl
    rw [aeval_def, eval₂_map, hcomp]
    exact hP
  have h2 : P.map φ = 0 :=
    (transcendental_iff_injective.mp htr) (by rw [h1]; exact (map_zero _).symm)
  exact Polynomial.map_injective φ hφinj (by rw [h2, Polynomial.map_zero])

lemma SQ_three_eval (x v₁ v₂ : E) {z : E} (hz : z ∈ Uni.SQ ({x, v₁, v₂} : Set E)) :
    ∃ P : ℚ[X][X][X],
      eval₂ (eval₂RingHom ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v₁) v₂ P = z := by
  set ρ₂ : ℚ[X][X] →+* E := eval₂RingHom ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v₁
  have h : Uni.SQ ({x, v₁, v₂} : Set E) ≤ (eval₂RingHom ρ₂ v₂).range := by
    rw [Uni.SQ, Subring.closure_le]
    intro w hw
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hw
    rcases hw with (rfl | rfl | rfl) | ⟨q, rfl⟩
    · exact ⟨C (C X), by simp [ρ₂]⟩
    · exact ⟨C X, by simp [ρ₂]⟩
    · exact ⟨X, by simp [ρ₂]⟩
    · exact ⟨C (C (C q)), by simp [ρ₂]⟩
  obtain ⟨P, hP⟩ := h hz
  exact ⟨P, hP⟩

/-- **`i · s = q` with `s, q ∈ ℚ[x, v₁, v₂]` forces `s = 0 ∧ q = 0`**, when `x, v₁, v₂` are
algebraically independent over `ℚ` and `κ² = −1`. -/
lemma kappa_zero_SQ3 (x v₁ v₂ κ : E) (hκ : κ ^ 2 = -1)
    (hinj : ∀ P : ℚ[X][X][X],
      eval₂ (eval₂RingHom ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v₁) v₂ P = 0 → P = 0)
    (s q : E) (hs : s ∈ Uni.SQ ({x, v₁, v₂} : Set E))
    (hq : q ∈ Uni.SQ ({x, v₁, v₂} : Set E)) (h : κ * s = q) : s = 0 ∧ q = 0 := by
  obtain ⟨P, rfl⟩ := SQ_three_eval x v₁ v₂ hs
  obtain ⟨Q, rfl⟩ := SQ_three_eval x v₁ v₂ hq
  set ρ₂ : ℚ[X][X] →+* E := eval₂RingHom ((aeval x : ℚ[X] →ₐ[ℚ] E) : ℚ[X] →+* E) v₁
  have h1 : eval₂ ρ₂ v₂ (P ^ 2 + Q ^ 2) = 0 := by
    rw [eval₂_add, eval₂_pow, eval₂_pow]
    linear_combination (eval₂ ρ₂ v₂ P) ^ 2 * hκ -
      (κ * eval₂ ρ₂ v₂ P + eval₂ ρ₂ v₂ Q) * h
  have hPQ0 : P ^ 2 + Q ^ 2 = 0 := hinj _ h1
  have hQ0 : Q = 0 := by
    by_contra hQn
    have h4 : P ^ 2 = -(Q ^ 2) := eq_neg_of_add_eq_zero_left hPQ0
    have h5 := congrArg leadingCoeff h4
    rw [leadingCoeff_pow, leadingCoeff_neg, leadingCoeff_pow] at h5
    have h6 := congrArg leadingCoeff h5
    rw [leadingCoeff_pow, leadingCoeff_neg, leadingCoeff_pow] at h6
    have h7 := congrArg leadingCoeff h6
    rw [leadingCoeff_pow, leadingCoeff_neg, leadingCoeff_pow] at h7
    have hb : Q.leadingCoeff.leadingCoeff.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hQn))
    have hbp : 0 < Q.leadingCoeff.leadingCoeff.leadingCoeff ^ 2 := by positivity
    have hap := sq_nonneg P.leadingCoeff.leadingCoeff.leadingCoeff
    linarith
  have hP0 : P = 0 := by
    rw [hQ0, zero_pow (by norm_num), add_zero] at hPQ0
    exact sq_eq_zero_iff.mp hPQ0
  rw [hP0, hQ0, eval₂_zero]
  exact ⟨rfl, rfl⟩

lemma SQ3_eval_v2 (x v₁ v₂ : E) {s : E} (hs : s ∈ Uni.SQ ({x, v₁, v₂} : Set E)) :
    ∃ Qs : (Uni.SQ ({x, v₁} : Set E))[X],
      eval₂ (Uni.SQ ({x, v₁} : Set E)).subtype v₂ Qs = s := by
  have h : Uni.SQ ({x, v₁, v₂} : Set E) ≤
      (eval₂RingHom (Uni.SQ ({x, v₁} : Set E)).subtype v₂).range := by
    rw [Uni.SQ, Subring.closure_le]
    intro w hw
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hw
    rcases hw with (hx' | hv1' | hv2') | ⟨q, rfl⟩
    · rw [hx']; exact ⟨C ⟨x, Subring.subset_closure (Or.inl (Or.inl rfl))⟩, by simp⟩
    · rw [hv1']; exact ⟨C ⟨v₁, Subring.subset_closure
        (Or.inl (Or.inr (Set.mem_singleton_iff.mpr rfl)))⟩, by simp⟩
    · rw [hv2']; exact ⟨X, by simp⟩
    · exact ⟨C ⟨(q : E), Subring.subset_closure (Or.inr ⟨q, rfl⟩)⟩, by simp⟩
  obtain ⟨Qs, hQs⟩ := h hs
  exact ⟨Qs, hQs⟩

lemma SQ2_le_PXV (x v₁ : E) {z : E} (hz : z ∈ Uni.SQ ({x, v₁} : Set E)) :
    z ∈ PXV x v₁ := by
  have hle : Uni.SQ ({x, v₁} : Set E) ≤ PXV x v₁ := by
    rw [Uni.SQ, Subring.closure_le]
    intro w hw
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hw
    rcases hw with (hx' | hv1') | ⟨q, rfl⟩
    · rw [hx']; exact PX_le_PXV x v₁ (Subring.subset_closure (Set.mem_insert _ _))
    · rw [hv1']; exact Subring.subset_closure (Set.mem_insert _ _)
    · exact PX_le_PXV x v₁
        (Subring.subset_closure (Set.mem_insert_of_mem _ (Differential.deriv_ratCast_L q)))
  exact hle hz

set_option maxHeartbeats 3200000 in
-- degree comparison and top-coefficient reduction in Fl x [v₂, v₁] = (Fl x [v₁])(v₂)
/-- **No exponential of `i · s` (`s ∈ ℚ[x, v₁, v₂] \ {0}`) in `Fl x [v₂, v₁]`**:
`e′ = (κ * s) * e` forces `e = 0`. -/
theorem hom_exp2Base (x : E) (hx : x′ = 1) (v₁ lv₁ : E) (hv₁0 : v₁ ≠ 0)
    (hv₁ : v₁′ = lv₁ * v₁) (hl₁ : lv₁ ∈ PX x) (hl₁0 : lv₁ ≠ 0)
    (hlp₁ : ∃ p ∈ PX x, p′ = lv₁)
    (v₂ lv₂ : E) (hv₂0 : v₂ ≠ 0) (hv₂ : v₂′ = lv₂ * v₂)
    (hl₁S : lv₁ ∈ Uni.SQ ({x, v₁, v₂} : Set E))
    (hl₂ : lv₂ ∈ PXV x v₁) (hl₂_out : lv₂ ∉ (Fl x [] : Set E))
    (hl₂S : lv₂ ∈ Uni.SQ ({x, v₁, v₂} : Set E))
    (κ : E) (hκ : κ ^ 2 = -1) (hκ' : κ′ = 0)
    (s : E) (hs : s ∈ Uni.SQ ({x, v₁, v₂} : Set E)) (hμ0 : κ * s ≠ 0)
    (e : E) (he : e ∈ Fl x [v₂, v₁]) (h : e′ = (κ * s) * e) : e = 0 := by
  classical
  have hinj3 := ev3_inj x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁ v₂ lv₂ hv₂0 hv₂ hl₂ hl₂_out
  have htr2 := transcendental_exp2Base x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁
    v₂ lv₂ hv₂0 hv₂ hl₂ hl₂_out
  have hgen₁ : GenP x [(v₁, lv₁)] := fun g hg ↦ by
    rw [List.mem_singleton.mp hg]
    exact ⟨hv₁0, hv₁, hl₁, hlp₁⟩
  have hcl : DerivClosed (Fl x [v₁]) := derivClosed_Fl' x [(v₁, lv₁)] hgen₁ hx
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField (constants E) E, M = Fl x [v₁] := ⟨_, rfl⟩
  rw [← hMdef] at hcl htr2
  let _ : Differential M := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
  have hinjM : Function.Injective (aeval v₂ : M[X] →ₐ[M] E) :=
    transcendental_iff_injective.mp htr2
  have hSQM : ∀ a : Uni.SQ ({x, v₁} : Set E), (a : E) ∈ M := fun a ↦ by
    rw [hMdef]; exact PXV_le_Fl x v₁ (SQ2_le_PXV x v₁ a.2)
  let φs : Uni.SQ ({x, v₁} : Set E) →+* M :=
    (Uni.SQ ({x, v₁} : Set E)).subtype.codRestrict M hSQM
  have hφsinj : Function.Injective φs := fun a b hab ↦
    Subtype.ext (congrArg (fun z : M ↦ z.1) hab)
  set η₂ : M := ⟨lv₂, by rw [hMdef]; exact PXV_le_Fl x v₁ hl₂⟩
  set κM : M := ⟨κ, by rw [hMdef]; exact const_mem_Fl x [v₁] hκ'⟩
  have hκ0 : κ ≠ 0 := fun h0 ↦ hμ0 (by rw [h0, zero_mul])
  have hκM0 : κM ≠ 0 := fun h0 ↦ hκ0 (congrArg Subtype.val h0)
  have hw₂ : v₂′ = aeval v₂ (C η₂ * X) := by
    rw [map_mul, aeval_C, aeval_X]; exact hv₂
  obtain ⟨Qs, rfl⟩ := SQ3_eval_v2 x v₁ v₂ hs
  set Qm : M[X] := C κM * Qs.map φs
  have hQmv : aeval v₂ Qm = κ * eval₂ (Uni.SQ ({x, v₁} : Set E)).subtype v₂ Qs := by
    have hcomp : (algebraMap M E).comp φs = (Uni.SQ ({x, v₁} : Set E)).subtype :=
      RingHom.ext fun _ ↦ rfl
    rw [map_mul, aeval_C, aeval_def, eval₂_map, hcomp]
    rfl
  have he' : e ∈ (M⟮v₂⟯ : IntermediateField M E) := by
    have h1 : e ∈ Fl x [v₁] ⊔ (constants E)⟮v₂⟯ := he
    rw [← hMdef, ← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
    exact h1
  obtain ⟨P, D, hPD⟩ := (mem_adjoin_simple_iff M e).mp he'
  by_cases hD0 : aeval v₂ D = 0
  · rw [hPD, hD0, div_zero]
  have hDne : D ≠ 0 := fun h0 ↦ hD0 (by rw [h0, map_zero])
  by_cases hP0 : P = 0
  · rw [hPD, hP0, map_zero, zero_div]
  exfalso
  have hdP := deriv_aeval_eq_implicitDeriv v₂ (C η₂ * X) hw₂ P
  have hdD := deriv_aeval_eq_implicitDeriv v₂ (C η₂ * X) hw₂ D
  let _ : Differential M[X] := polynomialOfDeriv (C η₂ * X)
  have hdeg : ∀ Y : M[X], (implicitDeriv (C η₂ * X) Y).natDegree ≤ Y.natDegree := fun Y ↦
    Tower.natDegree_implicitDeriv_C_mul_X_le η₂ Y
  have hpoly : D * implicitDeriv (C η₂ * X) P - P * implicitDeriv (C η₂ * X) D =
      Qm * P * D := by
    apply hinjM
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, ← hdP, ← hdD, hQmv]
    rw [hPD, Derivation.leibniz_div] at h
    simp only [smul_eq_mul] at h
    field_simp at h
    linear_combination h
  by_cases hd : Qs.natDegree = 0
  · set s₀ : Uni.SQ ({x, v₁} : Set E) := Qs.coeff 0
    have hQsC : Qs = C s₀ := eq_C_of_natDegree_eq_zero hd
    have hs₀ne : (s₀ : E) ≠ 0 := by
      intro h0
      apply hμ0
      rw [hQsC, eval₂_C]
      change κ * (s₀ : E) = 0
      rw [h0, mul_zero]
    have hQmC : Qm = C (κM * φs s₀) := by
      simp only [Qm, hQsC, Polynomial.map_C, ← C_mul]
    set μM : M := κM * φs s₀
    have htop : ∀ Y : M[X], (implicitDeriv (C η₂ * X) Y).coeff Y.natDegree =
        (Y.leadingCoeff)′ + (Y.natDegree : M) * η₂ * Y.leadingCoeff := fun Y ↦ by
      rw [coeff_implicitDeriv_C_mul_X, coeff_natDegree]
      ring
    have hc1 : (D * implicitDeriv (C η₂ * X) P).coeff (D.natDegree + P.natDegree) =
        D.leadingCoeff * ((P.leadingCoeff)′ + (P.natDegree : M) * η₂ * P.leadingCoeff) := by
      rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdeg P), htop, coeff_natDegree]
    have hc2 : (P * implicitDeriv (C η₂ * X) D).coeff (P.natDegree + D.natDegree) =
        P.leadingCoeff * ((D.leadingCoeff)′ + (D.natDegree : M) * η₂ * D.leadingCoeff) := by
      rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdeg D), htop, coeff_natDegree]
    have hc3 : (Qm * P * D).coeff (P.natDegree + D.natDegree) =
        μM * (P.leadingCoeff * D.leadingCoeff) := by
      rw [hQmC, mul_assoc, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,
        coeff_natDegree, coeff_natDegree]
    have hc4 : D.leadingCoeff * (P.leadingCoeff)′ - P.leadingCoeff * (D.leadingCoeff)′ =
        (μM - ((P.natDegree : M) - (D.natDegree : M)) * η₂) *
          (P.leadingCoeff * D.leadingCoeff) := by
      have h0 : (D * implicitDeriv (C η₂ * X) P - P * implicitDeriv (C η₂ * X) D).coeff
          (P.natDegree + D.natDegree) = (Qm * P * D).coeff (P.natDegree + D.natDegree) :=
        congrArg (fun R : M[X] ↦ R.coeff (P.natDegree + D.natDegree)) hpoly
      rw [coeff_sub, hc2, add_comm P.natDegree D.natDegree, hc1,
        add_comm D.natDegree P.natDegree, hc3] at h0
      linear_combination h0
    have hlP : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have hlD : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hDne
    have hy : (P.leadingCoeff / D.leadingCoeff)′ =
        (μM - ((P.natDegree : M) - (D.natDegree : M)) * η₂) *
          (P.leadingCoeff / D.leadingCoeff) := by
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
      linear_combination hc4
    have hyE := congrArg Subtype.val hy
    rw [coe_deriv_of_derivClosed] at hyE
    set m : ℤ := (P.natDegree : ℤ) - (D.natDegree : ℤ)
    have hmulE : ((μM - ((P.natDegree : M) - (D.natDegree : M)) * η₂ : M) : E) =
        κ * (s₀ : E) - (m : E) * lv₂ := by
      change κ * (s₀ : E) - ((P.natDegree : E) - (D.natDegree : E)) * lv₂ =
        κ * (s₀ : E) - (m : E) * lv₂
      push_cast [m]
      rfl
    have hμPXV : κ * (s₀ : E) - (m : E) * lv₂ ∈ PXV x v₁ :=
      sub_mem (mul_mem (PX_le_PXV x v₁ (Subring.subset_closure (Set.mem_insert_of_mem _ hκ')))
        (SQ2_le_PXV x v₁ s₀.2)) (mul_mem (intCast_mem _ m) hl₂)
    have hsub23 : ({x, v₁} : Set E) ⊆ ({x, v₁, v₂} : Set E) := by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
    have hout : ∀ k : ℤ, κ * (s₀ : E) - (m : E) * lv₂ ≠ (k : E) * lv₁ := by
      intro k hk
      have hs₀3 : (s₀ : E) ∈ Uni.SQ ({x, v₁, v₂} : Set E) := Uni.SQ_mono hsub23 s₀.2
      have hq3 : (m : E) * lv₂ + (k : E) * lv₁ ∈ Uni.SQ ({x, v₁, v₂} : Set E) :=
        add_mem (mul_mem (intCast_mem _ m) hl₂S) (mul_mem (intCast_mem _ k) hl₁S)
      have h0 := (kappa_zero_SQ3 x v₁ v₂ κ hκ hinj3 (s₀ : E) _ hs₀3 hq3
        (by linear_combination hk)).1
      exact hs₀ne h0
    have hy0 := hom_expBase x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁ _ hμPXV hout
      (P.leadingCoeff / D.leadingCoeff).val
      (by rw [← hMdef]; exact (P.leadingCoeff / D.leadingCoeff).2)
      (by
        rw [hyE]
        change ((μM - ((P.natDegree : M) - (D.natDegree : M)) * η₂ : M) : E) * _ = _
        rw [hmulE])
    have hy1 : P.leadingCoeff / D.leadingCoeff = 0 := Subtype.ext hy0
    rcases div_eq_zero_iff.mp hy1 with h1 | h1
    · exact hlP h1
    · exact hlD h1
  · have hQd : Qm.natDegree ≠ 0 := by
      rw [natDegree_C_mul hκM0, natDegree_map_eq_of_injective hφsinj]
      exact hd
    have hQ0 : Qm ≠ 0 := fun h0 ↦ hQd (by rw [h0, natDegree_zero])
    have h1 : (Qm * P * D).natDegree = Qm.natDegree + P.natDegree + D.natDegree := by
      rw [natDegree_mul (mul_ne_zero hQ0 hP0) hDne, natDegree_mul hQ0 hP0]
    have h2 : (D * implicitDeriv (C η₂ * X) P - P * implicitDeriv (C η₂ * X) D).natDegree ≤
        P.natDegree + D.natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have := hdeg P; exact natDegree_mul_le.trans (by omega)
      · have := hdeg D; exact natDegree_mul_le.trans (by omega)
    rw [hpoly, h1] at h2
    omega

end Base2

end XB

end Differential

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE Tower

/-! ### Executable codes over `O₂ = (ops₁g (NFC.NF f)).monomial (expW p₁)` -/

section Exec

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

abbrev XE2C1 := GFrac (NFC.NF f)
abbrev XE2C2 := GFrac (XE2C1 f)
abbrev XE2P2 := GPoly (XE2C2 f)

def xe2O1 : COps (XE2C1 f) := ops₁g (NFC.NF f)
def xe2O2 (p₁ : CPoly (NFC.NF f)) : COps (XE2C2 f) := (xe2O1 f).monomial (expW p₁)

def xe2Cst2 (r : NFC.NF f) : XE2C2 f := liftC (xe2O1 f) ([r], [1])
def xe2X2 : XE2C2 f := liftC (xe2O1 f) ([0, 1], [1])
def xe2V1 : XE2C2 f := tC (xe2O1 f)

/-- Compile a rational polynomial `u ∈ ℚ[x, rv₁]` into `GPoly (GFrac R)`. -/
def poly1Of (rv₁ : UE) : UE → Option (GPoly (XE2C1 f))
  | .x => some [([0, 1], [1])]
  | .cst q => some [([(q : NFC.NF f)], [1])]
  | .add a b => (poly1Of rv₁ a).bind fun u ↦ (poly1Of rv₁ b).map (GPoly.add (xe2O1 f) u)
  | .mul a b => (poly1Of rv₁ a).bind fun u ↦ (poly1Of rv₁ b).map (GPoly.mul (xe2O1 f) u)
  | .neg a => (poly1Of rv₁ a).map (GPoly.neg (xe2O1 f))
  | .exp a => if UE.exp a = rv₁ then some [(xe2O1 f).zero, (xe2O1 f).one] else none
  | .inv (.cst q) => if q = 0 then none else some [([(q⁻¹ : NFC.NF f)], [1])]
  | _ => none

/-- Compile a rational expression in `{x, κ, rv₁}` into `XE2C2 f`. -/
def toXE2C2 (p₁ : CPoly (NFC.NF f)) (rv₁ : UE) : UE → Option (XE2C2 f)
  | .x => some (xe2X2 f)
  | .cst q => some (xe2Cst2 f (q : NFC.NF f))
  | .add a b => (toXE2C2 p₁ rv₁ a).bind fun u ↦ (toXE2C2 p₁ rv₁ b).map ((xe2O2 f p₁).add u)
  | .mul a b => (toXE2C2 p₁ rv₁ a).bind fun u ↦ (toXE2C2 p₁ rv₁ b).map ((xe2O2 f p₁).mul u)
  | .neg a => (toXE2C2 p₁ rv₁ a).map (xe2O2 f p₁).neg
  | .inv a => (toXE2C2 p₁ rv₁ a).bind fun u ↦
      if (xe2O2 f p₁).isZero u then none else some ((xe2O2 f p₁).inv u)
  | .root n a => if UE.root n a = UT.kap then some (xe2Cst2 f (NFC.mk f [0, 1])) else none
  | .exp a => if UE.exp a = rv₁ then some (xe2V1 f) else none
  | .log _ | .atan _ => none

/-- Pointwise addition of `UE`-coefficient lists (polynomials in `rv₂` over `ℚ[x, rv₁]`). -/
def addUEPoly : List UE → List UE → List UE
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (.add p q) :: addUEPoly ps qs

/-- Multiplication of `UE`-coefficient lists. -/
def mulUEPoly : List UE → List UE → List UE
  | [], _ => []
  | p :: ps, qs => addUEPoly (qs.map (.mul p)) (.cst 0 :: mulUEPoly ps qs)

/-- Decompose `r ∈ ℚ[x, rv₁, rv₂]` as `∑ₘ cₘ · rv₂^m` with each `kfreeP rv₁ cₘ = true`. -/
def poly2Q (rv₁ rv₂ : UE) : UE → Option (List UE)
  | .x => some [.x]
  | .cst q => some [.cst q]
  | .add a b => (poly2Q rv₁ rv₂ a).bind fun u ↦ (poly2Q rv₁ rv₂ b).map (addUEPoly u)
  | .mul a b => (poly2Q rv₁ rv₂ a).bind fun u ↦ (poly2Q rv₁ rv₂ b).map (mulUEPoly u)
  | .neg a => (poly2Q rv₁ rv₂ a).map (List.map UE.neg)
  | .exp a =>
    if UE.exp a = rv₁ then some [.exp a]
    else if UE.exp a = rv₂ then some [.cst 0, .cst 1]
    else none
  | .inv (.cst q) => if q = 0 then none else some [.cst q⁻¹]
  | _ => none

/-- Option-monadic list map avoiding tail-recursive `List.mapM.loop` in proofs. -/
def xe2MapM {α β : Type*} (g : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => (g a).bind fun b ↦ (xe2MapM g as).map (b :: ·)

/-- Extract `r` from a top trig/exponential node `.exp (.mul UT.kap r)` (or `.mul r UT.kap`),
decompose `r` via `poly2Q`, and compile to `(r_UE, c₀_UE, lCode : XE2P2 f)`. -/
def topNodeInfo (p₁ : CPoly (NFC.NF f)) (w₃ : XE2P2 f) (rv₁ rv₂ : UE) :
    UE → Option (UE × UE × XE2P2 f)
  | .exp (.mul a b) =>
    let r? : Option UE :=
      if a = UT.kap then some b else if b = UT.kap then some a else none
    r?.bind fun r ↦
      (poly2Q rv₁ rv₂ r).bind fun cs ↦
        (xe2MapM (poly1Of f rv₁) cs).map fun cps ↦
          let rCode : XE2P2 f := cps.map fun cp ↦ (cp, [(xe2O1 f).one])
          let O₂ := xe2O2 f p₁
          let dr := GPoly.derivT O₂ w₃ rCode
          let lCode := GPoly.mul O₂ [xe2Cst2 f (NFC.mk f [0, 1])] dr
          (r, cs.headD (.cst 0), lCode)
  | _ => none

/-- Convert one `XT` monomial `(d :: ek, c)` from `xparB rv₁ (rv₂ :: ns) e` into a monomial
`(ek, c · v₂^d)` over `O₂` when `d ≥ 0`. -/
def xtOne2 (p₁ : CPoly (NFC.NF f)) (rv₁ : UE) (s : XT) : Option (List ℤ × XE2P2 f) :=
  match s.1 with
  | [] => none
  | d :: ek =>
    if d < 0 then none
    else
      (toXE2C2 f p₁ rv₁ s.2).map fun c ↦
        (ek, GPoly.monomial (xe2O2 f p₁) d.toNat c)

def xe2Ins (O₂ : COps (XE2C2 f)) (ek : List ℤ) (P : XE2P2 f) :
    List (List ℤ × XE2P2 f) → List (List ℤ × XE2P2 f)
  | [] => [(ek, P)]
  | (e₀, Q) :: rest =>
    if e₀ = ek then (e₀, GPoly.add O₂ Q P) :: rest
    else (e₀, Q) :: xe2Ins O₂ ek P rest

def xe2Grp (O₂ : COps (XE2C2 f)) : List (List ℤ × XE2P2 f) → List (List ℤ × XE2P2 f)
  | [] => []
  | (ek, P) :: rest => xe2Ins f O₂ ek P (xe2Grp O₂ rest)

/-- Integer scalar multiple of a `GPoly` over `O₂`. -/
def xe2ZSmul (O₂ : COps (XE2C2 f)) (z : ℤ) (P : XE2P2 f) : XE2P2 f :=
  GPoly.mul O₂ [xe2Cst2 f (z : NFC.NF f)] P

/-- Character code `∑ⱼ eⱼ · lⱼ`. -/
def xe2Char (O₂ : COps (XE2C2 f)) : List (XE2P2 f) → List ℤ → XE2P2 f
  | [], _ | _, [] => []
  | l :: ls, k :: ks => GPoly.add O₂ (xe2ZSmul f O₂ k l) (xe2Char O₂ ls ks)

/-- Pairwise distinct characters among `terms`. -/
def xe2CharsNodup (O₂ : COps (XE2C2 f)) (ls : List (XE2P2 f)) :
    List (List ℤ × XE2P2 f) → Bool
  | [] => true
  | t :: rest =>
    (rest.all fun u ↦ !GPoly.isZero O₂ (GPoly.sub O₂ (xe2Char f O₂ ls t.1)
      (xe2Char f O₂ ls u.1))) && xe2CharsNodup O₂ ls rest

/-- Elementary check on one non-zero term `(ek, Ak)`: `deg_{v₂} χ ≥ 1` and `rdeNC` finds a
polynomial solution in `v₂`. -/
def xe2TermElem (p₁ : CPoly (NFC.NF f)) (w₃ : XE2P2 f) (ls : List (XE2P2 f))
    (t : List ℤ × XE2P2 f) : Bool :=
  let O₂ := xe2O2 f p₁
  let χ := xe2Char f O₂ ls t.1
  decide (2 ≤ (GPoly.trim O₂ χ).length) &&
    (GPoly.rdeNC O₂ w₃ χ t.2 [O₂.one]).isSome

/-- Non-elementary witness check on one non-zero term `(ek, Ak)`: `deg_{v₂} χ ≥ 1` and
`rdeNC == none`. -/
def xe2TermNonElem (p₁ : CPoly (NFC.NF f)) (w₃ : XE2P2 f) (ls : List (XE2P2 f))
    (t : List ℤ × XE2P2 f) : Bool :=
  let O₂ := xe2O2 f p₁
  let χ := xe2Char f O₂ ls t.1
  decide (2 ≤ (GPoly.trim O₂ χ).length) &&
    (GPoly.rdeNC O₂ w₃ χ t.2 [O₂.one]).isNone

end Exec

/-- Try a candidate pair `(a₁, a₂)` for the two-level real exponential base
`rv₁ = exp a₁`, `rv₂ = exp a₂`. -/
def xe2TryBases (a₁ a₂ e : UE) : Option Bool :=
  let rv₁ := UE.exp a₁
  let rv₂ := UE.exp a₂
  let ns := (expNodes e).filter fun s ↦ !(s == rv₁) && !(s == rv₂)
  if hf : Kron.irredQ fIae = true then
    let _ : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    if decide (UT.kap ∈ e.nodes) && decide (rv₁ ∈ e.nodes) && decide (rv₂ ∈ e.nodes) &&
        decide (rv₁ ≠ rv₂) && !ns.isEmpty &&
        e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = rv₁) ||
          decide (s = rv₂) || decide (s ∈ ns)) &&
        kfreeP .x a₁ && kfreeP rv₁ a₂ then
      (polyK fIae UT.kap a₁).bind fun p₁ ↦
        if CPoly.isZero (CPoly.deriv p₁) then none
        else
          (poly1Of fIae rv₁ a₂).bind fun a₂P ↦
            let η₂P := GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P
            if 2 ≤ (GPoly.trim (xe2O1 fIae) η₂P).length then
              let O₂ := xe2O2 fIae p₁
              let w₃ : XE2P2 fIae := [O₂.zero, (η₂P, [(xe2O1 fIae).one])]
              (xe2MapM (topNodeInfo fIae p₁ w₃ rv₁ rv₂) ns).bind fun infos ↦
                let ls := infos.map fun i ↦ i.2.2
                (xparB rv₁ (rv₂ :: ns) e).bind fun rawX ↦
                  (xe2MapM (xtOne2 fIae p₁ rv₁) rawX).bind fun raw ↦
                    let terms := xe2Grp fIae O₂ raw
                    let nzTerms := terms.filter fun p ↦ !GPoly.isZero O₂ p.2
                    if nzTerms.all (xe2TermElem fIae p₁ w₃ ls) then
                      some true
                    else if xe2CharsNodup fIae O₂ ls nzTerms &&
                        nzTerms.any (xe2TermNonElem fIae p₁ w₃ ls) then
                      some false
                    else none
            else none
    else none
  else none

/-- Core height-2 exponential-base trig/exp sum decider (`UT.kap` present). -/
def xe2Decide0 (e : UE) : Option Bool :=
  let exps := (expNodes e).filterMap fun s ↦ match s with | .exp a => some a | _ => none
  exps.findSome? fun a₁ ↦
    exps.findSome? fun a₂ ↦
      if a₁ == a₂ then none else xe2TryBases a₁ a₂ e

/-- **Decider for sums of exponentials and sines/cosines over `ℚ(i)(x, v₁, v₂)`** (`c005` and E/N
siblings), padded with `i` via `padKRun`. -/
def xe2Decide (e : UE) : Option Bool :=
  padKRun xe2Decide0 (-1) e

/-! ### Soundness (`UOK xe2Decide`) -/

section Soundness

lemma xe2_val_map_hom {E K' : Type} [Field E] [CharZero E] [Field K'] [CharZero K']
    (ψ : E →+* K') (x : E) (ρ : UE → E) :
    ∀ e : UE, ψ (UE.val x ρ e) = UE.val (ψ x) (fun n ↦ ψ (ρ n)) e
  | .x => rfl
  | .cst q => map_ratCast ψ q
  | .add a b => by simp [UE.val, xe2_val_map_hom ψ x ρ a, xe2_val_map_hom ψ x ρ b]
  | .mul a b => by simp [UE.val, xe2_val_map_hom ψ x ρ a, xe2_val_map_hom ψ x ρ b]
  | .neg a => by simp [UE.val, xe2_val_map_hom ψ x ρ a]
  | .inv a => by simp [UE.val, xe2_val_map_hom ψ x ρ a]
  | .root _ _ | .exp _ | .log _ | .atan _ => rfl

/-- Abstracted two-level computable model `(K₁, K₂, M₁, M₂)` inside an ambient differential
field `L`, hiding `constants L` so downstream proofs elaborate without deep typeclass search. -/
structure XE2BaseModel [Fact (Irreducible (toPoly fIae))] (p₁ : CPoly (NFC.NF fIae))
    (L : Type) [Field L] [CharZero L] [Differential L]
    (ι : NFC.NF fIae →+* L) (x v₁ : L) where
  K₁ : Type
  instField₁ : Field K₁
  instChar₁ : CharZero K₁
  instDiff₁ : Differential K₁
  instAlg₁L : Algebra K₁ L
  instDA₁L : DifferentialAlgebra K₁ L
  M₁ : @CField (XE2C1 fIae) K₁ instField₁ instDiff₁ (xe2O1 fIae)
  K₂ : Type
  instField₂ : Field K₂
  instChar₂ : CharZero K₂
  instDiff₂ : Differential K₂
  instAlg₂L : Algebra K₂ L
  instDA₂L : DifferentialAlgebra K₂ L
  instDiffP₁ : letI := instField₁; Differential K₁[X]
  instAlgP₁₂ : letI := instField₁; letI := instField₂; Algebra K₁[X] K₂
  instFRP₁₂ : letI := instField₁; letI := instField₂; letI := instAlgP₁₂; IsFractionRing K₁[X] K₂
  instDAP₁₂ : letI := instField₁; letI := instField₂; letI := instAlgP₁₂;
    letI := instDiffP₁; letI := instDiff₂; DifferentialAlgebra K₁[X] K₂
  M₂ : @CField (XE2C2 fIae) K₂ instField₂ instDiff₂ (xe2O2 fIae p₁)
  hD₂ : letI := instField₁; letI := instDiff₁; letI := instDiffP₁;
    ∀ P : K₁[X], P′ = implicitDeriv (GPoly.toPoly M₁ (expW p₁)) P
  hder₁ : letI := instField₁; letI := instDiffP₁;
    ∀ P : K₁[X], (P′).natDegree ≤ P.natDegree
  hcoe₁ : letI := instField₁; letI := instField₂; letI := instAlg₁L; letI := instAlg₂L;
    letI := instAlgP₁₂;
    ∀ P : K₁[X], algebraMap K₂ L (algebraMap K₁[X] K₂ P) = eval₂ (algebraMap K₁ L) v₁ P
  sem_M₂_eq : letI := instField₁; letI := instDiff₁; letI := instField₂; letI := instAlgP₁₂;
    ∀ q : XE2C2 fIae,
      M₂.sem q = algebraMap K₁[X] K₂ (GPoly.toPoly M₁ q.1) /
        algebraMap K₁[X] K₂ (GPoly.toPoly M₁ q.2)
  sem₁_cst : ∀ r : NFC.NF fIae,
    @algebraMap K₁ L instField₁.toCommSemiring _ instAlg₁L (M₁.sem ([r], [1])) = ι r
  sem₁_x :
    @algebraMap K₁ L instField₁.toCommSemiring _ instAlg₁L (M₁.sem ([0, 1], [1])) = x
  sem₂_cst : ∀ r : NFC.NF fIae,
    @algebraMap K₂ L instField₂.toCommSemiring _ instAlg₂L (M₂.sem (xe2Cst2 fIae r)) = ι r
  sem₂_x :
    @algebraMap K₂ L instField₂.toCommSemiring _ instAlg₂L (M₂.sem (xe2X2 fIae)) = x
  sem₂_v₁ :
    @algebraMap K₂ L instField₂.toCommSemiring _ instAlg₂L (M₂.sem (xe2V1 fIae)) = v₁
  mem_Fl₀ : ∀ z : L, z ∈ Differential.Fl x [] →
    ∃ c₁ : K₁, @algebraMap K₁ L instField₁.toCommSemiring _ instAlg₁L c₁ = z
  mem_Fl₁ : ∀ z : L, z ∈ Differential.Fl x [v₁] →
    ∃ b : K₂, @algebraMap K₂ L instField₂.toCommSemiring _ instAlg₂L b = z
  to_Fl₁ : ∀ b : K₂,
    @algebraMap K₂ L instField₂.toCommSemiring _ instAlg₂L b ∈ Differential.Fl x [v₁]

attribute [instance] XE2BaseModel.instField₁ XE2BaseModel.instChar₁ XE2BaseModel.instDiff₁
  XE2BaseModel.instAlg₁L XE2BaseModel.instDA₁L XE2BaseModel.instField₂ XE2BaseModel.instChar₂
  XE2BaseModel.instDiff₂ XE2BaseModel.instAlg₂L XE2BaseModel.instDA₂L XE2BaseModel.instDiffP₁
  XE2BaseModel.instAlgP₁₂ XE2BaseModel.instFRP₁₂ XE2BaseModel.instDAP₁₂

private lemma xe2_sem_liftC_monomialIn {α K L : Type*} [Field K] [Differential K] {O : COps α}
    (M : CField α K O) (w : GPoly α) [Field L] [Differential L] [Algebra K[X] L]
    [IsFractionRing K[X] L] [Differential K[X]] [DifferentialAlgebra K[X] L]
    (hD : ∀ P : K[X], P′ = implicitDeriv (GPoly.toPoly M w) P) (c : α) :
    (M.monomialIn w L hD).sem (liftC O c) = algebraMap K[X] L (C (M.sem c)) := by
  change GFrac.semIn M L ([c], [O.one]) = _
  simp [GFrac.semIn, M.sem_one]

private lemma xe2_sem_tC_monomialIn {α K L : Type*} [Field K] [Differential K] {O : COps α}
    (M : CField α K O) (w : GPoly α) [Field L] [Differential L] [Algebra K[X] L]
    [IsFractionRing K[X] L] [Differential K[X]] [DifferentialAlgebra K[X] L]
    (hD : ∀ P : K[X], P′ = implicitDeriv (GPoly.toPoly M w) P) :
    (M.monomialIn w L hD).sem (tC O) = algebraMap K[X] L X := by
  change GFrac.semIn M L ([O.zero, O.one], [O.one]) = _
  simp [GFrac.semIn, M.sem_zero, M.sem_one]

set_option maxHeartbeats 3200000 in
-- constructs K₁ = Cc⟮x⟯ and K₂ = (Cc⟮x⟯)⟮v₁⟯ inside L and forgets Cc
noncomputable def mkXE2BaseModel [Fact (Irreducible (toPoly fIae))]
    (p₁ : CPoly (NFC.NF fIae)) (L : Type) [Field L] [CharZero L] [Differential L]
    (ι : NFC.NF fIae →+* L) (hιc : ∀ r, (ι r)′ = 0)
    (x v₁ lv₁ : L) (hx : x′ = 1) (hv₁0 : v₁ ≠ 0) (hv₁ : v₁′ = lv₁ * v₁)
    (hlv₁_eq : lv₁ = eval₂ ι x (derivative (toPoly p₁)))
    (hl₁ : lv₁ ∈ Differential.XP.PX x) (hl₁0 : lv₁ ≠ 0) :
    XE2BaseModel p₁ L ι x v₁ := by
  classical
  let Cc := constants L
  let _ : Differential Cc := ⟨0⟩
  have hCc0 : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
  have _ : DifferentialAlgebra Cc L := ⟨fun c ↦ c.2⟩
  have _ : CharZero Cc := ⟨fun m n hm ↦ by
    have := congrArg (fun z : Cc ↦ (z : L)) hm; simpa using this⟩
  let ιC : NFC.NF fIae →+* Cc :=
    { toFun := fun r ↦ ⟨ι r, by rw [mem_constants, hιc]⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ι a b)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b ↦ Subtype.ext (map_add ι a b) }
  have htrx : Transcendental Cc x :=
    transcendental_of_deriv_ne_zero hCc0 (by rw [hx]; exact one_ne_zero)
  have hwx : x′ = aeval x (1 : Cc[X]) := by rw [hx, map_one]
  let _ := algebraAdjoinSimple (F := Cc) x
  let _ : Differential Cc[X] := polynomialOfDeriv (1 : Cc[X])
  let _ : Differential Cc⟮x⟯ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple x 1 hwx)
  have _ : IsFractionRing Cc[X] Cc⟮x⟯ := isFractionRing_adjoin_simple x htrx
  have _ : DifferentialAlgebra Cc[X] Cc⟮x⟯ := differentialAlgebra_adjoin_simple x 1 hwx
  have _ : DifferentialAlgebra Cc⟮x⟯ L :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple x 1 hwx)
  have _ : CharZero Cc⟮x⟯ := charZero_of_injective_algebraMap (algebraMap Cc Cc⟮x⟯).injective
  have hDx : ∀ P : Cc[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hCc0 P
  let M₁ : CField (XE2C1 fIae) Cc⟮x⟯ (xe2O1 fIae) := M₁In (K₁ := Cc⟮x⟯) ιC hCc0 hDx
  have htrv₁ : Transcendental Cc⟮x⟯ v₁ :=
    Differential.XB.transcendental_expBase x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0
  let η₁ : Cc⟮x⟯ := CPoly.ev Cc⟮x⟯ ιC (CPoly.deriv p₁, [1])
  have hη₁L : (η₁ : L) = lv₁ := by
    change ((algebraMap Cc[X] Cc⟮x⟯ ((toPoly (CPoly.deriv p₁)).map ιC) /
      algebraMap Cc[X] Cc⟮x⟯ ((toPoly ([1] : CPoly (NFC.NF fIae))).map ιC) : Cc⟮x⟯) : L) = lv₁
    rw [IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple]
    have hcomp : (algebraMap Cc L).comp ιC = ι := RingHom.ext fun _ ↦ rfl
    rw [toPoly_deriv, aeval_def, eval₂_map, hcomp, hlv₁_eq]
    simp [CPoly.toPoly]
  have hwv₁ : v₁′ = aeval v₁ (C η₁ * X : (Cc⟮x⟯)[X]) := by
    rw [map_mul, aeval_C, aeval_X]
    change v₁′ = (η₁ : L) * v₁
    rw [hη₁L, hv₁]
  have hW₁ : GPoly.toPoly M₁ (expW p₁) = C η₁ * X := by
    have hM0 : M₁.sem (ops₁g (NFC.NF fIae)).zero = 0 := M₁.sem_zero
    rw [expW, GPoly.toPoly_cons, GPoly.toPoly_cons, GPoly.toPoly_nil, hM0, sem_M₁In]
    simp [η₁]
  let K₂ := (Cc⟮x⟯)⟮v₁⟯
  let _ := algebraAdjoinSimple (F := Cc⟮x⟯) v₁
  let _ : Differential (Cc⟮x⟯)[X] := polynomialOfDeriv (C η₁ * X)
  let _ : Differential K₂ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple v₁ (C η₁ * X) hwv₁)
  have _ : IsFractionRing (Cc⟮x⟯)[X] K₂ := isFractionRing_adjoin_simple v₁ htrv₁
  have _ : DifferentialAlgebra (Cc⟮x⟯)[X] K₂ :=
    differentialAlgebra_adjoin_simple v₁ (C η₁ * X) hwv₁
  have _ : DifferentialAlgebra K₂ L :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple v₁ (C η₁ * X) hwv₁)
  have _ : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap Cc⟮x⟯ K₂).injective
  have hD₂ : ∀ P : (Cc⟮x⟯)[X], P′ = implicitDeriv (GPoly.toPoly M₁ (expW p₁)) P := fun P ↦ by
    rw [hW₁]; rfl
  let M₂ : CField (XE2C2 fIae) K₂ (xe2O2 fIae p₁) := M₁.monomialIn (expW p₁) K₂ hD₂
  have hsem₁_cst : ∀ r : NFC.NF fIae, algebraMap Cc⟮x⟯ L (M₁.sem ([r], [1])) = ι r := fun r ↦ by
    rw [sem_M₁In]
    change ((algebraMap Cc[X] Cc⟮x⟯ ((toPoly ([r] : CPoly (NFC.NF fIae))).map ιC) /
      algebraMap Cc[X] Cc⟮x⟯ ((toPoly ([1] : CPoly (NFC.NF fIae))).map ιC) : Cc⟮x⟯) : L) = ι r
    rw [IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple]
    simp [CPoly.toPoly, ιC]
    rfl
  have hsem₁_x : algebraMap Cc⟮x⟯ L (M₁.sem ([0, 1], [1])) = x := by
    rw [sem_M₁In]
    change ((algebraMap Cc[X] Cc⟮x⟯ ((toPoly ([0, 1] : CPoly (NFC.NF fIae))).map ιC) /
      algebraMap Cc[X] Cc⟮x⟯ ((toPoly ([1] : CPoly (NFC.NF fIae))).map ιC) : Cc⟮x⟯) : L) = x
    rw [IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple]
    simp [CPoly.toPoly]
  have hcoe₁ : ∀ P : (Cc⟮x⟯)[X],
      algebraMap K₂ L (algebraMap (Cc⟮x⟯)[X] K₂ P) = eval₂ (algebraMap Cc⟮x⟯ L) v₁ P :=
    fun P ↦ algebraMap_adjoinSimple v₁ P
  exact
    { K₁ := Cc⟮x⟯
      instField₁ := inferInstance
      instChar₁ := inferInstance
      instDiff₁ := inferInstance
      instAlg₁L := inferInstance
      instDA₁L := inferInstance
      M₁ := M₁
      K₂ := K₂
      instField₂ := inferInstance
      instChar₂ := inferInstance
      instDiff₂ := inferInstance
      instAlg₂L := inferInstance
      instDA₂L := inferInstance
      instDiffP₁ := inferInstance
      instAlgP₁₂ := inferInstance
      instFRP₁₂ := inferInstance
      instDAP₁₂ := inferInstance
      M₂ := M₂
      hD₂ := hD₂
      hder₁ := fun P ↦ natDegree_implicitDeriv_C_mul_X_le η₁ P
      hcoe₁ := hcoe₁
      sem_M₂_eq := fun _ ↦ rfl
      sem₁_cst := hsem₁_cst
      sem₁_x := hsem₁_x
      sem₂_cst := fun r ↦ by
        change algebraMap K₂ L (M₂.sem (liftC (xe2O1 fIae) ([r], [1]))) = ι r
        rw [xe2_sem_liftC_monomialIn, hcoe₁, eval₂_C, hsem₁_cst]
      sem₂_x := by
        change algebraMap K₂ L (M₂.sem (liftC (xe2O1 fIae) ([0, 1], [1]))) = x
        rw [xe2_sem_liftC_monomialIn, hcoe₁, eval₂_C, hsem₁_x]
      sem₂_v₁ := by
        change algebraMap K₂ L (M₂.sem (tC (xe2O1 fIae))) = v₁
        rw [xe2_sem_tC_monomialIn, hcoe₁, eval₂_X]
      mem_Fl₀ := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
      mem_Fl₁ := fun z hz ↦ by
        have h1 : z ∈ Cc⟮x⟯ ⊔ Cc⟮v₁⟯ := hz
        rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
        exact ⟨⟨z, h1⟩, rfl⟩
      to_Fl₁ := fun b ↦ by
        have h1 : (b : L) ∈ K₂.restrictScalars Cc := b.2
        rw [restrictScalars_adjoin_eq_sup] at h1
        exact h1 }

section EvalBM

variable [Fact (Irreducible (toPoly fIae))] {p₁ : CPoly (NFC.NF fIae)}
  {L : Type} [Field L] [CharZero L] [Differential L]
  {ι : NFC.NF fIae →+* L} {x v₁ : L}
  (BM : XE2BaseModel p₁ L ι x v₁)

noncomputable def ev1 (P : GPoly (XE2C1 fIae)) : L :=
  eval₂ (algebraMap BM.K₁ L) v₁ (GPoly.toPoly BM.M₁ P)

noncomputable def sem2 (c : XE2C2 fIae) : L :=
  algebraMap BM.K₂ L (BM.M₂.sem c)

noncomputable def xe2Ev2 (v₂ : L) (P : XE2P2 fIae) : L :=
  aeval v₂ (GPoly.toPoly BM.M₂ P)

lemma sem2_poly1 (cp : GPoly (XE2C1 fIae)) :
    sem2 BM (cp, [(xe2O1 fIae).one]) = ev1 BM cp := by
  rw [sem2, BM.sem_M₂_eq, map_div₀, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero,
    BM.M₁.sem_one, map_one, map_one, map_one, div_one, BM.hcoe₁]
  rfl

lemma deriv_ev1 (cp : GPoly (XE2C1 fIae)) :
    (ev1 BM cp)′ = ev1 BM (GPoly.derivT (xe2O1 fIae) (expW p₁) cp) := by
  rw [ev1, ← BM.hcoe₁, deriv_algebraMap, deriv_algebraMap, BM.hD₂, ← GPoly.toPoly_derivT,
    BM.hcoe₁]
  rfl

lemma poly1Of_val (ρ : UE → L) (rv₁ : UE) (hrv₁ : ρ rv₁ = v₁) :
    ∀ (u : UE) (cp : GPoly (XE2C1 fIae)), poly1Of fIae rv₁ u = some cp →
      ev1 BM cp = UE.val x ρ u
  | .x, cp, h => by
    obtain rfl := Option.some.inj h
    simp [ev1, BM.sem₁_x, UE.val]
  | .cst q, cp, h => by
    obtain rfl := Option.some.inj h
    simp [ev1, BM.sem₁_cst, map_ratCast, UE.val]
  | .add a b, cp, h => by
    obtain ⟨ua, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ub, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have hva := poly1Of_val ρ rv₁ hrv₁ a ua ha
    have hvb := poly1Of_val ρ rv₁ hrv₁ b ub hb
    simp only [ev1, GPoly.toPoly_add, eval₂_add, UE.val]
    exact congrArg₂ (· + ·) hva hvb
  | .mul a b, cp, h => by
    obtain ⟨ua, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ub, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have hva := poly1Of_val ρ rv₁ hrv₁ a ua ha
    have hvb := poly1Of_val ρ rv₁ hrv₁ b ub hb
    simp only [ev1, GPoly.toPoly_mul, eval₂_mul, UE.val]
    exact congrArg₂ (· * ·) hva hvb
  | .neg a, cp, h => by
    obtain ⟨ua, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hva := poly1Of_val ρ rv₁ hrv₁ a ua ha
    simp only [ev1, GPoly.toPoly_neg, eval₂_neg, UE.val]
    exact congrArg (- ·) hva
  | .exp a, cp, h => by
    unfold poly1Of at h
    split_ifs at h with he
    obtain rfl := Option.some.inj h
    have h0 : BM.M₁.sem (xe2O1 fIae).zero = 0 := BM.M₁.sem_zero
    have h1 : BM.M₁.sem (xe2O1 fIae).one = 1 := BM.M₁.sem_one
    simp only [ev1, GPoly.toPoly_cons, GPoly.toPoly_nil, h0, h1,
      map_zero, map_one, mul_zero, add_zero, mul_one, zero_add, eval₂_X]
    change v₁ = ρ (.exp a)
    rw [he, hrv₁]
  | .inv (.cst q), cp, h => by
    unfold poly1Of at h
    split_ifs at h with hq
    obtain rfl := Option.some.inj h
    simp [ev1, BM.sem₁_cst, map_inv₀, map_ratCast, UE.val]
  | .inv .x, _, h | .inv (.add _ _), _, h | .inv (.mul _ _), _, h | .inv (.neg _), _, h
  | .inv (.inv _), _, h | .inv (.root _ _), _, h | .inv (.exp _), _, h | .inv (.log _), _, h
  | .inv (.atan _), _, h | .root _ _, _, h | .log _, _, h | .atan _, _, h => by cases h

lemma toXE2C2_val (ρ : UE → L) (rv₁ : UE) (hrv₁ : ρ rv₁ = v₁)
    (hκ : ι (NFC.mk fIae [0, 1]) = ρ UT.kap) :
    ∀ (u : UE) (c : XE2C2 fIae), toXE2C2 fIae p₁ rv₁ u = some c →
      sem2 BM c = UE.val x ρ u
  | .x, c, h => by
    obtain rfl := Option.some.inj h
    exact BM.sem₂_x
  | .cst q, c, h => by
    obtain rfl := Option.some.inj h
    rw [sem2, BM.sem₂_cst, map_ratCast]; rfl
  | .add a b, c, h => by
    obtain ⟨ua, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ub, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have hva := toXE2C2_val ρ rv₁ hrv₁ hκ a ua ha
    have hvb := toXE2C2_val ρ rv₁ hrv₁ hκ b ub hb
    simp only [sem2, BM.M₂.sem_add, map_add, UE.val] at hva hvb ⊢
    rw [hva, hvb]
  | .mul a b, c, h => by
    obtain ⟨ua, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ub, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have hva := toXE2C2_val ρ rv₁ hrv₁ hκ a ua ha
    have hvb := toXE2C2_val ρ rv₁ hrv₁ hκ b ub hb
    simp only [sem2, BM.M₂.sem_mul, map_mul, UE.val] at hva hvb ⊢
    rw [hva, hvb]
  | .neg a, c, h => by
    obtain ⟨ua, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have hva := toXE2C2_val ρ rv₁ hrv₁ hκ a ua ha
    simp only [sem2, BM.M₂.sem_neg, map_neg, UE.val] at hva ⊢
    rw [hva]
  | .inv a, c, h => by
    unfold toXE2C2 at h
    obtain ⟨ua, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    have hva := toXE2C2_val ρ rv₁ hrv₁ hκ a ua ha
    simp only [sem2, BM.M₂.sem_inv, map_inv₀, UE.val] at hva ⊢
    rw [hva]
  | .root n a, c, h => by
    unfold toXE2C2 at h
    split_ifs at h with hr
    obtain rfl := Option.some.inj h
    change algebraMap BM.K₂ L (BM.M₂.sem (xe2Cst2 fIae (NFC.mk fIae [0, 1]))) = ρ (.root n a)
    rw [BM.sem₂_cst, hκ, hr]
  | .exp a, c, h => by
    unfold toXE2C2 at h
    split_ifs at h with he
    obtain rfl := Option.some.inj h
    change algebraMap BM.K₂ L (BM.M₂.sem (xe2V1 fIae)) = ρ (.exp a)
    rw [BM.sem₂_v₁, he, hrv₁]
  | .log _, _, h | .atan _, _, h => by cases h

noncomputable def uePolyVal (ρ : UE → L) (v₂ : L) : List UE → L
  | [] => 0
  | c :: cs => UE.val x ρ c + v₂ * uePolyVal ρ v₂ cs

lemma addUEPoly_val (ρ : UE → L) (v₂ : L) :
    ∀ ps qs : List UE,
      uePolyVal (x := x) ρ v₂ (addUEPoly ps qs) =
        uePolyVal (x := x) ρ v₂ ps + uePolyVal (x := x) ρ v₂ qs
  | [], qs => by simp [addUEPoly, uePolyVal]
  | ps, [] => by cases ps <;> simp [addUEPoly, uePolyVal]
  | p :: ps, q :: qs => by
    simp only [addUEPoly, uePolyVal, UE.val, addUEPoly_val ρ v₂ ps qs]
    ring

lemma map_mul_uePolyVal (ρ : UE → L) (v₂ : L) (p : UE) :
    ∀ qs : List UE,
      uePolyVal (x := x) ρ v₂ (qs.map (.mul p)) =
        UE.val x ρ p * uePolyVal (x := x) ρ v₂ qs
  | [] => by simp [uePolyVal]
  | q :: qs => by
    simp only [List.map_cons, uePolyVal, UE.val, map_mul_uePolyVal ρ v₂ p qs]
    ring

lemma mulUEPoly_val (ρ : UE → L) (v₂ : L) :
    ∀ ps qs : List UE,
      uePolyVal (x := x) ρ v₂ (mulUEPoly ps qs) =
        uePolyVal (x := x) ρ v₂ ps * uePolyVal (x := x) ρ v₂ qs
  | [], _ => by simp [mulUEPoly, uePolyVal]
  | p :: ps, qs => by
    simp only [mulUEPoly, addUEPoly_val, map_mul_uePolyVal, uePolyVal, UE.val,
      Rat.cast_zero, zero_add, mulUEPoly_val ρ v₂ ps qs]
    ring

lemma map_neg_uePolyVal (ρ : UE → L) (v₂ : L) :
    ∀ l : List UE, uePolyVal (x := x) ρ v₂ (l.map UE.neg) = -uePolyVal (x := x) ρ v₂ l
  | [] => by simp [uePolyVal]
  | c :: cs => by simp only [List.map_cons, uePolyVal, UE.val, map_neg_uePolyVal ρ v₂ cs]; ring

lemma addUEPoly_kfreeP (rv₁ : UE) :
    ∀ (l₁ l₂ : List UE), (∀ c ∈ l₁, kfreeP rv₁ c = true) →
      (∀ c ∈ l₂, kfreeP rv₁ c = true) → ∀ c ∈ addUEPoly l₁ l₂, kfreeP rv₁ c = true
  | [], l₂, _, h2, c, hc => h2 c hc
  | p :: ps, [], h1, _, c, hc => h1 c hc
  | p :: ps, q :: qs, h1, h2, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [kfreeP, h1 p (List.mem_cons_self ..), h2 q (List.mem_cons_self ..)]
    · exact addUEPoly_kfreeP rv₁ ps qs (fun u hu ↦ h1 u (List.mem_cons_of_mem _ hu))
        (fun u hu ↦ h2 u (List.mem_cons_of_mem _ hu)) c hc

lemma mulUEPoly_kfreeP (rv₁ : UE) :
    ∀ (l₁ l₂ : List UE), (∀ c ∈ l₁, kfreeP rv₁ c = true) →
      (∀ c ∈ l₂, kfreeP rv₁ c = true) → ∀ c ∈ mulUEPoly l₁ l₂, kfreeP rv₁ c = true
  | [], _, _, _, _, hc => by cases hc
  | p :: ps, qs, h1, h2, c, hc => by
    refine addUEPoly_kfreeP rv₁ _ _ (fun u hu ↦ ?_) (fun u hu ↦ ?_) c hc
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
      simp [kfreeP, h1 p (List.mem_cons_self ..), h2 q hq]
    · rcases List.mem_cons.mp hu with rfl | hu
      · rfl
      · exact mulUEPoly_kfreeP rv₁ ps qs (fun u' hu' ↦ h1 u' (List.mem_cons_of_mem _ hu')) h2 u hu

lemma poly2Q_spec (ρ : UE → L) (rv₁ rv₂ : UE) (hrv₂ : ρ rv₂ = v₂) :
    ∀ (r : UE) (cs : List UE), poly2Q rv₁ rv₂ r = some cs →
      uePolyVal (x := x) ρ v₂ cs = UE.val x ρ r ∧ ∀ c ∈ cs, kfreeP rv₁ c = true
  | .x, cs, h => by
    obtain rfl := Option.some.inj h
    simp [uePolyVal, kfreeP]
  | .cst q, cs, h => by
    obtain rfl := Option.some.inj h
    simp [uePolyVal, kfreeP]
  | .add a b, cs, h => by
    obtain ⟨ua, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ub, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨va, ka⟩ := poly2Q_spec ρ rv₁ rv₂ hrv₂ a ua ha
    obtain ⟨vb, kb⟩ := poly2Q_spec ρ rv₁ rv₂ hrv₂ b ub hb
    exact ⟨by rw [addUEPoly_val, va, vb]; rfl, addUEPoly_kfreeP rv₁ ua ub ka kb⟩
  | .mul a b, cs, h => by
    obtain ⟨ua, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ub, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨va, ka⟩ := poly2Q_spec ρ rv₁ rv₂ hrv₂ a ua ha
    obtain ⟨vb, kb⟩ := poly2Q_spec ρ rv₁ rv₂ hrv₂ b ub hb
    exact ⟨by rw [mulUEPoly_val, va, vb]; rfl, mulUEPoly_kfreeP rv₁ ua ub ka kb⟩
  | .neg a, cs, h => by
    obtain ⟨ua, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨va, ka⟩ := poly2Q_spec ρ rv₁ rv₂ hrv₂ a ua ha
    refine ⟨by rw [map_neg_uePolyVal, va]; rfl, fun c hc ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    exact ka u hu
  | .exp a, cs, h => by
    unfold poly2Q at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      refine ⟨by simp [uePolyVal, UE.val], fun c hc ↦ ?_⟩
      rw [List.mem_singleton.mp hc]
      simp [kfreeP, h1]
    · obtain rfl := Option.some.inj h
      refine ⟨by simp [uePolyVal, UE.val, h2, hrv₂], fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rfl
      · rw [List.mem_singleton.mp hc]; rfl
  | .inv (.cst q), cs, h => by
    unfold poly2Q at h
    split_ifs at h with hq
    obtain rfl := Option.some.inj h
    simp [uePolyVal, UE.val, kfreeP]
  | .inv .x, _, h | .inv (.add _ _), _, h | .inv (.mul _ _), _, h | .inv (.neg _), _, h
  | .inv (.inv _), _, h | .inv (.root _ _), _, h | .inv (.exp _), _, h | .inv (.log _), _, h
  | .inv (.atan _), _, h | .root _ _, _, h | .log _, _, h | .atan _, _, h => by cases h

lemma uePolyVal_mem_SQ3 (ρ : UE → L) (rv₁ : UE) (hrv₁ : ρ rv₁ = v₁) (v₂ : L) :
    ∀ l : List UE, (∀ c ∈ l, kfreeP rv₁ c = true) →
      uePolyVal (x := x) ρ v₂ l ∈ SQ ({x, v₁, v₂} : Set L)
  | [], _ => zero_mem _
  | c :: cs', hk => by
    have hc2 : UE.val x ρ c ∈ SQ ({x, v₁} : Set L) :=
      kfreeP_mem x ρ rv₁ ({x, v₁} : Set L) (Or.inl rfl)
        (fun a' ha' ↦ by
          rw [ha', hrv₁]
          exact Subring.subset_closure (Or.inl (Or.inr (Set.mem_singleton_iff.mpr rfl))))
        c (hk c (List.mem_cons_self ..))
    have hsub23 : ({x, v₁} : Set L) ⊆ ({x, v₁, v₂} : Set L) := by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
    exact add_mem (SQ_mono hsub23 hc2)
      (mul_mem (Subring.subset_closure (Or.inl (Or.inr (Or.inr (Set.mem_singleton_iff.mpr rfl)))))
        (uePolyVal_mem_SQ3 ρ rv₁ hrv₁ v₂ cs' fun u hu ↦ hk u (List.mem_cons_of_mem _ hu)))

lemma mapM_poly1Of_ev2 (ρ : UE → L) (rv₁ : UE) (hrv₁ : ρ rv₁ = v₁) (v₂ : L) :
    ∀ (cs : List UE) (cps : List (GPoly (XE2C1 fIae))),
      xe2MapM (poly1Of fIae rv₁) cs = some cps →
      xe2Ev2 BM v₂ (cps.map fun cp ↦ (cp, [(xe2O1 fIae).one])) = uePolyVal (x := x) ρ v₂ cs ∧
      algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂
        (cps.map fun cp ↦ (cp, [(xe2O1 fIae).one]))).coeff 0) =
        UE.val x ρ (cs.headD (.cst 0))
  | [], cps, h => by
    obtain rfl := Option.some.inj h
    simp [xe2Ev2, uePolyVal, UE.val]
  | c :: cs, cps, h => by
    obtain ⟨cp, hcp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ih1, _⟩ := mapM_poly1Of_ev2 ρ rv₁ hrv₁ v₂ cs rest hrest
    have hv := poly1Of_val BM ρ rv₁ hrv₁ c cp hcp
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, xe2Ev2, GPoly.toPoly_cons, map_add, map_mul, aeval_C, aeval_X]
      change sem2 BM (cp, [(xe2O1 fIae).one]) + v₂ * xe2Ev2 BM v₂ _ = _
      rw [sem2_poly1, hv, ih1]
      rfl
    · simp only [List.map_cons, GPoly.toPoly_cons, coeff_add, coeff_C_zero, coeff_X_mul_zero,
        add_zero, List.headD_cons]
      change sem2 BM (cp, [(xe2O1 fIae).one]) = _
      rw [sem2_poly1, hv]

lemma deriv_ev2 (η₂P : GPoly (XE2C1 fIae)) (v₂ : L) (hv₂d : v₂′ = ev1 BM η₂P * v₂)
    (P : XE2P2 fIae) :
    (xe2Ev2 BM v₂ P)′ =
      xe2Ev2 BM v₂ (GPoly.derivT (xe2O2 fIae p₁)
        [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] P) := by
  have hO₂0 : BM.M₂.sem (xe2O2 fIae p₁).zero = 0 := BM.M₂.sem_zero
  have hw₃ : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] =
      C (BM.M₂.sem (η₂P, [(xe2O1 fIae).one])) * X := by
    simp [hO₂0]
  have hv₂w : v₂′ = aeval v₂ (GPoly.toPoly BM.M₂
      [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]) := by
    rw [hw₃, map_mul, aeval_C, aeval_X]
    change v₂′ = sem2 BM (η₂P, [(xe2O1 fIae).one]) * v₂
    rw [sem2_poly1, hv₂d]
  rw [xe2Ev2, deriv_aeval_eq_implicitDeriv v₂ _ hv₂w, ← GPoly.toPoly_derivT]
  rfl

lemma topNodeInfo_spec (ρ : UE → L) (rv₁ rv₂ : UE) (hrv₁ : ρ rv₁ = v₁)
    (v₂ : L) (hrv₂ : ρ rv₂ = v₂) (η₂P : GPoly (XE2C1 fIae)) (hv₂d : v₂′ = ev1 BM η₂P * v₂)
    (hκ : ι (NFC.mk fIae [0, 1]) = ρ UT.kap) (hκ' : (ρ UT.kap)′ = 0)
    (N : UE) (hNexp : ∀ a, N = .exp a → (ρ N)′ = (UE.val x ρ a)′ * ρ N ∧ ρ N ≠ 0)
    (info : UE × UE × XE2P2 fIae)
    (h : topNodeInfo fIae p₁ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] rv₁ rv₂ N =
      some info) :
    ρ N ≠ 0 ∧ (ρ N)′ = xe2Ev2 BM v₂ info.2.2 * ρ N ∧
      kfreeP rv₁ info.2.1 = true ∧
      algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ info.2.2).coeff 0) =
        ρ UT.kap * (UE.val x ρ info.2.1)′ ∧
      UE.val x ρ info.1 ∈ SQ ({x, v₁, v₂} : Set L) ∧
      xe2Ev2 BM v₂ info.2.2 = ρ UT.kap * (UE.val x ρ info.1)′ := by
  unfold topNodeInfo at h
  split at h; swap
  · cases h
  rename_i a b
  dsimp only at h
  obtain ⟨r, hr?, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cps, hcps, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmulv : UE.val x ρ (.mul a b) = ρ UT.kap * UE.val x ρ r := by
    by_cases ha : a = UT.kap
    · rw [if_pos ha] at hr?; obtain rfl := Option.some.inj hr?; rw [ha]; rfl
    · rw [if_neg ha] at hr?
      by_cases hb : b = UT.kap
      · rw [if_pos hb] at hr?; obtain rfl := Option.some.inj hr?
        rw [hb]; change UE.val x ρ a * ρ UT.kap = _; ring
      · rw [if_neg hb] at hr?; cases hr?
  have hmuld : (UE.val x ρ (.mul a b))′ = ρ UT.kap * (UE.val x ρ r)′ := by
    rw [hmulv, Derivation.leibniz, hκ', smul_zero, add_zero, smul_eq_mul]
  obtain ⟨hNd, hN0⟩ := hNexp (.mul a b) rfl
  obtain ⟨hr_poly, hcs_kf⟩ := poly2Q_spec (x := x) ρ rv₁ rv₂ hrv₂ r cs hcs
  obtain ⟨hr_ev2, hr_c0⟩ := mapM_poly1Of_ev2 BM ρ rv₁ hrv₁ v₂ cs cps hcps
  set rCode : XE2P2 fIae := cps.map fun cp ↦ (cp, [(xe2O1 fIae).one])
  set dr := GPoly.derivT (xe2O2 fIae p₁) [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] rCode
  set lCode := GPoly.mul (xe2O2 fIae p₁) [xe2Cst2 fIae (NFC.mk fIae [0, 1])] dr
  have hdr_ev : xe2Ev2 BM v₂ dr = (UE.val x ρ r)′ := by
    rw [← deriv_ev2 BM η₂P v₂ hv₂d rCode, hr_ev2, hr_poly]
  have hl_ev : xe2Ev2 BM v₂ lCode = ρ UT.kap * (UE.val x ρ r)′ := by
    simp only [lCode, xe2Ev2, GPoly.toPoly_mul, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero,
      add_zero, map_mul, aeval_C]
    rw [BM.sem₂_cst, hκ, ← hdr_ev]
    rfl
  have hc₀_kf : kfreeP rv₁ (cs.headD (.cst 0)) = true := by
    cases cs with
    | nil => rfl
    | cons c cs' => exact hcs_kf c (List.mem_cons_self ..)
  have hl_c0 : algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ lCode).coeff 0) =
      ρ UT.kap * (UE.val x ρ (cs.headD (.cst 0)))′ := by
    have hO₂0 : BM.M₂.sem (xe2O2 fIae p₁).zero = 0 := BM.M₂.sem_zero
    have hw₃ : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] =
        C (BM.M₂.sem (η₂P, [(xe2O1 fIae).one])) * X := by
      simp [hO₂0]
    simp only [lCode, dr, GPoly.toPoly_mul, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero,
      add_zero, coeff_C_mul, GPoly.toPoly_derivT, hw₃, coeff_implicitDeriv_C_mul_X,
      Nat.cast_zero, zero_mul, mul_zero, add_zero, map_mul]
    rw [BM.sem₂_cst, hκ, ← deriv_algebraMap, hr_c0]
  have hr_SQ3 : UE.val x ρ r ∈ SQ ({x, v₁, v₂} : Set L) := by
    rw [← hr_poly]
    exact uePolyVal_mem_SQ3 ρ rv₁ hrv₁ v₂ cs hcs_kf
  exact ⟨hN0, by rw [hNd, hmuld, ← hl_ev], hc₀_kf, hl_c0, hr_SQ3, hl_ev⟩

noncomputable def xe2Gs (ρ : UE → L) (v₂ : L) :
    List UE → List (UE × UE × XE2P2 fIae) → List (L × L)
  | N :: ns, info :: infos => (ρ N, xe2Ev2 BM v₂ info.2.2) :: xe2Gs ρ v₂ ns infos
  | _, _ => []

lemma map_xe2MapM_len {α β : Type*} (g : α → Option β) :
    ∀ (as : List α) (bs : List β), xe2MapM g as = some bs → bs.length = as.length
  | [], bs, h => by obtain rfl := Option.some.inj h; rfl
  | a :: as, bs, h => by
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [map_xe2MapM_len g as rest hrest]

lemma xe2Gs_fst (ρ : UE → L) (v₂ : L) :
    ∀ (ns : List UE) (infos : List (UE × UE × XE2P2 fIae)),
      infos.length = ns.length → (xe2Gs BM ρ v₂ ns infos).map Prod.fst = ns.map ρ
  | [], [], _ => rfl
  | N :: ns, info :: infos, h => by
    simp [xe2Gs, xe2Gs_fst ρ v₂ ns infos (Nat.succ.inj h)]

lemma mono_xe2Gs (ρ : UE → L) (v₂ : L) :
    ∀ (ns : List UE) (infos : List (UE × UE × XE2P2 fIae)),
      infos.length = ns.length →
      ∀ ek : List ℤ, Differential.mono (xe2Gs BM ρ v₂ ns infos) ek = monoV (ns.map ρ) ek
  | [], [], _, ek => by cases ek <;> rfl
  | N :: ns, info :: infos, h, [] => by simp [xe2Gs, Differential.mono, monoV]
  | N :: ns, info :: infos, h, k :: ek => by
    simp [xe2Gs, Differential.mono_cons, monoV, mono_xe2Gs ρ v₂ ns infos (Nat.succ.inj h) ek]

lemma lin_xe2Gs (ρ : UE → L) (v₂ : L) :
    ∀ (ns : List UE) (infos : List (UE × UE × XE2P2 fIae)),
      infos.length = ns.length →
      ∀ ek : List ℤ,
        Differential.lin (xe2Gs BM ρ v₂ ns infos) ek =
          xe2Ev2 BM v₂ (xe2Char fIae (xe2O2 fIae p₁) (infos.map fun i ↦ i.2.2) ek)
  | [], [], _, ek => by simp [xe2Gs, xe2Char, xe2Ev2]
  | N :: ns, info :: infos, h, [] => by simp [xe2Gs, Differential.lin, xe2Char, xe2Ev2]
  | N :: ns, info :: infos, h, k :: ek => by
    simp only [xe2Gs, Differential.lin_cons, List.map_cons, xe2Char, xe2Ev2, GPoly.toPoly_add,
      xe2ZSmul, GPoly.toPoly_mul, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero,
      map_add, map_mul, aeval_C]
    rw [BM.sem₂_cst, map_intCast, lin_xe2Gs ρ v₂ ns infos (Nat.succ.inj h) ek]
    rfl

lemma xe2Char_coeff0 :
    ∀ (ls : List (XE2P2 fIae)) (ek : List ℤ),
      (∀ l ∈ ls, ∃ s₀ ∈ SQ ({x, v₁} : Set L),
        algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ l).coeff 0) = ι (NFC.mk fIae [0, 1]) * s₀) →
      ∃ s₀ ∈ SQ ({x, v₁} : Set L),
        algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls ek)).coeff 0) =
          ι (NFC.mk fIae [0, 1]) * s₀
  | [], _, _ => ⟨0, zero_mem _, by simp [xe2Char]⟩
  | _ :: _, [], _ => ⟨0, zero_mem _, by simp [xe2Char]⟩
  | l :: ls, k :: ks, hls => by
    obtain ⟨s₁, hs₁, h₁⟩ := hls l (List.mem_cons_self ..)
    obtain ⟨s₂, hs₂, h₂⟩ := xe2Char_coeff0 ls ks
      (fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))
    refine ⟨(k : L) * s₁ + s₂, add_mem (mul_mem (intCast_mem _ k) hs₁) hs₂, ?_⟩
    simp only [xe2Char, xe2ZSmul, GPoly.toPoly_add, GPoly.toPoly_mul, GPoly.toPoly_cons,
      GPoly.toPoly_nil, mul_zero, add_zero, coeff_add, coeff_C_mul, map_add, map_mul]
    rw [BM.sem₂_cst, map_intCast, h₁, h₂]
    ring

lemma xtOne2_val (ρ : UE → L) (rv₁ rv₂ : UE) (hrv₁ : ρ rv₁ = v₁) (v₂ : L) (hrv₂ : ρ rv₂ = v₂)
    (hκ : ι (NFC.mk fIae [0, 1]) = ρ UT.kap) (ns : List UE) (s : XT)
    (hs : XOKB rv₁ (rv₂ :: ns) s) (p : List ℤ × XE2P2 fIae)
    (h : xtOne2 fIae p₁ rv₁ s = some p) :
    p.1.length = ns.length ∧
      xe2Ev2 BM v₂ p.2 * monoV (ns.map ρ) p.1 = tvx x ρ (rv₂ :: ns) s := by
  rcases s with ⟨eks, cU⟩
  cases eks with
  | nil => cases h
  | cons d ek =>
    unfold xtOne2 at h
    dsimp only at h
    split_ifs at h with hd
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    have hlen : ek.length = ns.length := Nat.succ.inj hs.1
    have hd_nn : 0 ≤ d := not_lt.mp hd
    have hcv := toXE2C2_val BM ρ rv₁ hrv₁ hκ cU c hc
    refine ⟨hlen, ?_⟩
    simp only [xe2Ev2, GPoly.toPoly_monomial, map_mul, map_pow, aeval_C, aeval_X, tvx,
      List.map_cons, monoV]
    change (sem2 BM c * v₂ ^ d.toNat) * monoV (ns.map ρ) ek =
      UE.val x ρ cU * (ρ rv₂ ^ d * monoV (ns.map ρ) ek)
    have hpow : v₂ ^ d.toNat = ρ rv₂ ^ d := by
      rw [hrv₂, ← zpow_natCast, Int.toNat_of_nonneg hd_nn]
    rw [hcv, hpow, mul_assoc]

lemma mapM_xtOne2_val (ρ : UE → L) (rv₁ rv₂ : UE) (hrv₁ : ρ rv₁ = v₁) (v₂ : L)
    (hrv₂ : ρ rv₂ = v₂) (hκ : ι (NFC.mk fIae [0, 1]) = ρ UT.kap) (ns : List UE) :
    ∀ (rawX : List XT) (raw : List (List ℤ × XE2P2 fIae)),
      (∀ s ∈ rawX, XOKB rv₁ (rv₂ :: ns) s) →
      xe2MapM (xtOne2 fIae p₁ rv₁) rawX = some raw →
      (∀ p ∈ raw, p.1.length = ns.length) ∧
        (raw.map fun p ↦ xe2Ev2 BM v₂ p.2 * monoV (ns.map ρ) p.1).sum =
          (rawX.map (tvx x ρ (rv₂ :: ns))).sum
  | [], raw, _, h => by
    obtain rfl := Option.some.inj h
    simp
  | s :: ss, raw, hok, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hpl, hpv⟩ := xtOne2_val BM ρ rv₁ rv₂ hrv₁ v₂ hrv₂ hκ ns s
      (hok s (List.mem_cons_self ..)) p hp
    obtain ⟨ihl, ihv⟩ := mapM_xtOne2_val ρ rv₁ rv₂ hrv₁ v₂ hrv₂ hκ ns ss rest
      (fun s' hs' ↦ hok s' (List.mem_cons_of_mem _ hs')) hrest
    refine ⟨fun q hq ↦ ?_, by simp [hpv, ihv]⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hpl
    · exact ihl q hq

lemma xe2Ins_spec (v₂ : L) (ns_val : List L) (ek : List ℤ) (P : XE2P2 fIae)
    (hek : ek.length = ns_val.length) :
    ∀ (l : List (List ℤ × XE2P2 fIae)),
      (∀ p ∈ l, p.1.length = ns_val.length) →
      (∀ p ∈ xe2Ins fIae (xe2O2 fIae p₁) ek P l, p.1.length = ns_val.length) ∧
      ((xe2Ins fIae (xe2O2 fIae p₁) ek P l).map fun p ↦ xe2Ev2 BM v₂ p.2 * monoV ns_val p.1).sum =
        xe2Ev2 BM v₂ P * monoV ns_val ek +
          (l.map fun p ↦ xe2Ev2 BM v₂ p.2 * monoV ns_val p.1).sum
  | [], _ => ⟨fun p hp ↦ (by rw [List.mem_singleton.mp hp]; exact hek), by simp [xe2Ins]⟩
  | (e₀, Q) :: rest, hl => by
    unfold xe2Ins
    by_cases he : e₀ = ek
    · rw [if_pos he]
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hl (e₀, Q) (List.mem_cons_self ..)
        · exact hl p (List.mem_cons_of_mem _ hp)
      · simp only [List.map_cons, List.sum_cons, xe2Ev2, GPoly.toPoly_add, map_add, he]
        ring
    · rw [if_neg he]
      obtain ⟨ihl, ihv⟩ := xe2Ins_spec v₂ ns_val ek P hek rest
        (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hl (e₀, Q) (List.mem_cons_self ..)
        · exact ihl p hp
      · simp only [List.map_cons, List.sum_cons, ihv]
        ring

lemma xe2Grp_spec (v₂ : L) (ns_val : List L) :
    ∀ (l : List (List ℤ × XE2P2 fIae)),
      (∀ p ∈ l, p.1.length = ns_val.length) →
      (∀ p ∈ xe2Grp fIae (xe2O2 fIae p₁) l, p.1.length = ns_val.length) ∧
      ((xe2Grp fIae (xe2O2 fIae p₁) l).map fun p ↦ xe2Ev2 BM v₂ p.2 * monoV ns_val p.1).sum =
        (l.map fun p ↦ xe2Ev2 BM v₂ p.2 * monoV ns_val p.1).sum
  | [], _ => ⟨fun _ h ↦ (by cases h), rfl⟩
  | (ek, P) :: rest, hl => by
    obtain ⟨g1, g2⟩ := xe2Grp_spec v₂ ns_val rest (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp))
    obtain ⟨i1, i2⟩ := xe2Ins_spec BM v₂ ns_val ek P (hl (ek, P) (List.mem_cons_self ..)) _ g1
    exact ⟨i1, by simp [xe2Grp, i2, g2]⟩

lemma filter_nz_sum (v₂ : L) (ns_val : List L) :
    ∀ (l : List (List ℤ × XE2P2 fIae)),
      ((l.filter fun p ↦ !GPoly.isZero (xe2O2 fIae p₁) p.2).map
        fun p ↦ xe2Ev2 BM v₂ p.2 * monoV ns_val p.1).sum =
      (l.map fun p ↦ xe2Ev2 BM v₂ p.2 * monoV ns_val p.1).sum
  | [] => rfl
  | p :: ps => by
    rw [List.filter_cons]
    by_cases hz : GPoly.isZero (xe2O2 fIae p₁) p.2 = true
    · simp only [hz, Bool.not_true, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
      rw [filter_nz_sum v₂ ns_val ps]
      have h0 : GPoly.toPoly BM.M₂ p.2 = 0 := (GPoly.isZero_iff BM.M₂ p.2).mp hz
      simp [xe2Ev2, h0]
    · simp only [Bool.not_eq_true] at hz
      simp [hz, filter_nz_sum v₂ ns_val ps]

lemma xe2CharsNodup_spec (v₂ : L)
    (hinj_v₂ : Function.Injective (aeval v₂ : BM.K₂[X] →ₐ[BM.K₂] L))
    (ls : List (XE2P2 fIae)) :
    ∀ (terms : List (List ℤ × XE2P2 fIae)),
      xe2CharsNodup fIae (xe2O2 fIae p₁) ls terms = true →
      (terms.map fun p ↦ xe2Ev2 BM v₂ (xe2Char fIae (xe2O2 fIae p₁) ls p.1)).Nodup
  | [], _ => List.nodup_nil
  | t :: rest, h => by
    simp only [xe2CharsNodup, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, xe2CharsNodup_spec v₂ hinj_v₂ ls rest h.2⟩
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
    have hnz := h.1 u hu
    have hsub0 : GPoly.toPoly BM.M₂
        (GPoly.sub (xe2O2 fIae p₁) (xe2Char fIae (xe2O2 fIae p₁) ls t.1)
          (xe2Char fIae (xe2O2 fIae p₁) ls u.1)) = 0 := by
      apply hinj_v₂
      rw [GPoly.toPoly_sub, map_sub, map_zero]
      exact sub_eq_zero.mpr heq.symm
    rw [(GPoly.isZero_iff BM.M₂ _).mpr hsub0] at hnz
    exact Bool.noConfusion hnz

/-- When `xe2TermElem` holds on every non-zero term, the sum is an exact derivative in `L`. -/
lemma xe2_elem_sum (ρ : UE → L) (v₂ : L) (η₂P : GPoly (XE2C1 fIae))
    (hv₂d : v₂′ = ev1 BM η₂P * v₂)
    (ns : List UE) (infos : List (UE × UE × XE2P2 fIae)) (hlen : infos.length = ns.length)
    (hgs : ∀ g ∈ xe2Gs BM ρ v₂ ns infos, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1) :
    ∀ (terms : List (List ℤ × XE2P2 fIae)),
      terms.all (xe2TermElem fIae p₁ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
        (infos.map fun i ↦ i.2.2)) = true →
      ∃ F : L, F′ = (terms.map fun p ↦ xe2Ev2 BM v₂ p.2 * monoV (ns.map ρ) p.1).sum
  | [], _ => ⟨0, map_zero _⟩
  | t :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨F_rest, hF_rest⟩ := xe2_elem_sum ρ v₂ η₂P hv₂d ns infos hlen hgs rest hall.2
    set w₃ : XE2P2 fIae := [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
    set ls := infos.map fun i ↦ i.2.2
    set χ := xe2Char fIae (xe2O2 fIae p₁) ls t.1
    have ht := hall.1
    simp only [xe2TermElem, Bool.and_eq_true, Option.isSome_iff_exists] at ht
    obtain ⟨-, Y, hY⟩ := ht
    let _ : Differential BM.K₂[X] := polynomialOfDeriv (GPoly.toPoly BM.M₂ w₃)
    have hsnd := GPoly.rdeNC_sound BM.M₂ w₃ χ t.2 [(xe2O2 fIae p₁).one] (fun _ ↦ rfl) hY
    have hO₂1 : BM.M₂.sem (xe2O2 fIae p₁).one = 1 := BM.M₂.sem_one
    have hone : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one] = 1 := by simp [hO₂1]
    have hone' : ((1 : BM.K₂[X]))′ = 0 := Derivation.map_one_eq_zero _
    rw [hone, one_mul, mul_one, hone', sub_zero, mul_one] at hsnd
    have haev := congrArg (aeval v₂ : BM.K₂[X] →ₐ[BM.K₂] L) hsnd
    simp only [map_add, map_mul] at haev
    have hdY : (xe2Ev2 BM v₂ Y)′ = aeval v₂ (GPoly.toPoly BM.M₂ Y)′ := by
      have : (GPoly.toPoly BM.M₂ Y)′ =
          GPoly.toPoly BM.M₂ (GPoly.derivT (xe2O2 fIae p₁) w₃ Y) :=
        (GPoly.toPoly_derivT BM.M₂ w₃ Y).symm
      rw [this, deriv_ev2 BM η₂P v₂ hv₂d Y]
      rfl
    have hY_ode : (xe2Ev2 BM v₂ Y)′ + xe2Ev2 BM v₂ χ * xe2Ev2 BM v₂ Y = xe2Ev2 BM v₂ t.2 := by
      rw [hdY]; exact haev
    set gs := xe2Gs BM ρ v₂ ns infos
    have hmono : monoV (ns.map ρ) t.1 = Differential.mono gs t.1 :=
      (mono_xe2Gs BM ρ v₂ ns infos hlen t.1).symm
    have hmd : (Differential.mono gs t.1)′ = xe2Ev2 BM v₂ χ * Differential.mono gs t.1 := by
      rw [Differential.XP.mono_deriv' gs t.1 hgs, lin_xe2Gs BM ρ v₂ ns infos hlen t.1]
    refine ⟨xe2Ev2 BM v₂ Y * Differential.mono gs t.1 + F_rest, ?_⟩
    rw [List.map_cons, List.sum_cons, hmono, map_add, hF_rest, Derivation.leibniz, hmd]
    simp only [smul_eq_mul]
    linear_combination Differential.mono gs t.1 * hY_ode

set_option maxHeartbeats 3200000 in
-- single monomial step K₃ = (BM.K₂)⟮v₂⟯ for rde_denominator_exp_poly + rdeNC_complete
/-- Completeness of `xe2TermNonElem`: when `deg_{v₂} χ ≥ 1` and `rdeNC` returns `none`,
`y′ + χ y = A` has no solution `y ∈ Fl x [v₂, v₁]`. -/
lemma xe2_no_rde_term (hx : x′ = 1) (lv₁ : L) (hv₁0 : v₁ ≠ 0) (hv₁ : v₁′ = lv₁ * v₁)
    (hl₁ : lv₁ ∈ Differential.XP.PX x) (hl₁0 : lv₁ ≠ 0)
    (hlp₁ : ∃ p ∈ Differential.XP.PX x, p′ = lv₁)
    (v₂ lv₂ : L) (hv₂0 : v₂ ≠ 0) (hv₂ : v₂′ = lv₂ * v₂)
    (hl₁S : lv₁ ∈ SQ ({x, v₁, v₂} : Set L))
    (hl₂ : lv₂ ∈ Differential.XB.PXV x v₁) (hl₂_out : lv₂ ∉ (Differential.Fl x [] : Set L))
    (hl₂S : lv₂ ∈ SQ ({x, v₁, v₂} : Set L))
    (η₂P : GPoly (XE2C1 fIae)) (hη₂_deg : 2 ≤ (GPoly.trim (xe2O1 fIae) η₂P).length)
    (hη₂_ev : ev1 BM η₂P = lv₂)
    (hκ2 : ι (NFC.mk fIae [0, 1]) ^ 2 = -1)
    (hκ' : (ι (NFC.mk fIae [0, 1]))′ = 0)
    (ls : List (XE2P2 fIae))
    (hls0 : ∀ l ∈ ls, ∃ s₀ ∈ SQ ({x, v₁} : Set L),
      algebraMap BM.K₂ L ((GPoly.toPoly BM.M₂ l).coeff 0) = ι (NFC.mk fIae [0, 1]) * s₀)
    (t : List ℤ × XE2P2 fIae)
    (ht : xe2TermNonElem fIae p₁ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] ls t = true)
    (y : L) (hy_mem : y ∈ Differential.Fl x [v₂, v₁])
    (hy_ode : y′ + xe2Ev2 BM v₂ (xe2Char fIae (xe2O2 fIae p₁) ls t.1) * y = xe2Ev2 BM v₂ t.2) :
    False := by
  classical
  simp only [xe2TermNonElem, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ht
  obtain ⟨hχ_len, hrde_none⟩ := ht
  have htr_η₂ : GPoly.trim (xe2O1 fIae) η₂P ≠ [] := fun h0 ↦ by rw [h0] at hη₂_deg; cases hη₂_deg
  have hdeg_η₂ : 1 ≤ (GPoly.toPoly BM.M₁ η₂P).natDegree := by
    have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₁ htr_η₂).1; omega
  obtain ⟨η₂_K₂, hη₂_def⟩ : ∃ η : BM.K₂,
      η = algebraMap BM.K₁[X] BM.K₂ (GPoly.toPoly BM.M₁ η₂P) := ⟨_, rfl⟩
  have hη₂_L : algebraMap BM.K₂ L η₂_K₂ = lv₂ := by
    rw [hη₂_def, BM.hcoe₁]; exact hη₂_ev
  have htr_v₂ : Transcendental BM.K₂ v₂ :=
    Differential.transcendental_exp_arg BM.hder₁ (GPoly.toPoly BM.M₁ η₂P) hdeg_η₂ hv₂0
      (by rw [← hη₂_def, hη₂_L, hv₂])
  have hwv₂ : v₂′ = aeval v₂ (C η₂_K₂ * X : BM.K₂[X]) := by
    rw [map_mul, aeval_C, aeval_X, hη₂_L, hv₂]
  let _ := algebraAdjoinSimple (F := BM.K₂) v₂
  let _ : Differential BM.K₂[X] := polynomialOfDeriv (C η₂_K₂ * X)
  let _ : Differential ((BM.K₂)⟮v₂⟯) :=
    differentialOfDerivClosed (derivClosed_adjoin_simple v₂ (C η₂_K₂ * X) hwv₂)
  have _ : IsFractionRing BM.K₂[X] ((BM.K₂)⟮v₂⟯) := isFractionRing_adjoin_simple v₂ htr_v₂
  have _ : DifferentialAlgebra BM.K₂[X] ((BM.K₂)⟮v₂⟯) :=
    differentialAlgebra_adjoin_simple v₂ (C η₂_K₂ * X) hwv₂
  have _ : DifferentialAlgebra ((BM.K₂)⟮v₂⟯) L :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple v₂ (C η₂_K₂ * X) hwv₂)
  have hD₃ : ∀ P : BM.K₂[X], P′ = implicitDeriv (C η₂_K₂ * X) P := fun _ ↦ rfl
  have hsem_η₂ : BM.M₂.sem (η₂P, [(xe2O1 fIae).one]) = η₂_K₂ := by
    rw [hη₂_def, BM.sem_M₂_eq, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero,
      BM.M₁.sem_one, map_one, map_one, div_one]
  have hO₂0 : BM.M₂.sem (xe2O2 fIae p₁).zero = 0 := BM.M₂.sem_zero
  have hw₃_eq : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] =
      C η₂_K₂ * X := by
    simp [hO₂0, hsem_η₂]
  have hDW₃ : ∀ P : BM.K₂[X],
      P′ = implicitDeriv (GPoly.toPoly BM.M₂
        [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]) P := fun P ↦ by
    rw [hw₃_eq]; rfl
  have hconst₃ := Differential.exp_arg_no_new_constants BM.hder₁ (GPoly.toPoly BM.M₁ η₂P)
    hdeg_η₂ (by rw [← hη₂_def]; exact hD₃)
  have hnorm₃ := Tower.normal_of_hconst η₂_K₂ hD₃ hconst₃
  -- `y ∈ Fl x [v₂, v₁]` lifts to `(BM.K₂)⟮v₂⟯`
  have hy_K₃ : ∃ y₃ : (BM.K₂)⟮v₂⟯, algebraMap ((BM.K₂)⟮v₂⟯) L y₃ = y := by
    have hFl_le : (Differential.Fl x [v₂, v₁]).toSubfield ≤ ((BM.K₂)⟮v₂⟯).toSubfield := by
      change (Differential.Fl x [v₁] ⊔ (constants L)⟮v₂⟯).toSubfield ≤ _
      rw [IntermediateField.sup_toSubfield]
      refine sup_le ?_ ?_
      · intro z hz
        obtain ⟨b, rfl⟩ := BM.mem_Fl₁ z hz
        exact ((BM.K₂)⟮v₂⟯).algebraMap_mem b
      · change (adjoin (constants L) ({v₂} : Set L)).toSubfield ≤ _
        rw [IntermediateField.adjoin_toSubfield]
        refine Subfield.closure_le.mpr ?_
        rintro z (⟨c, rfl⟩ | hz)
        · obtain ⟨b, hb⟩ := BM.mem_Fl₁ (c : L) (Differential.const_mem_Fl x [v₁] c.2)
          change (c : L) ∈ ((BM.K₂)⟮v₂⟯).toSubfield
          rw [← hb]
          exact ((BM.K₂)⟮v₂⟯).algebraMap_mem b
        · rw [Set.mem_singleton_iff.mp hz]
          exact mem_adjoin_simple_self BM.K₂ v₂
    exact ⟨⟨y, hFl_le hy_mem⟩, rfl⟩
  obtain ⟨y₃, rfl⟩ := hy_K₃
  have hcoe₃ : ∀ P : BM.K₂[X],
      algebraMap ((BM.K₂)⟮v₂⟯) L (algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) P) = aeval v₂ P :=
    fun P ↦ algebraMap_adjoinSimple v₂ P
  have hy₃_ode : y₃′ + algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯)
      (GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls t.1)) * y₃ =
      algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) (GPoly.toPoly BM.M₂ t.2) /
        (algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) X ^ 0 * algebraMap BM.K₂[X] ((BM.K₂)⟮v₂⟯) 1) := by
    apply (algebraMap ((BM.K₂)⟮v₂⟯) L).injective
    rw [pow_zero, one_mul, map_one, div_one, map_add, map_mul, ← deriv_algebraMap, hcoe₃, hcoe₃]
    exact hy_ode
  -- Check `hg₀` via `hom_expBase` + `kappa_zero_SQ3` + `not_int_mul_mem_Fl0`
  obtain ⟨s₀, hs₀, hχ0⟩ := xe2Char_coeff0 BM ls t.1 hls0
  have hinj3 := Differential.XB.ev3_inj x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁
    v₂ lv₂ hv₂0 hv₂ hl₂ hl₂_out
  have hg₀ : ∀ r : ℕ, 0 < r → ∀ e : BM.K₂, e ≠ 0 →
      e′ + ((GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls t.1)).coeff 0 - r * η₂_K₂) * e ≠
        0 := by
    intro r hr e he h0
    apply he
    apply (algebraMap BM.K₂ L).injective
    rw [map_zero]
    have hL := congrArg (algebraMap BM.K₂ L) h0
    rw [map_add, map_mul, map_sub, map_mul, map_natCast, ← deriv_algebraMap, hχ0, hη₂_L,
      map_zero] at hL
    have he' : (algebraMap BM.K₂ L e)′ =
        ((r : L) * lv₂ - ι (NFC.mk fIae [0, 1]) * s₀) * algebraMap BM.K₂ L e := by
      linear_combination hL
    have hμ_PXV : (r : L) * lv₂ - ι (NFC.mk fIae [0, 1]) * s₀ ∈ Differential.XB.PXV x v₁ :=
      sub_mem (mul_mem (natCast_mem _ r) hl₂)
        (mul_mem (Differential.XB.PX_le_PXV x v₁
          (Subring.subset_closure (Set.mem_insert_of_mem _ hκ')))
          (Differential.XB.SQ2_le_PXV x v₁ hs₀))
    have hsub23 : ({x, v₁} : Set L) ⊆ ({x, v₁, v₂} : Set L) := by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
    have hout : ∀ m : ℤ, (r : L) * lv₂ - ι (NFC.mk fIae [0, 1]) * s₀ ≠ (m : L) * lv₁ := by
      intro m hm
      have hs₀3 : s₀ ∈ SQ ({x, v₁, v₂} : Set L) := SQ_mono hsub23 hs₀
      have hq3 : (r : L) * lv₂ - (m : L) * lv₁ ∈ SQ ({x, v₁, v₂} : Set L) :=
        sub_mem (mul_mem (natCast_mem _ r) hl₂S) (mul_mem (intCast_mem _ m) hl₁S)
      have hreal0 := (Differential.XB.kappa_zero_SQ3 x v₁ v₂ (ι (NFC.mk fIae [0, 1])) hκ2 hinj3
        s₀ _ hs₀3 hq3 (by linear_combination -hm)).2
      have hrmem : ((r : ℤ) : L) * lv₂ ∈ Differential.Fl x [] := by
        rw [Int.cast_natCast, sub_eq_zero.mp hreal0]
        exact mul_mem (Differential.const_mem_Fl x [] (Differential.XB.deriv_intCast_zero m))
          (Differential.XP.PX_le_Fl x [] hl₁)
      exact Differential.XB.not_int_mul_mem_Fl0 x lv₂ hl₂_out (r : ℤ) (by omega) hrmem
    exact Differential.XB.hom_expBase x hx v₁ lv₁ hv₁0 hv₁ hl₁ hl₁0 hlp₁ _ hμ_PXV hout
      (algebraMap BM.K₂ L e) (BM.to_Fl₁ e) he'
  have hXD₁ : ¬(X : BM.K₂[X]) ∣ 1 := by
    intro hdvd
    have := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    simp at this
  obtain ⟨Y, -, hYode⟩ := Differential.rde_denominator_exp_poly (K := (BM.K₂)⟮v₂⟯) η₂_K₂ hD₃ hnorm₃
    (GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls t.1)) 0 hg₀ (GPoly.toPoly BM.M₂ t.2) 1
    hXD₁ y₃ hy₃_ode
  have htr_χ : GPoly.trim (xe2O2 fIae p₁) (xe2Char fIae (xe2O2 fIae p₁) ls t.1) ≠ [] :=
    fun h0 ↦ by rw [h0] at hχ_len; cases hχ_len
  have hdeg_χ : 1 ≤ (GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls t.1)).natDegree := by
    have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₂ htr_χ).1; omega
  have hχ0_ne : GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls t.1) ≠ 0 :=
    fun h0 ↦ by rw [h0, natDegree_zero] at hdeg_χ; omega
  have hO₂1 : BM.M₂.sem (xe2O2 fIae p₁).one = 1 := BM.M₂.sem_one
  have hone : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one] = 1 := by simp [hO₂1]
  have hD0_ne : GPoly.toPoly BM.M₂ [(xe2O2 fIae p₁).one] ≠ 0 := by rw [hone]; exact one_ne_zero
  have hder₂ : ∀ P : BM.K₂[X], (P′).natDegree ≤ P.natDegree := fun P ↦
    Tower.natDegree_implicitDeriv_C_mul_X_le η₂_K₂ P
  obtain ⟨Y', hY'⟩ := GPoly.rdeNC_complete BM.M₂
    [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])] (xe2Char fIae (xe2O2 fIae p₁) ls t.1) t.2
    [(xe2O2 fIae p₁).one] hDW₃ hder₂ hdeg_χ hχ0_ne hD0_ne Y (by
      rw [hone]
      simpa using hYode)
  rw [hrde_none] at hY'
  cases hY'

end EvalBM

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 4800000 in
-- wires mkXE2BaseModel, xe2_elem_sum (in E), and liou_split_dep + xe2_no_rde_term (in K')
theorem xe2TryBases_spec (a₁ a₂ e : UE) (ans : Bool)
    (h : xe2TryBases a₁ a₂ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold xe2TryBases at h
  dsimp only at h
  set rv₁ := UE.exp a₁
  set rv₂ := UE.exp a₂
  set ns := (expNodes e).filter fun s ↦ !(s == rv₁) && !(s == rv₂)
  by_cases hf : Kron.irredQ fIae = true; swap
  · rw [dif_neg hf] at h; cases h
  rw [dif_pos hf] at h
  have : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  split_ifs at h with hgate
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true] at hgate
  obtain ⟨⟨⟨⟨⟨⟨⟨hκm, hrv₁m⟩, hrv₂m⟩, hrv12⟩, hns_ne⟩, hnodes⟩, hkf₁⟩, hkf₂⟩ := hgate
  obtain ⟨p₁, hp₁, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hdp₁
  obtain ⟨a₂P, ha₂P, h⟩ := Option.bind_eq_some_iff.mp h
  set η₂P := GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P
  split_ifs at h with hη₂_deg
  set w₃ : XE2P2 fIae := [(xe2O2 fIae p₁).zero, (η₂P, [(xe2O1 fIae).one])]
  obtain ⟨infos, hinfos, h⟩ := Option.bind_eq_some_iff.mp h
  set ls := infos.map fun i ↦ i.2.2
  obtain ⟨rawX, hrawX, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨raw, hraw, h⟩ := Option.bind_eq_some_iff.mp h
  set terms := xe2Grp fIae (xe2O2 fIae p₁) raw
  set nzTerms := terms.filter fun p ↦ !GPoly.isZero (xe2O2 fIae p₁) p.2
  have hns_mem : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    have h1 := List.mem_of_mem_filter hN
    rw [expNodes, List.mem_dedup] at h1
    exact List.mem_of_mem_filter h1
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ2 : ρ UT.kap ^ 2 = -1 := by push_cast at hκn; exact hκn
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; linear_combination hκ2
  set ι : NFC.NF fIae →+* E := nfHom fIae (ρ UT.kap) hroot
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := nfHom_deriv fIae _ hroot hκ'
  -- Base `v₁` and `v₂` in `E`
  obtain ⟨hv₁dE, hv₁0E⟩ := hR.2.1 a₁ hrv₁m
  obtain ⟨hv₂dE, hv₂0E⟩ := hR.2.1 a₂ hrv₂m
  have ha₁v : UE.val x ρ a₁ = eval₂ ι x (toPoly p₁) :=
    polyK_val x ρ fIae UT.kap ι hιg a₁ p₁ hp₁
  set lv₁E := eval₂ ι x (derivative (toPoly p₁))
  have ha₁d : (UE.val x ρ a₁)′ = lv₁E := by
    rw [ha₁v, deriv_eval₂_const ι hιc x hx]
  have hv₁E : (ρ rv₁)′ = lv₁E * ρ rv₁ := by rw [hv₁dE, ha₁d]
  have hl₁E : lv₁E ∈ Differential.XP.PX x := eval₂_mem_PX ι hιc x _
  have hl₁0E : lv₁E ≠ 0 := by
    intro h0
    have h1 := eval₂_x_inj ι hιc x hx _ h0
    rw [← toPoly_deriv] at h1
    exact hdp₁ ((CPoly.isZero_iff _).mpr h1)
  have hinfos_len : infos.length = ns.length := map_xe2MapM_len _ ns infos hinfos
  have hinfo_at : ∀ N ∈ ns, ∃ info, topNodeInfo fIae p₁ w₃ rv₁ rv₂ N = some info := by
    have haux : ∀ (ns' : List UE) (is' : List (UE × UE × XE2P2 fIae)),
        xe2MapM (topNodeInfo fIae p₁ w₃ rv₁ rv₂) ns' = some is' →
        ∀ N ∈ ns', ∃ info, topNodeInfo fIae p₁ w₃ rv₁ rv₂ N = some info := by
      intro ns'
      induction ns' with
      | nil => intro _ _ _ hN; cases hN
      | cons N₀ ns' ih =>
        intro _ hm N hN
        obtain ⟨i₀, hi₀, hm⟩ := Option.bind_eq_some_iff.mp hm
        obtain ⟨rest, hrest, -⟩ := Option.map_eq_some_iff.mp hm
        rcases List.mem_cons.mp hN with rfl | hN
        · exact ⟨i₀, hi₀⟩
        · exact ih rest hrest N hN
    exact haux ns infos hinfos
  split_ifs at h with helem hnelem
  · -- `ans = true`: construct `BM_E` in `E` and differentiate explicit sum
    obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    have BM_E : XE2BaseModel p₁ E ι x (ρ rv₁) :=
      mkXE2BaseModel p₁ E ι hιc x (ρ rv₁) lv₁E hx hv₁0E hv₁E rfl hl₁E hl₁0E
    have ha₂_evE : ev1 BM_E a₂P = UE.val x ρ a₂ := poly1Of_val BM_E ρ rv₁ rfl a₂ a₂P ha₂P
    have hη₂_evE : ev1 BM_E η₂P = (UE.val x ρ a₂)′ := by
      change ev1 BM_E (GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P) = _
      rw [← deriv_ev1 BM_E a₂P, ha₂_evE]
    have hv₂E : (ρ rv₂)′ = ev1 BM_E η₂P * ρ rv₂ := by rw [hη₂_evE, hv₂dE]
    have hgs_E : ∀ g ∈ xe2Gs BM_E ρ (ρ rv₂) ns infos, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := by
      have haux : ∀ (ns' : List UE) (is' : List (UE × UE × XE2P2 fIae)),
          (∀ N ∈ ns', N ∈ e.nodes) →
          xe2MapM (topNodeInfo fIae p₁ w₃ rv₁ rv₂) ns' = some is' →
          ∀ g ∈ xe2Gs BM_E ρ (ρ rv₂) ns' is', g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := by
        intro ns'
        induction ns' with
        | nil =>
          intro _ _ hm _ hg
          obtain rfl := Option.some.inj hm
          cases hg
        | cons N₀ ns' ih =>
          intro _ hnm hm g hg
          obtain ⟨i₀, hi₀, hm⟩ := Option.bind_eq_some_iff.mp hm
          obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hm
          rcases List.mem_cons.mp hg with rfl | hg
          · have hsp := topNodeInfo_spec BM_E ρ rv₁ rv₂ rfl (ρ rv₂) rfl η₂P hv₂E hιg hκ' N₀
              (fun a ha ↦ by
                have hm0 : UE.exp a ∈ e.nodes := ha ▸ hnm N₀ (List.mem_cons_self ..)
                simpa [ha] using hR.2.1 a hm0) i₀ hi₀
            exact ⟨hsp.1, hsp.2.1⟩
          · exact ih rest (fun N hN ↦ hnm N (List.mem_cons_of_mem _ hN)) hrest g hg
      exact haux ns infos hns_mem hinfos
    have hns0_E : ∀ N ∈ rv₂ :: ns, ρ N ≠ 0 := by
      intro N hN
      rcases List.mem_cons.mp hN with rfl | hN
      · exact hv₂0E
      · obtain ⟨info, hinfo⟩ := hinfo_at N hN
        exact (topNodeInfo_spec BM_E ρ rv₁ rv₂ rfl (ρ rv₂) rfl η₂P hv₂E hιg hκ' N
          (fun a ha ↦ by
            have hm0 : UE.exp a ∈ e.nodes := ha ▸ hns_mem N hN
            simpa [ha] using hR.2.1 a hm0) info hinfo).1
    obtain ⟨hxok, hval_rawX⟩ := xparB_spec x ρ rv₁ (rv₂ :: ns) hns0_E e rawX hrawX
    obtain ⟨hraw_len, hval_raw⟩ := mapM_xtOne2_val BM_E ρ rv₁ rv₂ rfl (ρ rv₂) rfl hιg ns
      rawX raw hxok hraw
    obtain ⟨_, hval_grp⟩ := xe2Grp_spec BM_E (ρ rv₂) (ns.map ρ) raw
      (fun p hp ↦ by rw [List.length_map]; exact hraw_len p hp)
    have hval_nz : (nzTerms.map fun p ↦ xe2Ev2 BM_E (ρ rv₂) p.2 * monoV (ns.map ρ) p.1).sum =
        UE.val x ρ e := by
      rw [filter_nz_sum, hval_grp, hval_raw, ← hval_rawX]
    obtain ⟨F, hF⟩ := xe2_elem_sum BM_E ρ (ρ rv₂) η₂P hv₂E ns infos hinfos_len hgs_E nzTerms helem
    rw [← hval_nz, ← hF]
    exact hasElementaryIntegral_of_deriv F
  · -- `ans = false`: embed into `K'` via `hasElementaryIntegral_iff_liouvilleIn`
    obtain rfl := Option.some.inj h
    simp only [Bool.false_eq_true, false_iff]
    intro hEl
    simp only [Bool.and_eq_true, List.any_eq_true] at hnelem
    obtain ⟨hnodup_b, w_term, hw_mem, hw_nelem⟩ := hnelem
    obtain ⟨K', _, _, _, _, _, s, cc, u, v, hd, hv, heq⟩ :=
      (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
    set ψ := algebraMap E K'
    have _ : CharZero K' := charZero_of_injective_algebraMap ψ.injective
    have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ deriv_algebraMap z
    set xK := ψ x
    set ρK : UE → K' := fun n ↦ ψ (ρ n)
    set ιK : NFC.NF fIae →+* K' := ψ.comp ι
    have hxK : xK′ = 1 := by rw [hψd, hx, map_one]
    have hιKc : ∀ r, (ιK r)′ = 0 := fun r ↦ by change (ψ (ι r))′ = 0; rw [hψd, hιc, map_zero]
    have hιKg : ιK (NFC.mk fIae [0, 1]) = ρK UT.kap := congrArg ψ hιg
    have hκK2 : ιK (NFC.mk fIae [0, 1]) ^ 2 = -1 := by
      change (ψ (ι (NFC.mk fIae [0, 1]))) ^ 2 = -1
      rw [hιg, ← map_pow, hκ2, map_neg, map_one]
    have hκK' : (ρK UT.kap)′ = 0 := by change (ψ (ρ UT.kap))′ = 0; rw [hψd, hκ', map_zero]
    set v₁K := ρK rv₁
    set v₂K := ρK rv₂
    set lv₁K := ψ lv₁E
    have hv₁0K : v₁K ≠ 0 := (map_ne_zero ψ).mpr hv₁0E
    have hv₂0K : v₂K ≠ 0 := (map_ne_zero ψ).mpr hv₂0E
    have hv₁K : v₁K′ = lv₁K * v₁K := by
      change (ψ (ρ rv₁))′ = _; rw [hψd, hv₁E, map_mul]
    have hlv₁K_eq : lv₁K = eval₂ ιK xK (derivative (toPoly p₁)) := by
      change ψ (eval₂ ι x (derivative (toPoly p₁))) = _
      rw [hom_eval₂]
    have hl₁K : lv₁K ∈ Differential.XP.PX xK := by
      rw [hlv₁K_eq]; exact eval₂_mem_PX ιK hιKc xK _
    have hl₁0K : lv₁K ≠ 0 := (map_ne_zero ψ).mpr hl₁0E
    have hlp₁K : ∃ q ∈ Differential.XP.PX xK, q′ = lv₁K :=
      ⟨eval₂ ιK xK (toPoly p₁), eval₂_mem_PX ιK hιKc xK _,
        by rw [deriv_eval₂_const ιK hιKc xK hxK, hlv₁K_eq]⟩
    have BM : XE2BaseModel p₁ K' ιK xK v₁K :=
      mkXE2BaseModel p₁ K' ιK hιKc xK v₁K lv₁K hxK hv₁0K hv₁K hlv₁K_eq hl₁K hl₁0K
    have ha₂_evK : ev1 BM a₂P = UE.val xK ρK a₂ := poly1Of_val BM ρK rv₁ rfl a₂ a₂P ha₂P
    set lv₂K := ev1 BM η₂P
    have hlv₂_eq : lv₂K = (UE.val xK ρK a₂)′ := by
      change ev1 BM (GPoly.derivT (xe2O1 fIae) (expW p₁) a₂P) = _
      rw [← deriv_ev1 BM a₂P, ha₂_evK]
    have hv₂K : v₂K′ = lv₂K * v₂K := by
      change (ψ (ρ rv₂))′ = _
      rw [hψd, hv₂dE, map_mul, hlv₂_eq, ← xe2_val_map_hom ψ x ρ a₂, hψd]
    -- `lv₁K`, `lv₂K` in `SQ` and `PXV`, and `lv₂K ∉ Fl xK []`
    have hlv₁S : lv₁K ∈ SQ ({xK, v₁K, v₂K} : Set K') := by
      have h1 : UE.val xK ρK a₁ ∈ SQ ({xK} : Set K') :=
        kfreeP_mem xK ρK .x ({xK} : Set K') rfl (fun a ha ↦ by cases ha) a₁ hkf₁
      have h2 := SQ_deriv ({xK} : Set K')
        (fun t ht ↦ by rw [Set.mem_singleton_iff.mp ht, hxK]; exact one_mem _) h1
      have h3 : (UE.val xK ρK a₁)′ = lv₁K := by
        rw [← xe2_val_map_hom ψ x ρ a₁, hψd, ha₁d]
      rw [h3] at h2
      exact SQ_mono (by intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact Or.inl rfl) h2
    have hlv₂S2 : lv₂K ∈ SQ ({xK, v₁K} : Set K') := by
      have h1 : UE.val xK ρK a₂ ∈ SQ ({xK, v₁K} : Set K') :=
        kfreeP_mem xK ρK rv₁ ({xK, v₁K} : Set K') (Or.inl rfl)
          (fun a ha ↦ by rw [ha]; exact Subring.subset_closure (Or.inl (Or.inr rfl))) a₂ hkf₂
      have hlv₁S2 : lv₁K ∈ SQ ({xK, v₁K} : Set K') := by
        have ha1' : UE.val xK ρK a₁ ∈ SQ ({xK} : Set K') :=
          kfreeP_mem xK ρK .x ({xK} : Set K') rfl (fun a ha ↦ by cases ha) a₁ hkf₁
        have h2 := SQ_deriv ({xK} : Set K')
          (fun t ht ↦ by rw [Set.mem_singleton_iff.mp ht, hxK]; exact one_mem _) ha1'
        have h3 : (UE.val xK ρK a₁)′ = lv₁K := by
          rw [← xe2_val_map_hom ψ x ρ a₁, hψd, ha₁d]
        rw [h3] at h2
        exact SQ_mono (by intro t ht; exact Or.inl ht) h2
      have h2 := SQ_deriv ({xK, v₁K} : Set K')
        (fun t ht ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl
          · rw [hxK]; exact one_mem _
          · rw [hv₁K]
            exact mul_mem hlv₁S2
              (Subring.subset_closure (Or.inl (Or.inr (Set.mem_singleton_iff.mpr rfl))))) h1
      rwa [← hlv₂_eq] at h2
    have hsub23 : ({xK, v₁K} : Set K') ⊆ ({xK, v₁K, v₂K} : Set K') := by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto
    have hlv₂S : lv₂K ∈ SQ ({xK, v₁K, v₂K} : Set K') := SQ_mono hsub23 hlv₂S2
    have hl₂K : lv₂K ∈ Differential.XB.PXV xK v₁K :=
      Differential.XB.SQ2_le_PXV xK v₁K hlv₂S2
    have htr_η₂ : GPoly.trim (xe2O1 fIae) η₂P ≠ [] := fun h0 ↦ by
      rw [h0] at hη₂_deg; cases hη₂_deg
    have hdeg_η₂ : 1 ≤ (GPoly.toPoly BM.M₁ η₂P).natDegree := by
      have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₁ htr_η₂).1; omega
    have hlv₂_out : lv₂K ∉ (Differential.Fl xK [] : Set K') := by
      intro hmem
      obtain ⟨c₁, hc₁⟩ := BM.mem_Fl₀ lv₂K hmem
      have heqP : GPoly.toPoly BM.M₁ η₂P = C c₁ := by
        apply IsFractionRing.injective BM.K₁[X] BM.K₂
        apply (algebraMap BM.K₂ K').injective
        rw [BM.hcoe₁, BM.hcoe₁, eval₂_C, hc₁]
        rfl
      rw [heqP, natDegree_C] at hdeg_η₂
      omega
    -- `BaseOK` on `Fl xK [v₂K, v₁K]` with `A = {κ * s | s ∈ SQ {xK, v₁K, v₂K}}`
    let A : AddSubgroup K' :=
      { carrier := {μ | ∃ s₃ ∈ SQ ({xK, v₁K, v₂K} : Set K'), μ = ρK UT.kap * s₃}
        add_mem' := by
          rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
          exact ⟨s₁ + s₂, add_mem hs₁ hs₂, by ring⟩
        zero_mem' := ⟨0, zero_mem _, by simp⟩
        neg_mem' := by
          rintro _ ⟨s₁, hs₁, rfl⟩
          exact ⟨-s₁, neg_mem hs₁, by ring⟩ }
    have hSQ3_Fl2 : ∀ z ∈ SQ ({xK, v₁K, v₂K} : Set K'), z ∈ Differential.Fl xK [v₂K, v₁K] := by
      have hle : SQ ({xK, v₁K, v₂K} : Set K') ≤ (Differential.Fl xK [v₂K, v₁K]).toSubring := by
        rw [SQ, Subring.closure_le]
        intro w hw
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hw
        rcases hw with (rfl | rfl | rfl) | ⟨q, rfl⟩
        · exact Differential.x_mem_Fl xK [v₂K, v₁K]
        · exact Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)
        · exact Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)
        · exact SubfieldClass.ratCast_mem (Differential.Fl xK [v₂K, v₁K]) q
      exact fun z hz ↦ hle hz
    have hSQ3_deriv : ∀ z ∈ SQ ({xK, v₁K, v₂K} : Set K'), z′ ∈ SQ ({xK, v₁K, v₂K} : Set K') :=
      fun z hz ↦ SQ_deriv _ (fun t ht ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · rw [hxK]; exact one_mem _
        · rw [hv₁K]; exact mul_mem hlv₁S (Subring.subset_closure (Or.inl (Or.inr (Or.inl rfl))))
        · rw [hv₂K]
          exact mul_mem hlv₂S
            (Subring.subset_closure (Or.inl (Or.inr (Or.inr (Set.mem_singleton_iff.mpr rfl)))))) hz
    have hB : Differential.XB.BaseOK xK [v₂K, v₁K] A :=
      { closed := by
          have hgen₁ : Differential.XP.GenP xK [(v₁K, lv₁K)] := fun g hg ↦ by
            rw [List.mem_singleton.mp hg]
            exact ⟨hv₁0K, hv₁K, hl₁K, hlp₁K⟩
          have hcl₁ : DerivClosed (Differential.Fl xK [v₁K]) :=
            Differential.XP.derivClosed_Fl' xK [(v₁K, lv₁K)] hgen₁ hxK
          change DerivClosed (Differential.Fl xK [v₁K] ⊔ (constants K')⟮v₂K⟯)
          refine hcl₁.adjoin v₂K ?_
          rw [hv₂K]
          exact mul_mem
            ((le_sup_left : Differential.Fl xK [v₁K] ≤ _)
              (Differential.XB.PXV_le_Fl xK v₁K hl₂K))
            ((le_sup_right : _ ≤ Differential.Fl xK [v₁K] ⊔ _)
              (mem_adjoin_simple_self _ v₂K))
        sub := by
          rintro _ ⟨s₃, hs₃, rfl⟩
          exact mul_mem (Differential.const_mem_Fl xK [v₂K, v₁K] hκK') (hSQ3_Fl2 s₃ hs₃)
        hom := by
          rintro _ ⟨s₃, hs₃, rfl⟩ hμ0 e' he' hde'
          exact Differential.XB.hom_exp2Base xK hxK v₁K lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K
            v₂K lv₂K hv₂0K hv₂K hlv₁S hl₂K hlv₂_out hlv₂S (ρK UT.kap)
            (by rw [← hιKg]; exact hκK2) hκK' s₃ hs₃ hμ0 e' he' hde' }
    -- `gs`, `GenB`, and `hls0`
    set gs := xe2Gs BM ρK v₂K ns infos
    have hNdK : ∀ N ∈ ns, ∀ a, N = .exp a → (ρK N)′ = (UE.val xK ρK a)′ * ρK N ∧ ρK N ≠ 0 := by
      intro N hN a ha
      have hm0 : UE.exp a ∈ e.nodes := ha ▸ hns_mem N hN
      obtain ⟨hdE, h0E⟩ := hR.2.1 a hm0
      refine ⟨?_, (map_ne_zero ψ).mpr (by rw [ha]; exact h0E)⟩
      rw [ha]
      change (ψ (ρ (.exp a)))′ = _
      rw [hψd, hdE, map_mul, ← xe2_val_map_hom ψ x ρ a, hψd]
    have hgs_all : (∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 ∧ g.2 ∈ A ∧
        ∃ p ∈ Differential.Fl xK [v₂K, v₁K], p′ = g.2) ∧
        (∀ l ∈ ls, ∃ s₀ ∈ SQ ({xK, v₁K} : Set K'),
          algebraMap BM.K₂ K' ((GPoly.toPoly BM.M₂ l).coeff 0) =
            ιK (NFC.mk fIae [0, 1]) * s₀) := by
      have haux : ∀ (ns' : List UE) (is' : List (UE × UE × XE2P2 fIae)),
          (∀ N ∈ ns', N ∈ ns) →
          xe2MapM (topNodeInfo fIae p₁ w₃ rv₁ rv₂) ns' = some is' →
          (∀ g ∈ xe2Gs BM ρK v₂K ns' is', g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 ∧ g.2 ∈ A ∧
            ∃ p ∈ Differential.Fl xK [v₂K, v₁K], p′ = g.2) ∧
          (∀ l ∈ is'.map (fun i ↦ i.2.2), ∃ s₀ ∈ SQ ({xK, v₁K} : Set K'),
            algebraMap BM.K₂ K' ((GPoly.toPoly BM.M₂ l).coeff 0) =
              ιK (NFC.mk fIae [0, 1]) * s₀) := by
        intro ns'
        induction ns' with
        | nil =>
          intro _ _ hm
          obtain rfl := Option.some.inj hm
          exact ⟨fun _ hg ↦ (by cases hg), fun _ hl ↦ (by cases hl)⟩
        | cons N₀ ns' ih =>
          intro _ hsubN hm
          obtain ⟨i₀, hi₀, hm⟩ := Option.bind_eq_some_iff.mp hm
          obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hm
          obtain ⟨ih1, ih2⟩ := ih rest
            (fun N hN ↦ hsubN N (List.mem_cons_of_mem _ hN)) hrest
          obtain ⟨hN0, hNd, hc₀_kf, hl_c0, hr_SQ3, hl_ev⟩ :=
            topNodeInfo_spec BM ρK rv₁ rv₂ rfl v₂K rfl η₂P hv₂K hιKg hκK' N₀
              (hNdK N₀ (hsubN N₀ (List.mem_cons_self ..))) i₀ hi₀
          refine ⟨fun g hg ↦ ?_, fun l hl ↦ ?_⟩
          · rcases List.mem_cons.mp hg with rfl | hg
            · refine ⟨hN0, hNd, ⟨(UE.val xK ρK i₀.1)′, hSQ3_deriv _ hr_SQ3, hl_ev⟩,
                ρK UT.kap * UE.val xK ρK i₀.1,
                mul_mem (Differential.const_mem_Fl xK [v₂K, v₁K] hκK') (hSQ3_Fl2 _ hr_SQ3), ?_⟩
              rw [Derivation.leibniz, hκK', smul_zero, add_zero, smul_eq_mul, hl_ev]
            · exact ih1 g hg
          · rcases List.mem_cons.mp hl with rfl | hl
            · have hc₀_SQ2 : UE.val xK ρK i₀.2.1 ∈ SQ ({xK, v₁K} : Set K') :=
                kfreeP_mem xK ρK rv₁ ({xK, v₁K} : Set K') (Or.inl rfl)
                  (fun a' ha' ↦ by
                    rw [ha']
                    exact Subring.subset_closure (Or.inl (Or.inr (Set.mem_singleton_iff.mpr rfl))))
                  i₀.2.1 hc₀_kf
              have hlv₁S2 : lv₁K ∈ SQ ({xK, v₁K} : Set K') := by
                have ha1' : UE.val xK ρK a₁ ∈ SQ ({xK} : Set K') :=
                  kfreeP_mem xK ρK .x ({xK} : Set K') rfl (fun a ha ↦ by cases ha) a₁ hkf₁
                have h2 := SQ_deriv ({xK} : Set K')
                  (fun t ht ↦ by rw [Set.mem_singleton_iff.mp ht, hxK]; exact one_mem _) ha1'
                have h3 : (UE.val xK ρK a₁)′ = lv₁K := by
                  rw [← xe2_val_map_hom ψ x ρ a₁, hψd, ha₁d]
                rw [h3] at h2
                exact SQ_mono (by intro t ht; exact Or.inl (Set.mem_singleton_iff.mp ht)) h2
              have hc₀d_SQ2 : (UE.val xK ρK i₀.2.1)′ ∈ SQ ({xK, v₁K} : Set K') :=
                SQ_deriv ({xK, v₁K} : Set K') (fun t ht ↦ by
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
                  rcases ht with rfl | rfl
                  · rw [hxK]; exact one_mem _
                  · rw [hv₁K]
                    exact mul_mem hlv₁S2
                      (Subring.subset_closure (Or.inl (Or.inr (Set.mem_singleton_iff.mpr rfl)))))
                  hc₀_SQ2
              exact ⟨(UE.val xK ρK i₀.2.1)′, hc₀d_SQ2, by rw [hl_c0, hιKg]⟩
            · exact ih2 l hl
      exact haux ns infos (fun _ h ↦ h) hinfos
    have hgsB : Differential.XB.GenB xK [v₂K, v₁K] A gs := hgs_all.1
    have hls0 : ∀ l ∈ ls, ∃ s₀ ∈ SQ ({xK, v₁K} : Set K'),
        algebraMap BM.K₂ K' ((GPoly.toPoly BM.M₂ l).coeff 0) =
          ιK (NFC.mk fIae [0, 1]) * s₀ := hgs_all.2
    -- Transcendence of `v₂K` over `BM.K₂`
    set η₂_K₂ : BM.K₂ := algebraMap BM.K₁[X] BM.K₂ (GPoly.toPoly BM.M₁ η₂P)
    have hη₂_L : algebraMap BM.K₂ K' η₂_K₂ = lv₂K := BM.hcoe₁ _
    have htr_v₂ : Transcendental BM.K₂ v₂K :=
      Differential.transcendental_exp_arg BM.hder₁ (GPoly.toPoly BM.M₁ η₂P) hdeg_η₂ hv₂0K
        (by rw [hη₂_L, hv₂K])
    have hinj_v₂ : Function.Injective (aeval v₂K : BM.K₂[X] →ₐ[BM.K₂] K') :=
      transcendental_iff_injective.mp htr_v₂
    -- Laurent polynomial sum in `K'`
    have hns0_K : ∀ N ∈ rv₂ :: ns, ρK N ≠ 0 := by
      intro N hN
      rcases List.mem_cons.mp hN with rfl | hN
      · exact hv₂0K
      · obtain ⟨info, hinfo⟩ := hinfo_at N hN
        exact (topNodeInfo_spec BM ρK rv₁ rv₂ rfl v₂K rfl η₂P hv₂K hιKg hκK' N
          (hNdK N hN) info hinfo).1
    obtain ⟨hxokK, hval_rawXK⟩ := xparB_spec xK ρK rv₁ (rv₂ :: ns) hns0_K e rawX hrawX
    obtain ⟨hraw_lenK, hval_rawK⟩ := mapM_xtOne2_val BM ρK rv₁ rv₂ rfl v₂K rfl hιKg ns
      rawX raw hxokK hraw
    obtain ⟨_, hval_grpK⟩ := xe2Grp_spec BM v₂K (ns.map ρK) raw
      (fun p hp ↦ by rw [List.length_map]; exact hraw_lenK p hp)
    have hval_nzK : (nzTerms.map fun p ↦ xe2Ev2 BM v₂K p.2 * monoV (ns.map ρK) p.1).sum =
        ψ (UE.val x ρ e) := by
      rw [filter_nz_sum, hval_grpK, hval_rawK, ← hval_rawXK, xe2_val_map_hom]
    set kterms : List (List ℤ × K') := nzTerms.map fun p ↦ (p.1, xe2Ev2 BM v₂K p.2)
    have hev2_mem : ∀ P : XE2P2 fIae, xe2Ev2 BM v₂K P ∈ Differential.Fl xK [v₂K, v₁K] := by
      intro P
      induction P with
      | nil => simp [xe2Ev2]
      | cons c P' ih =>
        simp only [xe2Ev2, GPoly.toPoly_cons, map_add, map_mul, aeval_C, aeval_X]
        exact add_mem ((le_sup_left : Differential.Fl xK [v₁K] ≤ _) (BM.to_Fl₁ (BM.M₂.sem c)))
          (mul_mem (Differential.mem_Fl_of_mem xK [v₂K, v₁K] (by simp)) ih)
    have hkterms_mem : ∀ q ∈ kterms, q.2 ∈ Differential.Fl xK [v₂K, v₁K] := by
      intro q hq
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
      exact hev2_mem p.2
    have hkterms_nd : (kterms.map fun q ↦ Differential.lin gs q.1).Nodup := by
      rw [List.map_map]
      have hfn : ((fun q : List ℤ × K' ↦ Differential.lin gs q.1) ∘
          fun p : List ℤ × XE2P2 fIae ↦ (p.1, xe2Ev2 BM v₂K p.2)) =
          fun p : List ℤ × XE2P2 fIae ↦ xe2Ev2 BM v₂K (xe2Char fIae (xe2O2 fIae p₁) ls p.1) := by
        funext p
        exact lin_xe2Gs BM ρK v₂K ns infos hinfos_len p.1
      rw [hfn]
      exact xe2CharsNodup_spec BM v₂K hinj_v₂ ls nzTerms hnodup_b
    have hkterms_sum : (kterms.map (Differential.XP.termVal' gs)).sum =
        ∑ i ∈ s, cc i * logDeriv (u i) + v′ := by
      rw [List.map_map]
      have hfn : (Differential.XP.termVal' gs ∘
          fun p : List ℤ × XE2P2 fIae ↦ (p.1, xe2Ev2 BM v₂K p.2)) =
          fun p : List ℤ × XE2P2 fIae ↦ xe2Ev2 BM v₂K p.2 * monoV (ns.map ρK) p.1 := by
        funext p
        simp only [Function.comp, Differential.XP.termVal']
        rw [mono_xe2Gs BM ρK v₂K ns infos hinfos_len p.1, mul_comm]
      rw [hfn, hval_nzK, heq]
    -- `constField E K' ≤ Fl xK (gs.map Prod.fst ++ [v₂K, v₁K])`
    set Fl_all := Differential.Fl xK (gs.map Prod.fst ++ [v₂K, v₁K])
    have hcf_Fl : ∀ z ∈ constField E K', z ∈ Fl_all := by
      have hE_Fl : ∀ z : E, ψ z ∈ Fl_all := fun z ↦ by
        have hz : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪
            insert x (ρ '' {n | n ∈ e.nodes})) := hG z
        refine (Subfield.closure_le (t := Fl_all.toSubfield.comap ψ)).mpr ?_ hz
        rintro w (⟨k, rfl⟩ | rfl | ⟨n, hn, rfl⟩)
        · exact Differential.const_mem_Fl xK _
            (by rw [hψd, deriv_algebraMap, hC, map_zero, map_zero])
        · exact Differential.x_mem_Fl xK _
        · rcases hnodes n hn with ((rfl | rfl) | rfl) | hns'
          · exact Differential.const_mem_Fl xK _ hκK'
          · exact Differential.mem_Fl_of_mem xK _ (by simp [v₁K, ρK])
          · exact Differential.mem_Fl_of_mem xK _ (by simp [v₂K, ρK])
          · refine Differential.mem_Fl_of_mem xK _ (List.mem_append_left _ ?_)
            rw [xe2Gs_fst BM ρK v₂K ns infos hinfos_len]
            exact List.mem_map_of_mem hns'
      let N_field : IntermediateField E K' := { Fl_all.toSubfield with algebraMap_mem' := hE_Fl }
      have hle : constField E K' ≤ N_field := adjoin_le_iff.mpr fun z hz ↦
        Differential.const_mem_Fl xK _ hz
      exact fun z hz ↦ hle hz
    -- Witness term `w_term ∈ nzTerms`
    have hw_kmem : (w_term.1, xe2Ev2 BM v₂K w_term.2) ∈ kterms :=
      List.mem_map_of_mem hw_mem
    have hw_lin0 : Differential.lin gs w_term.1 ≠ 0 := by
      rw [lin_xe2Gs BM ρK v₂K ns infos hinfos_len w_term.1]
      have hwn := hw_nelem
      simp only [xe2TermNonElem, Bool.and_eq_true, decide_eq_true_eq] at hwn
      have htr_w : GPoly.trim (xe2O2 fIae p₁)
          (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1) ≠ [] := fun h0 ↦ by
        rw [h0] at hwn; cases hwn.1
      have hdeg_w : 1 ≤
          (GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1)).natDegree := by
        have := (GPoly.natDegree_toPoly_of_trim_ne_nil BM.M₂ htr_w).1; omega
      have hpoly_ne : GPoly.toPoly BM.M₂ (xe2Char fIae (xe2O2 fIae p₁) ls w_term.1) ≠ 0 :=
        fun h0 ↦ by rw [h0, natDegree_zero] at hdeg_w; omega
      exact fun h0 ↦ hpoly_ne (hinj_v₂ (by rw [map_zero]; exact h0))
    obtain ⟨y, hy_mem, hy_ode⟩ := Differential.XB.liou_split_dep hB s cc
      (fun i hi ↦ (hd i hi).1) gs hgsB kterms hkterms_mem hkterms_nd u v
      (fun i hi ↦ ⟨hcf_Fl _ (hd i hi).2.1, (hd i hi).2.2⟩) (hcf_Fl _ hv)
      hkterms_sum (w_term.1, xe2Ev2 BM v₂K w_term.2) hw_kmem hw_lin0
    rw [lin_xe2Gs BM ρK v₂K ns infos hinfos_len w_term.1] at hy_ode
    exact xe2_no_rde_term BM hxK lv₁K hv₁0K hv₁K hl₁K hl₁0K hlp₁K v₂K lv₂K hv₂0K hv₂K hlv₁S
      hl₂K hlv₂_out hlv₂S η₂P hη₂_deg rfl hκK2 (by rw [hιKg]; exact hκK') ls hls0
      w_term hw_nelem y hy_mem hy_ode

theorem xe2Decide0_spec (e : UE) (ans : Bool) (h : xe2Decide0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xe2Decide0 at h
  obtain ⟨a₁, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a₂, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h
  exact xe2TryBases_spec a₁ a₂ e ans h hC hconst x ρ hx hR hG

theorem xe2Decide0_ok : UOK xe2Decide0 := fun e ans h _ _ ↦ xe2Decide0_spec e ans h

theorem xe2Decide_ok : UOK xe2Decide := padKRun_ok xe2Decide0 xe2Decide0_ok (-1)

theorem xe2Decide_spec (e : UE) (ans : Bool) (h : xe2Decide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  xe2Decide_ok e ans h Kc E hC hconst x ρ hx hR hG

end Soundness

end Uni
