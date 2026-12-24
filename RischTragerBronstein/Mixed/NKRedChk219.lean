import RischTragerBronstein.Mixed.FrontNKP193
import RischTragerBronstein.Mixed.NKResFinTower209
import RischTragerBronstein.Mixed.NKInf2UnitDecide

/-!
# (a219) The reduction of an integrand modulo a where-curve, checked without fractions

For `f = Nu(θ)/De(θ)` on the curve `P(θ) = θⁿ + ∑ aᵢ(t) θⁱ = 0` over `Fₘ(t)`, a189/a193 check a
reduction `f = ∑ⱼ flⱼ θʲ` by `De · V ≡ 1` and `De · ∑ flⱼ Yʲ ≡ Nu` modulo `P` (`nkTrChk`,
`nkRChk`), with coefficients that are fractions in `t`: every product and sum of coefficients
reduces a fraction by a gcd in `Fₘ[t]`, and the check costs more than the rest of the decision.

Here the certificate (`Red`) has polynomial entries only: `Ṽ`, `fp` (lists of polynomials in
`t`, the coefficients of the powers of `Y`) and `R`, `D ∈ Fₘ[t]`, and the checks (`nkTrChkP`) are

  `De · Ṽ ≡ R`,  `De · ∑ fpⱼ Yʲ ≡ D · Nu`  modulo `P`,  `R ≠ 0`, `D ≠ 0`.

Then `De(θ) ≠ 0` and `Nu(θ)/De(θ) = ∑ⱼ (fpⱼ/D) θʲ` (`MTower.nkTrP_eq`). The arithmetic is the one
of the operations without normalization (`MO`, the zero test `zeroModC` of the unit deciders):
no gcd is taken, the denominators of the coefficients of `Nu`, `De` are only multiplied.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open CPoly Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX

/-- **A reduction certificate** (untrusted data): `De · Ṽ ≡ R` and `De · ∑ fpⱼ Yʲ ≡ D · Nu` modulo
the curve. -/
structure Red (m : ℕ) where
  Vt : List (GPoly (LC m))
  R : GPoly (LC m)
  fp : List (GPoly (LC m))
  D : GPoly (LC m)

section Codes

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- **The checks of a reduction certificate**: the shape of the curve, `R ≠ 0`, `D ≠ 0`,
`De · Ṽ ≡ R` and `De · ∑ fpⱼ Yʲ ≡ D · Nu` modulo the curve, the length of `fp`. -/
def nkTrChkP (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1))) (c : Red m) :
    Bool :=
  let O1 := MO Fc ks (m + 1)
  nkShape Fc ks m Pp && !GPoly.isZero (MOr Fc ks m) c.R && !GPoly.isZero (MOr Fc ks m) c.D &&
    zeroModC Fc ks m Pp (GPoly.sub O1 (GPoly.mul O1 De (c.Vt.map (polyCode Fc ks m)))
      [polyCode Fc ks m c.R]) &&
    zeroModC Fc ks m Pp (GPoly.sub O1 (GPoly.mul O1 De (c.fp.map (polyCode Fc ks m)))
      (GPoly.mul O1 [polyCode Fc ks m c.D] Nu)) &&
    decide (c.fp.length = Pp.length)

end Codes

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

lemma evθ_mul_MO (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (A B : GPoly (LC (m + 1))) :
    T.evθ m h1 θ (GPoly.mul (MO Fc ks (m + 1)) A B) = T.evθ m h1 θ A * T.evθ m h1 θ B := by
  rw [T.evθ_MP m h1 θ (GPoly.mul _ A B), T.evθ_MP m h1 θ A, T.evθ_MP m h1 θ B,
    GPoly.toPoly_mul, map_mul]

lemma evθ_sub_MO (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (A B : GPoly (LC (m + 1))) :
    T.evθ m h1 θ (GPoly.sub (MO Fc ks (m + 1)) A B) = T.evθ m h1 θ A - T.evθ m h1 θ B := by
  rw [T.evθ_MP m h1 θ (GPoly.sub _ A B), T.evθ_MP m h1 θ A, T.evθ_MP m h1 θ B,
    GPoly.toPoly_sub, map_sub]

/-- The value of a constant polynomial in `θ` whose coefficient is a polynomial code. -/
lemma evθ_polyCode1 (m : ℕ) (h1 : T.Tr (m + 1)) (θ : L) (a : GPoly (LC m)) :
    T.evθ m h1 θ [polyCode Fc ks m a] = T.evP m a := by
  have h := T.evθ_map_polyCode m h1 θ [a]
  simpa using h

/-- A polynomial code that is not zero by the test has a non-zero value (`tₘ` is
transcendental). -/
lemma evP_ne_zero_of_test (m : ℕ) (h1 : T.Tr (m + 1)) (a : GPoly (LC m))
    (ha : GPoly.isZero (MOr Fc ks m) a = false) : T.evP m a ≠ 0 := by
  rw [← T.aeval_toPoly_MPr m h1.of_succ a]
  intro h0
  refine h1 m (by omega) ⟨GPoly.toPoly (T.MPr m h1.of_succ) a, ?_, h0⟩
  rw [Ne, ← GPoly.isZero_iff (T.MPr m h1.of_succ), ha]
  exact Bool.false_ne_true

/-- A polynomial code that is zero by the test has the value zero. -/
lemma evP_eq_zero_of_test (m : ℕ) (h0 : T.Tr m) (a : GPoly (LC m))
    (ha : GPoly.isZero (MOr Fc ks m) a = true) : T.evP m a = 0 := by
  rw [← T.aeval_toPoly_MPr m h0 a, (GPoly.isZero_iff (T.MPr m h0) a).mp ha, map_zero]

/-- **The checked reduction**: the denominator does not vanish at `θ` and the integrand is
`∑_{j<n} (fpⱼ/D) θʲ`. -/
theorem nkTrP_eq (m : ℕ) (h1 : T.Tr (m + 1)) (Pp : List (GPoly (LC m)))
    (Nu De : GPoly (LC (m + 1))) (c : Red m)
    (hchk : nkTrChkP Fc ks m Pp Nu De c = true) (θ : L)
    (hθ : θ ^ Pp.length + ∑ i ∈ Finset.range Pp.length, T.evP m (Pp.getD i []) * θ ^ i = 0) :
    T.evθ m h1 θ De ≠ 0 ∧ T.evθ m h1 θ Nu / T.evθ m h1 θ De =
      ∑ j ∈ Finset.range Pp.length, T.evP m (c.fp.getD j []) / T.evP m c.D * θ ^ j := by
  simp only [nkTrChkP, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨-, hR⟩, hD⟩, hV⟩, hB⟩, hl⟩ := hchk
  have hP : T.evθ m h1 θ (nkPC Fc ks m Pp) = 0 := by rw [T.evθ_nkPC]; exact hθ
  have e1 := T.zeroModC_sound m h1 θ Pp _ hP hV
  have e2 := T.zeroModC_sound m h1 θ Pp _ hP hB
  rw [evθ_sub_MO, evθ_mul_MO, T.evθ_polyCode1, sub_eq_zero] at e1
  rw [evθ_sub_MO, evθ_mul_MO, evθ_mul_MO, T.evθ_polyCode1, T.evθ_map_polyCode, sub_eq_zero] at e2
  have hRne := T.evP_ne_zero_of_test m h1 c.R hR
  have hDne := T.evP_ne_zero_of_test m h1 c.D hD
  have hne : T.evθ m h1 θ De ≠ 0 := fun h0 ↦ hRne (by rw [← e1, h0, zero_mul])
  refine ⟨hne, ?_⟩
  rw [← hl, div_eq_iff hne]
  have hs : ∑ j ∈ Finset.range c.fp.length, T.evP m (c.fp.getD j []) / T.evP m c.D * θ ^ j =
      (∑ j ∈ Finset.range c.fp.length, T.evP m (c.fp.getD j []) * θ ^ j) / T.evP m c.D := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs, div_mul_eq_mul_div, eq_div_iff hDne]
  linear_combination -e2

/-- The shape of the curve, from a checked reduction. -/
lemma nkTrChkP_shape (m : ℕ) (Pp : List (GPoly (LC m))) (Nu De : GPoly (LC (m + 1))) (c : Red m)
    (hchk : nkTrChkP Fc ks m Pp Nu De c = true) :
    nkShape Fc ks m Pp = true ∧ c.fp.length = Pp.length := by
  simp only [nkTrChkP, Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact ⟨hchk.1.1.1.1.1, hchk.2⟩

end MTower

end Curves.MT
