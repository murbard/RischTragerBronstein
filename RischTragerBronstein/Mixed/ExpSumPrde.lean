import RischTragerBronstein.Mixed.ExpSumParam

/-!
# The parametric Risch equation over `C(x)`: a solution, inside a differential field

`Differential.XB.no_rde_of_prde` (`ExpSumParam.lean`) is the completeness of
`CPoly.prdeRationalG` stated inside a differential field `E`. Here its soundness:

* **`Differential.XB.rde_of_prde`**: `prdeRationalG χ 1 A₀ A₁ D = some (c, Y)` gives
  `y = Y/D ∈ C(x)` with `y′ + χ y = A₀/D − c A₁/D`;
* **`Differential.XB.prde_const_unique`**: if moreover `prdeRationalG χ 1 A₁ 0 D = none`
  (`z′ + χ z = A₁/D` has no solution), a solution `(k, z)` of `z′ + χ z = A₀/D + k A₁/D` with
  `k` any constant of `E` has `k = −c`: the constant is determined.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP

section Prde

variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

open CPoly in
set_option maxHeartbeats 1600000 in
-- the fraction field `C(x)` of `C[x]` inside `E`
/-- **A solution of the parametric Risch equation, in `E`.** -/
theorem rde_of_prde {R : Type} [Field R] [DecidableEq R] [CharZero R] (ι : R →+* E)
    (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) (Gn A₀ A₁ D : CPoly R)
    (hD0 : toPoly D ≠ 0) (c : R) (Y : CPoly R)
    (h : prdeRationalG Gn [1] A₀ A₁ D = some (c, Y)) :
    ∃ y ∈ Fl x [], y′ + eval₂ ι x (toPoly Gn) * y =
      eval₂ ι x (toPoly A₀) / eval₂ ι x (toPoly D) -
        ι c * (eval₂ ι x (toPoly A₁) / eval₂ ι x (toPoly D)) := by
  classical
  have htrx : Transcendental (constants E) x :=
    transcendental_of_deriv_ne_zero (fun _ ↦ rfl) (by rw [hx]; exact one_ne_zero)
  have hw : x′ = aeval x (1 : (constants E)[X]) := by rw [hx, map_one]
  let _ := algebraAdjoinSimple (F := constants E) x
  let _ : Differential (constants E)[X] := polynomialOfDeriv (1 : (constants E)[X])
  let _ : Differential (constants E)⟮x⟯ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple x 1 hw)
  have hFR : IsFractionRing (constants E)[X] (constants E)⟮x⟯ :=
    isFractionRing_adjoin_simple x htrx
  have hDA : DifferentialAlgebra (constants E)[X] (constants E)⟮x⟯ :=
    differentialAlgebra_adjoin_simple x 1 hw
  have hDd : ∀ P : (constants E)[X], P′ = derivative P := fun P ↦
    implicitDeriv_one_of_trivial (fun _ ↦ rfl) P
  obtain ⟨ιc, hιc⟩ : ∃ ιc : R →+* constants E, ∀ r, ((ιc r : constants E) : E) = ι r :=
    ⟨ι.codRestrict (constants E) hι, fun _ ↦ rfl⟩
  have hφ : ∀ Q : CPoly R, ((algebraMap (constants E)[X] (constants E)⟮x⟯
      ((toPoly Q).map ιc) : (constants E)⟮x⟯) : E) = eval₂ ι x (toPoly Q) := fun Q ↦ by
    rw [algebraMap_adjoinSimple, aeval_def, eval₂_map]
    have hcomp : (algebraMap (constants E) E).comp ιc = ι := RingHom.ext fun r ↦ hιc r
    rw [hcomp]
  have hφc : ((algebraMap (constants E)[X] (constants E)⟮x⟯ (C (ιc c)) : (constants E)⟮x⟯) : E) =
      ι c := by
    rw [algebraMap_adjoinSimple, aeval_C, ← hιc]
    rfl
  have h1 : toPoly ([1] : CPoly R) = 1 := by simp [CPoly.toPoly]
  have hφ1 : ((algebraMap (constants E)[X] (constants E)⟮x⟯
      (Polynomial.map ιc 1) : (constants E)⟮x⟯) : E) = 1 := by
    rw [Polynomial.map_one, map_one]
    rfl
  have key := prdeRationalG_sound (K := (constants E)⟮x⟯) ιc hDd (Gd := [1]) hD0
    (by rw [h1]; exact one_ne_zero) h
  obtain ⟨y, hy⟩ : ∃ y : (constants E)⟮x⟯, y =
      algebraMap (constants E)[X] (constants E)⟮x⟯ ((toPoly Y).map ιc) /
        algebraMap (constants E)[X] (constants E)⟮x⟯ ((toPoly D).map ιc) := ⟨_, rfl⟩
  rw [← hy] at key
  refine ⟨(y : E), y.2, ?_⟩
  have key' := congrArg Subtype.val key
  simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div,
    AddSubgroupClass.coe_sub, hφ, hφc, h1, hφ1, div_one] at key'
  exact key'

/-- **The constant of the parametric equation is determined** when the second right-hand side
alone has no solution. -/
theorem prde_const_unique {R : Type} [Field R] [DecidableEq R] [CharZero R] (ι : R →+* E)
    (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) (Gn A₀ A₁ D : CPoly R)
    (hGn : CPoly.toPoly Gn ≠ 0) (hD0 : CPoly.toPoly D ≠ 0) (c : R) (Y : CPoly R)
    (h : CPoly.prdeRationalG Gn [1] A₀ A₁ D = some (c, Y))
    (h' : CPoly.prdeRationalG Gn [1] A₁ [] D = none) (k z : E) (hk : k′ = 0)
    (hz : z ∈ Fl x [])
    (heq : z′ + eval₂ ι x (CPoly.toPoly Gn) * z =
      eval₂ ι x (CPoly.toPoly A₀) / eval₂ ι x (CPoly.toPoly D) +
        k * (eval₂ ι x (CPoly.toPoly A₁) / eval₂ ι x (CPoly.toPoly D))) : k = -ι c := by
  obtain ⟨y, hy, hyeq⟩ := rde_of_prde ι hι x hx Gn A₀ A₁ D hD0 c Y h
  by_contra hne
  have hkc : k + ι c ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
  have hkc' : (k + ι c)′ = 0 := by rw [map_add, hk, hι, add_zero]
  have hinv : ((k + ι c)⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, hkc', smul_zero]
  have hwd : (z - y)′ + eval₂ ι x (CPoly.toPoly Gn) * (z - y) =
      (k + ι c) * (eval₂ ι x (CPoly.toPoly A₁) / eval₂ ι x (CPoly.toPoly D)) := by
    rw [map_sub]
    linear_combination heq - hyeq
  refine no_rde_of_prde ι hι x hx Gn A₁ [] D hGn hD0 h' 0 ((k + ι c)⁻¹ * (z - y))
    (by simp) (mul_mem (const_mem_Fl x [] hinv) (sub_mem hz hy)) ?_
  rw [Derivation.leibniz, hinv]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_mul]
  rw [show (k + ι c)⁻¹ * (z - y)′ + eval₂ ι x (CPoly.toPoly Gn) * ((k + ι c)⁻¹ * (z - y)) =
    (k + ι c)⁻¹ * ((z - y)′ + eval₂ ι x (CPoly.toPoly Gn) * (z - y)) by ring, hwd, ← mul_assoc,
    inv_mul_cancel₀ hkc, one_mul]

end Prde

end XB

end Differential
