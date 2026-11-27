import RischTragerBronstein.Mixed.KumConic
import RischTragerBronstein.Algebraic.Genus0

/-!
# Conics in general, in every realization

On `y² = a x² + b x + c` (`a ≠ 0`, `b² ≠ 4ac`) every element of the function field has an
elementary integral (`genus0_elementary_gen`, no rational point needed: `√a` is adjoined).
`kum_genus0`: hence, in every realization of this conic generating its field, every value is
elementarily integrable — in particular `⟦e⟧` for every expression `e` in `x`, `y`. No canonical
form is involved.

`inHyp_of_mem`: `C(x)(y) = C(x) + C(x) y` when `y² ∈ C(x)`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

universe u

/-- `C(x)(y) = C(x) + C(x) y` when `y² ∈ C(x)`. -/
lemma inHyp_of_mem {C L : Type*} [Field C] [Field L] [Algebra C L] (x y : L)
    (hy : y ^ 2 ∈ C⟮x⟯) (z : L) (hz : z ∈ C⟮x⟯⟮y⟯) : InHyp C x y z := by
  have hint : IsIntegral C⟮x⟯ y := by
    refine ⟨X ^ 2 - Polynomial.C ⟨y ^ 2, hy⟩, monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_self _
  have hz' : z ∈ Algebra.adjoin C⟮x⟯ ({y} : Set L) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hz
  clear hz
  induction hz' using Algebra.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff] at hw
    exact ⟨0, 1, zero_mem _, one_mem _, by rw [hw]; ring⟩
  | algebraMap r => exact ⟨r, 0, r.2, zero_mem _, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨α₁, β₁, hα₁, hβ₁, rfl⟩ := hu
    obtain ⟨α₂, β₂, hα₂, hβ₂, rfl⟩ := hv
    exact ⟨α₁ + α₂, β₁ + β₂, add_mem hα₁ hα₂, add_mem hβ₁ hβ₂, by ring⟩
  | mul u v _ _ hu hv =>
    obtain ⟨α₁, β₁, hα₁, hβ₁, rfl⟩ := hu
    obtain ⟨α₂, β₂, hα₂, hβ₂, rfl⟩ := hv
    exact ⟨α₁ * α₂ + β₁ * β₂ * y ^ 2, α₁ * β₂ + β₁ * α₂,
      add_mem (mul_mem hα₁ hα₂) (mul_mem (mul_mem hβ₁ hβ₂) hy),
      add_mem (mul_mem hα₁ hβ₂) (mul_mem hβ₁ hα₂), by ring⟩

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **Every value in a realization of a conic is elementarily integrable.** -/
theorem kum_genus0 (a b c : ℚ) (ha : a ≠ 0) (hdisc : b ^ 2 - 4 * a * c ≠ 0)
    {ks : (m : ℕ) → KindC m} (T : MTower (kumC 2 [c, b, a]) ks Cc L)
    (hgen : ∀ z : L, z ∈ T.F 0) (f : L) : HasElementaryIntegral f := by
  have hy : T.S.y ^ 2 = algebraMap Cc L (a : Cc) * T.S.x ^ 2 + algebraMap Cc L (b : Cc) * T.S.x +
      algebraMap Cc L (c : Cc) := by
    rw [kumC_hy 2 (by norm_num) [c, b, a] T]
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, map_add, map_mul, aeval_C, aeval_X, eq_ratCast]
    ring
  have hy2 : T.S.y ^ 2 ∈ Cc⟮T.S.x⟯ := by
    rw [hy]
    have hx : T.S.x ∈ Cc⟮T.S.x⟯ := mem_adjoin_simple_self Cc T.S.x
    exact add_mem (add_mem (mul_mem (Cc⟮T.S.x⟯.algebraMap_mem _) (pow_mem hx 2))
      (mul_mem (Cc⟮T.S.x⟯.algebraMap_mem _) hx)) (Cc⟮T.S.x⟯.algebraMap_mem _)
  exact genus0_elementary_gen T.hC T.S.x T.S.y T.hx (a : Cc) (b : Cc) (c : Cc)
    (by exact_mod_cast ha) (by exact_mod_cast hdisc) hy
    (fun z ↦ inHyp_of_mem T.S.x T.S.y hy2 z (hgen z)) f

/-- The check on the conic. -/
def genus0OK (q : CPoly ℚ) : Bool :=
  match trim q with
  | [c, b, a] => decide (a ≠ 0) && decide (b ^ 2 - 4 * a * c ≠ 0)
  | _ => false

end Curves.MT.Front
