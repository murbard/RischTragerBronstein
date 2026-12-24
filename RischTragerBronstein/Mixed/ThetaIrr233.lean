import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# (a233) `α(Y) + d·x` is irreducible over `C(x)`

For a field `K = C(x)` (`x` transcendental over `C`, every element of `K` a quotient of polynomials
in `x`), a monic `α ∈ C[Y]` of positive degree and `d ≠ 0` in `C`, the polynomial `α(Y) + d·x` is
irreducible in `K[Y]`: it has degree one in `x` (exchange the two variables, `swapXY`), and Gauss's
lemma carries the irreducibility from `C[x][Y]` to `K[Y]`.

This is the single place above `t = 0` of the curve `α(y) + d·x = t`, for every field of constants.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial

namespace Differential.Th233

section Swap

variable (k : Type*) [Field k]

/-- The exchange of the two variables of `k[X][Y]`, as a ring homomorphism. -/
noncomputable def swapXY : k[X][X] →+* k[X][X] :=
  eval₂RingHom (eval₂RingHom (C.comp C) X) (C X)

lemma swapXY_CC (a : k) : swapXY k (C (C a)) = C (C a) := by
  simp [swapXY]

lemma swapXY_CX : swapXY k (C X) = X := by
  simp [swapXY]

lemma swapXY_X : swapXY k X = C X := by
  simp [swapXY]

lemma swapXY_swapXY (p : k[X][X]) : swapXY k (swapXY k p) = p := by
  have h : (swapXY k).comp (swapXY k) = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext a
      simp [swapXY_CC]
    · simp [swapXY_CX, swapXY_X]
    · simp [swapXY_CX, swapXY_X]
  exact congrArg (fun f : k[X][X] →+* k[X][X] ↦ f p) h

/-- The exchange as a ring equivalence. -/
noncomputable def swapEquiv : k[X][X] ≃+* k[X][X] :=
  RingEquiv.ofRingHom (swapXY k) (swapXY k)
    (RingHom.ext (swapXY_swapXY k)) (RingHom.ext (swapXY_swapXY k))

lemma swapXY_map (α : k[X]) : swapXY k (α.map C) = C α := by
  have h : (swapXY k).comp (mapRingHom C) = C := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext a
      simp [swapXY_CC]
    · simp [swapXY_X]
  exact congrArg (fun f : k[X] →+* k[X][X] ↦ f α) h

end Swap

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `α(Y) + d·X` is irreducible in `k[X][Y]`. -/
lemma irr_bivariate (α : k[X]) (d : k) (hd : d ≠ 0) :
    Irreducible (α.map C + C (C d * X) : k[X][X]) := by
  have h1 : swapXY k (α.map C + C (C d * X)) = C (C d) * X + C α := by
    rw [map_add, swapXY_map, C_mul, map_mul, swapXY_CC, swapXY_CX]
    ring
  have h2 : Irreducible (C (C d) * X + C α : k[X][X]) := by
    have hCd : (C d : k[X]) ≠ 0 := C_ne_zero.mpr hd
    refine irreducible_of_degree_eq_one_of_isRelPrime_coeff (degree_linear hCd) ?_
    have : (C (C d) * X + C α : k[X][X]).coeff 1 = C d := by simp
    rw [this]
    exact (isUnit_C.mpr (IsUnit.mk0 d hd)).isRelPrime_right
  rw [← h1] at h2
  exact (MulEquiv.irreducible_iff (swapEquiv k).toMulEquiv).mp h2

/-- **`α(Y) + d·x` is irreducible over `C(x)`.** -/
theorem irr_const_add_x (x : K) (hx : Transcendental k x)
    (hgen : ∀ z : K, ∃ a b : k[X], z = aeval x a / aeval x b)
    (α : k[X]) (hα : α.Monic) (hd1 : 1 ≤ α.natDegree) (d : k) (hd : d ≠ 0) :
    Irreducible (α.map (algebraMap k K) + C (algebraMap k K d * x)) := by
  letI : Algebra k[X] K := (aeval x : k[X] →ₐ[k] K).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap k[X] K) := transcendental_iff_injective.mp hx
  haveI : FaithfulSMul k[X] K := (faithfulSMul_iff_algebraMap_injective k[X] K).mpr hinj
  haveI : IsFractionRing k[X] K := IsFractionRing.of_field k[X] K hgen
  set Q : k[X][X] := α.map C + C (C d * X) with hQ
  have hmon : Q.Monic := by
    have hlt : (C (C d * X) : k[X][X]).degree < (α.map C).degree := by
      rw [degree_map_eq_of_injective C_injective]
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_eq_natDegree hα.ne_zero]
      exact_mod_cast hd1
    exact (hα.map C).add_of_left hlt
  have hirr := (hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    (irr_bivariate α d hd)
  have hmap : Q.map (algebraMap k[X] K) =
      α.map (algebraMap k K) + C (algebraMap k K d * x) := by
    rw [hQ, Polynomial.map_add, Polynomial.map_map, Polynomial.map_C]
    congr 2
    · ext a
      change aeval x (C a) = _
      rw [aeval_C]
    · change aeval x (C d * X) = _
      rw [map_mul, aeval_C, aeval_X]
  rw [← hmap]
  exact hirr

end Differential.Th233
