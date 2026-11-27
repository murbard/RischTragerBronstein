import RischTragerBronstein.Elementary.RatFuncTower
import RischTragerBronstein.Liouville.PrimitivePoly
import RischTragerBronstein.Liouville.ExponentialPoly

/-!
# Transcendence of primitives and exponentials, from the equations they satisfy

Let `j : K → L` be a morphism of differential fields and `t ∈ L`.

* `exists_primitive_of_algebraic`: if `t′ = j η` and `t` is algebraic over `j K`, then `η` has a
  primitive in `K`.
* `exists_unit_of_algebraic_exp`: if `t′ = j η · t`, `t ≠ 0` and `t` is algebraic over `j K`, then
  `u′ = n η u` for some `n ≥ 1` and `u ≠ 0` in `K`.

Both by differentiating the minimal polynomial. So the transcendence hypotheses of a realization
(`TowerReal.inj₂`, `inj₃`) follow from facts about the previous level, which the deciders already
prove in the canonical tower.
-/

open Polynomial Differential

namespace Differential

variable {K L : Type*} [Field K] [Differential K] [Field L] [Differential L]

/-- A monic polynomial of least degree vanishing at `t`. -/
lemma exists_min_monic (j : K →+* L) (t : L) (P : K[X]) (hP : P ≠ 0) (hPt : eval₂ j t P = 0) :
    ∃ P₁ : K[X], P₁.Monic ∧ eval₂ j t P₁ = 0 ∧ 0 < P₁.natDegree ∧
      ∀ Q : K[X], eval₂ j t Q = 0 → Q.natDegree < P₁.natDegree → Q = 0 := by
  classical
  have hS : ∃ m : ℕ, ∃ Q : K[X], Q ≠ 0 ∧ eval₂ j t Q = 0 ∧ Q.natDegree = m :=
    ⟨_, P, hP, hPt, rfl⟩
  obtain ⟨Q₀, hQ0, hQt, hdeg⟩ := Nat.find_spec hS
  have hm : (Q₀ * C Q₀.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hQ0
  have hev : eval₂ j t (Q₀ * C Q₀.leadingCoeff⁻¹) = 0 := by rw [eval₂_mul, hQt, zero_mul]
  refine ⟨Q₀ * C Q₀.leadingCoeff⁻¹, hm, hev, ?_, fun Q hQ hlt ↦ ?_⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [eq_one_of_monic_natDegree_zero hm h0, eval₂_one] at hev
    exact one_ne_zero hev
  · by_contra hne
    rw [natDegree_mul_leadingCoeff_inv _ hQ0, hdeg] at hlt
    exact Nat.find_min hS hlt ⟨Q, hne, hQ, rfl⟩

variable (j : K →+* L) (hj : ∀ a : K, (j a)′ = j a′) (t : L)

include hj in
/-- **A primitive algebraic over `K` is in `K`, up to a constant**: `η` has a primitive in `K`. -/
theorem exists_primitive_of_algebraic [CharZero K] (η : K) (ht : t′ = j η) (P : K[X])
    (hP : P ≠ 0) (hPt : eval₂ j t P = 0) : ∃ v : K, v′ = η := by
  obtain ⟨P₁, hm, hev, hn, hmin⟩ := exists_min_monic j t P hP hPt
  set n := P₁.natDegree with hn'
  have hQt : eval₂ j t (implicitDeriv (C η) P₁) = 0 := by
    rw [← deriv_eval₂ j hj t (C η) (by rw [eval₂_C]; exact ht), hev, map_zero]
  have hQ : implicitDeriv (C η) P₁ = 0 := by
    by_contra hne
    refine hne (hmin _ hQt ((natDegree_lt_iff_degree_lt hne).mpr ?_))
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (show P₁.natDegree < k + 1 by omega)]
    rcases hk.eq_or_lt with rfl | hk'
    · rw [hn', hm.coeff_natDegree]; simp
    · rw [coeff_eq_zero_of_natDegree_lt hk']; simp
  have hc := congrArg (fun Q : K[X] ↦ Q.coeff (n - 1)) hQ
  simp only [coeff_implicitDeriv_C, coeff_zero] at hc
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1, hn', hm.coeff_natDegree, one_mul, ← hn'] at hc
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨-(P₁.coeff (n - 1)) / n, ?_⟩
  have h1 : (n : K) * (-(P₁.coeff (n - 1)) / n) = -(P₁.coeff (n - 1)) := by field_simp
  have h2 := congrArg (fun y : K ↦ y′) h1
  simp only [Derivation.leibniz, smul_eq_mul, map_neg] at h2
  have h3 : ((n : K))′ = 0 := by
    have := Derivation.map_natCast (Differential.deriv (R := K)) n
    exact this
  rw [h3, mul_zero, add_zero] at h2
  have hcn : (((n - 1 : ℕ) : K) + 1) = n := by
    rw [← Nat.cast_add_one, hn1]
  rw [hcn] at hc
  apply mul_left_cancel₀ hnK
  linear_combination h2 - hc

include hj in
/-- **An exponential algebraic over `K`**: `u′ = n η u` for some `n ≥ 1` and `u ≠ 0` in `K`. -/
theorem exists_unit_of_algebraic_exp (ht0 : t ≠ 0) (η : K) (ht : t′ = j η * t) (P : K[X])
    (hP : P ≠ 0) (hPt : eval₂ j t P = 0) :
    ∃ (n : ℕ) (u : K), 0 < n ∧ u ≠ 0 ∧ u′ = n * η * u := by
  obtain ⟨P₁, hm, hev, hn, hmin⟩ := exists_min_monic j t P hP hPt
  set n := P₁.natDegree with hn'
  have hQt : eval₂ j t (implicitDeriv (C η * X) P₁ - C ((n : K) * η) * P₁) = 0 := by
    rw [eval₂_sub, eval₂_mul, hev, mul_zero, sub_zero,
      ← deriv_eval₂ j hj t (C η * X) (by rw [eval₂_mul, eval₂_C, eval₂_X]; exact ht), hev,
      map_zero]
  have hQ : implicitDeriv (C η * X) P₁ - C ((n : K) * η) * P₁ = 0 := by
    by_contra hne
    refine hne (hmin _ hQt ((natDegree_lt_iff_degree_lt hne).mpr ?_))
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub, coeff_C_mul, coeff_implicitDeriv_C_mul_X]
    rcases hk.eq_or_lt with rfl | hk'
    · rw [hn', hm.coeff_natDegree]; simp; ring
    · rw [coeff_eq_zero_of_natDegree_lt hk']; simp
  have hc := congrArg (fun Q : K[X] ↦ Q.coeff 0) hQ
  simp only [coeff_sub, coeff_C_mul, coeff_implicitDeriv_C_mul_X, coeff_zero, Nat.cast_zero,
    zero_mul, mul_zero, add_zero] at hc
  refine ⟨n, P₁.coeff 0, hn, fun h0 ↦ ?_, by linear_combination hc⟩
  obtain ⟨P₂, hP₂⟩ := X_dvd_iff.mpr h0
  have hP₂0 : P₂ ≠ 0 := fun h ↦ hm.ne_zero (by rw [hP₂, h, mul_zero])
  have hev₂ : eval₂ j t P₂ = 0 := by
    rw [hP₂, eval₂_mul, eval₂_X] at hev
    exact (mul_eq_zero.mp hev).resolve_left ht0
  refine hP₂0 (hmin P₂ hev₂ ?_)
  rw [hn', hP₂, natDegree_X_mul hP₂0]
  omega

end Differential
