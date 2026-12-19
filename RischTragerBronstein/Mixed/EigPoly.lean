import RischTragerBronstein.Curves.SecondKind

/-!
# Polynomial lemmas for the eigenfunction theorem on `yⁿ = G(x)` (a181)

A first-order equation `Q′ + (Θ/P) Q = B/Pᵏ` over rational functions, `P` squarefree, written
with `Q = U/V` as the polynomial identity

  `Pᵏ (U′V − UV′) + Θ U V Pᵏ⁻¹ = B V²`.

* `wronskian_mul`: `(X − a)(U′V − UV′)` for `U = (X − a)ᵘ U₁`, `V = (X − a)ᵛ V₁`;
* `loc_root`: at a simple root `a` of `P = (X − a) P₁`, if `B = 0` or the pole of `U/V` at `a`
  has order at least `k`, then `Θ(a) = (v − u) P₁(a)`: the "residue" of `Θ/P` at `a` is an
  integer;
* `loc_nonroot`: no pole of `U/V` away from the roots of `P`;
* `den_dvd`: over an algebraically closed field, if no `Θ(a)/P′(a)` (`P(a) = 0`) is an integer,
  then `V ∣ U Pᵏ⁻¹`, i.e. `Q Pᵏ⁻¹` is a polynomial;
* `rem_eq_zero`: the operator `S ↦ P S′ + Θₖ S` raises degrees by exactly `deg P − 1` when
  `s · lc P + coeff Θₖ (deg P − 1) ≠ 0` for every `s ∈ ℕ`, so a remainder of degree
  `< deg P − 1` of a solvable right-hand side vanishes.
-/

open Polynomial

namespace EigPoly

variable {K : Type*} [Field K]

lemma mul_derivative_pow_mul (a : K) (u : ℕ) (U₁ : K[X]) :
    (X - C a) * derivative ((X - C a) ^ u * U₁) =
      (X - C a) ^ u * (C (u : K) * U₁ + (X - C a) * derivative U₁) := by
  rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one]
  rcases u with _ | u
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

lemma wronskian_mul (a : K) (u v : ℕ) (U₁ V₁ : K[X]) :
    (X - C a) * (derivative ((X - C a) ^ u * U₁) * ((X - C a) ^ v * V₁) -
        (X - C a) ^ u * U₁ * derivative ((X - C a) ^ v * V₁)) =
      (X - C a) ^ (u + v) * ((C (u : K) - C (v : K)) * (U₁ * V₁) +
        (X - C a) * (derivative U₁ * V₁ - U₁ * derivative V₁)) := by
  have h1 := mul_derivative_pow_mul a u U₁
  have h2 := mul_derivative_pow_mul a v V₁
  rw [pow_add]
  linear_combination ((X - C a) ^ v * V₁) * h1 - ((X - C a) ^ u * U₁) * h2

/-- **The local exponent at a simple root of `P`.** -/
theorem loc_root (a : K) (P P₁ Θ B U V U₁ V₁ : K[X]) (u v k : ℕ) (hk : 1 ≤ k)
    (hP : P = (X - C a) * P₁) (hU : U = (X - C a) ^ u * U₁) (hV : V = (X - C a) ^ v * V₁)
    (hU₁ : U₁.eval a ≠ 0) (hV₁ : V₁.eval a ≠ 0) (hP₁ : P₁.eval a ≠ 0)
    (hB : B = 0 ∨ u + k ≤ v)
    (h : P ^ k * (derivative U * V - U * derivative V) + Θ * U * V * P ^ (k - 1) = B * V ^ 2) :
    Θ.eval a = ((v : K) - u) * P₁.eval a := by
  subst hP hU hV
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  rw [mul_pow, mul_pow] at h
  obtain ⟨R, hR⟩ : ∃ R : K[X], (X - C a) * (B * ((X - C a) ^ v * V₁) ^ 2) =
      (X - C a) ^ (u + v + k + 1) * ((X - C a) * R) := by
    rcases hB with rfl | hle
    · exact ⟨0, by simp⟩
    · obtain ⟨t, rfl⟩ : ∃ t, v = u + (k + 1) + t := ⟨v - (u + (k + 1)), by omega⟩
      exact ⟨B * (X - C a) ^ t * V₁ ^ 2, by ring⟩
  have hw := wronskian_mul a u v U₁ V₁
  have key : (X - C a) ^ (u + v + k + 1) * (P₁ ^ (k + 1) * ((C (u : K) - C (v : K)) * (U₁ * V₁) +
      (X - C a) * (derivative U₁ * V₁ - U₁ * derivative V₁)) + Θ * U₁ * V₁ * P₁ ^ k -
      (X - C a) * R) = 0 := by
    linear_combination (X - C a) * h - (X - C a) ^ (k + 1) * P₁ ^ (k + 1) * hw + hR
  have hbr := (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero a))
  have he := congrArg (eval a) hbr
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, sub_self, zero_mul,
    add_zero, sub_zero, eval_zero] at he
  have h2 : P₁.eval a ^ k * U₁.eval a * V₁.eval a *
      (Θ.eval a - ((v : K) - u) * P₁.eval a) = 0 := by
    linear_combination he
  have h3 : P₁.eval a ^ k * U₁.eval a * V₁.eval a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hP₁) hU₁) hV₁
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h3)

/-- **No pole away from the roots of `P`.** -/
theorem loc_nonroot [CharZero K] (a : K) (P Θ B U V U₁ V₁ : K[X]) (u v k : ℕ)
    (hU : U = (X - C a) ^ u * U₁) (hV : V = (X - C a) ^ v * V₁)
    (hU₁ : U₁.eval a ≠ 0) (hV₁ : V₁.eval a ≠ 0) (hPa : P.eval a ≠ 0)
    (h : P ^ k * (derivative U * V - U * derivative V) + Θ * U * V * P ^ (k - 1) = B * V ^ 2) :
    v ≤ u := by
  subst hU hV
  by_contra hlt
  obtain ⟨t, rfl⟩ : ∃ t, v = u + 1 + t := ⟨v - (u + 1), by omega⟩
  have hw := wronskian_mul a u (u + 1 + t) U₁ V₁
  have key : (X - C a) ^ (u + (u + 1 + t)) * (P ^ k * ((C (u : K) - C ((u + 1 + t : ℕ) : K)) *
      (U₁ * V₁) + (X - C a) * (derivative U₁ * V₁ - U₁ * derivative V₁)) +
      (X - C a) * (Θ * U₁ * V₁ * P ^ (k - 1)) - (X - C a) ^ (t + 2) * (B * V₁ ^ 2)) = 0 := by
    linear_combination (X - C a) * h - P ^ k * hw
  have hbr := (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero a))
  have he := congrArg (eval a) hbr
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, sub_self, zero_mul,
    add_zero, sub_zero, eval_zero, zero_pow (Nat.succ_ne_zero (t + 1))] at he
  have h3 : P.eval a ^ k * (U₁.eval a * V₁.eval a) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hPa) (mul_ne_zero hU₁ hV₁)
  have h4 : ((u : K) - ((u + 1 + t : ℕ) : K)) = 0 := by
    have h5 : ((u : K) - ((u + 1 + t : ℕ) : K)) * (P.eval a ^ k * (U₁.eval a * V₁.eval a)) = 0 := by
      linear_combination he
    exact (mul_eq_zero.mp h5).resolve_right h3
  have h6 : (u : K) = ((u + 1 + t : ℕ) : K) := sub_eq_zero.mp h4
  have := Nat.cast_injective h6
  omega

lemma eval_derivative_X_sub_C_mul (a : K) (P₁ : K[X]) :
    (derivative ((X - C a) * P₁)).eval a = P₁.eval a := by
  simp [derivative_mul]

/-- A simple root of a squarefree polynomial. -/
lemma exists_simple_root {P : K[X]} (hsq : Squarefree P) {a : K} (ha : P.eval a = 0) :
    ∃ P₁ : K[X], P = (X - C a) * P₁ ∧ P₁.eval a ≠ 0 := by
  obtain ⟨P₁, hP₁⟩ := dvd_iff_isRoot.mpr ha
  refine ⟨P₁, hP₁, fun h0 ↦ ?_⟩
  obtain ⟨P₂, hP₂⟩ := dvd_iff_isRoot.mpr h0
  have : (X - C a) * (X - C a) ∣ P := ⟨P₂, by rw [hP₁, hP₂]; ring⟩
  exact not_isUnit_X_sub_C a (hsq _ this)

/-- **The denominator of a solution divides `Pᵏ⁻¹`** (times the numerator). -/
theorem den_dvd [CharZero K] [IsAlgClosed K] (P Θ B U V : K[X]) (k : ℕ) (hk : 1 ≤ k)
    (hsq : Squarefree P) (hU : U ≠ 0) (hV : V ≠ 0)
    (hni : ∀ a : K, P.eval a = 0 → ∀ z : ℤ, Θ.eval a ≠ z * (derivative P).eval a)
    (h : P ^ k * (derivative U * V - U * derivative V) + Θ * U * V * P ^ (k - 1) = B * V ^ 2) :
    V ∣ U * P ^ (k - 1) := by
  classical
  have hP0 : P ≠ 0 := hsq.ne_zero
  have hUP : U * P ^ (k - 1) ≠ 0 := mul_ne_zero hU (pow_ne_zero _ hP0)
  rw [IsAlgClosed.dvd_iff_roots_le_roots hV hUP, Multiset.le_iff_count]
  intro a
  rw [count_roots, count_roots]
  obtain ⟨U₁, hU₁, hU₁d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd U hU a
  obtain ⟨V₁, hV₁, hV₁d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd V hV a
  have hU₁a : U₁.eval a ≠ 0 := fun h0 ↦ hU₁d (dvd_iff_isRoot.mpr h0)
  have hV₁a : V₁.eval a ≠ 0 := fun h0 ↦ hV₁d (dvd_iff_isRoot.mpr h0)
  set u := rootMultiplicity a U
  set v := rootMultiplicity a V
  by_cases hPa : P.eval a = 0
  · obtain ⟨P₁, hP₁, hP₁a⟩ := exists_simple_root hsq hPa
    have hle : v ≤ u + (k - 1) := by
      by_contra hlt
      have hloc := loc_root a P P₁ Θ B U V U₁ V₁ u v k hk hP₁ hU₁ hV₁ hU₁a hV₁a hP₁a
        (Or.inr (by omega)) h
      refine hni a hPa ((v : ℤ) - u) ?_
      rw [hloc, hP₁, eval_derivative_X_sub_C_mul]
      push_cast
      ring
    refine hle.trans ((le_rootMultiplicity_iff hUP).mpr ?_)
    rw [pow_add]
    refine mul_dvd_mul (hU₁ ▸ Dvd.intro _ rfl) (pow_dvd_pow_of_dvd ?_ _)
    exact hP₁ ▸ Dvd.intro _ rfl
  · have hle : v ≤ u := loc_nonroot a P Θ B U V U₁ V₁ u v k hU₁ hV₁ hU₁a hV₁a hPa h
    refine hle.trans ((le_rootMultiplicity_iff hUP).mpr ?_)
    exact Dvd.dvd.mul_right (hU₁ ▸ Dvd.intro _ rfl) _

/-- **The reduced remainder of a solvable right-hand side vanishes.** -/
theorem rem_eq_zero (P Θk B S S₁ Rem : K[X]) (hd : 1 ≤ P.natDegree)
    (hΘ : Θk.natDegree ≤ P.natDegree - 1)
    (hlead : ∀ s : ℕ, (s : K) * P.leadingCoeff + Θk.coeff (P.natDegree - 1) ≠ 0)
    (h₁ : P * derivative S₁ + Θk * S₁ = B) (h : B = P * derivative S + Θk * S + Rem)
    (hRem : Rem = 0 ∨ Rem.natDegree + 2 ≤ P.natDegree) : Rem = 0 := by
  by_contra hne
  have hRd : Rem.natDegree + 2 ≤ P.natDegree := hRem.resolve_left hne
  set W := S₁ - S with hWdef
  have hW : P * derivative W + Θk * W = Rem := by
    rw [hWdef, derivative_sub]
    linear_combination h₁ + h
  have hW0 : W ≠ 0 := fun h0 ↦ hne (by rw [← hW, h0]; simp)
  set w := W.natDegree with hw
  set d := P.natDegree with hdd
  have hc : Rem.coeff ((d - 1) + w) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : (Θk * W).coeff ((d - 1) + w) = Θk.coeff (d - 1) * W.coeff w :=
    coeff_mul_add_eq_of_natDegree_le hΘ le_rfl
  have h1 : (P * derivative W).coeff ((d - 1) + w) = P.leadingCoeff * (W.coeff w * w) := by
    rcases Nat.eq_zero_or_pos w with h0 | hpos
    · have : derivative W = 0 := derivative_of_natDegree_zero (hw ▸ h0)
      rw [this, h0]; simp
    · have e : (d - 1) + w = d + (w - 1) := by omega
      rw [e, coeff_mul_add_eq_of_natDegree_le le_rfl
        ((natDegree_derivative_le W).trans (le_of_eq (by rw [← hw]))), coeff_derivative,
        show w - 1 + 1 = w by omega]
      have : ((w - 1 : ℕ) : K) + 1 = w := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, show w - 1 + 1 = w by omega]
      rw [this]; rfl
  rw [← hW, coeff_add, h1, h2] at hc
  have hlc : W.coeff w ≠ 0 := by rw [hw]; exact leadingCoeff_ne_zero.mpr hW0
  have : W.coeff w * ((w : K) * P.leadingCoeff + Θk.coeff (d - 1)) = 0 := by
    linear_combination hc
  exact hlead w ((mul_eq_zero.mp this).resolve_left hlc)

end EigPoly
