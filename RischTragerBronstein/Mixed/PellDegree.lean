import RischTragerBronstein.Mixed.PellTwo

/-!
# Degree bounds for the linear identity

`natDegree_WdC_le`: `deg W_δ ≤ deg A + deg p + deg q`; `natDegree_WdX_lt`: one less for `d/dX`
(or `W_∂ = 0`). **`pell_two_deg`**: in `pell_two`, with `deg A = 2g + 1`,
`deg p ≤ n₁ + n₂` and `deg q + g + 1 ≤ n₁ + n₂` (the weight bound of `pell_of_principal`), the
polynomials satisfy `deg S₂ ≤ g + 1` and `deg Q₁ ≤ g`: the identity (L) is a finite linear
system.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace PellManin

variable {K : Type*} [Field K] [CharZero K] [Differential K]

lemma coeff_dC (z : K[X]) (k : ℕ) : (dC z).coeff k = (z.coeff k)′ := by
  induction z using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Derivation.leibniz, dC_X_pow, dC_C, smul_zero, zero_add,
      smul_eq_mul, mul_comm, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs
    · rfl
    · rw [map_zero]

lemma natDegree_dC_le (z : K[X]) : (dC z).natDegree ≤ z.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_dC, coeff_eq_zero_of_natDegree_lt hk, map_zero]

/-- `deg W_δ ≤ deg A + deg p + deg q` for the derivation of the coefficients. -/
lemma natDegree_WdC_le (p q A : K[X]) :
    (Wd dC p q A).natDegree ≤ A.natDegree + p.natDegree + q.natDegree := by
  have hp := natDegree_dC_le p
  have hq := natDegree_dC_le q
  have hA := natDegree_dC_le A
  have h1 : (A * (p * dC q - dC p * q)).natDegree ≤
      A.natDegree + p.natDegree + q.natDegree := by
    refine natDegree_mul_le.trans ?_
    have h2 : (p * dC q - dC p * q).natDegree ≤ p.natDegree + q.natDegree :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
        (natDegree_mul_le.trans (by omega)))
    omega
  have h6 : (p * q * dC A).natDegree ≤ A.natDegree + p.natDegree + q.natDegree := by
    refine natDegree_mul_le.trans ?_
    have := natDegree_mul_le (p := p) (q := q)
    omega
  unfold Wd
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h1)) h6)

lemma natDegree_mul_derivative (z w : K[X]) :
    (z * derivative w).natDegree + 1 ≤ z.natDegree + w.natDegree ∨ z * derivative w = 0 := by
  by_cases hw : w.natDegree = 0
  · right
    rw [derivative_of_natDegree_zero hw, mul_zero]
  · left
    have h1 := natDegree_mul_le (p := z) (q := derivative w)
    have h2 := natDegree_derivative_le w
    omega

/-- `deg W_∂ + 1 ≤ deg A + deg p + deg q`, or `W_∂ = 0`. -/
lemma natDegree_WdX_lt (p q A : K[X]) :
    (Wd dX p q A).natDegree + 1 ≤ A.natDegree + p.natDegree + q.natDegree ∨
      Wd dX p q A = 0 := by
  have hD : (p * derivative q - derivative p * q).natDegree + 1 ≤ p.natDegree + q.natDegree ∨
      p * derivative q - derivative p * q = 0 := by
    rcases natDegree_mul_derivative p q with h1 | h1 <;>
      rcases natDegree_mul_derivative q p with h2 | h2
    · left
      have := natDegree_sub_le (p * derivative q) (derivative p * q)
      rw [mul_comm (derivative p) q] at this ⊢
      omega
    · left
      rw [mul_comm (derivative p) q, h2, sub_zero]
      exact h1
    · left
      rw [h1, zero_sub, natDegree_neg, mul_comm (derivative p) q]
      omega
    · right
      rw [h1, mul_comm (derivative p) q, h2, sub_zero]
  have hAD : (A * (p * derivative q - derivative p * q)).natDegree + 1 ≤
      A.natDegree + p.natDegree + q.natDegree ∨
      A * (p * derivative q - derivative p * q) = 0 := by
    rcases hD with h | h
    · left
      have := natDegree_mul_le (p := A) (q := p * derivative q - derivative p * q)
      omega
    · right
      rw [h, mul_zero]
  have hE : (p * q * derivative A).natDegree + 1 ≤ A.natDegree + p.natDegree + q.natDegree ∨
      p * q * derivative A = 0 := by
    rcases natDegree_mul_derivative (p * q) A with h | h
    · left
      have := natDegree_mul_le (p := p) (q := q)
      omega
    · exact Or.inr h
  have hW : Wd dX p q A = A * (p * derivative q - derivative p * q) +
      A * (p * derivative q - derivative p * q) + p * q * derivative A := rfl
  rw [hW]
  rcases hAD with h1 | h1 <;> rcases hE with h2 | h2
  · left
    have h3 := natDegree_add_le (A * (p * derivative q - derivative p * q))
      (A * (p * derivative q - derivative p * q))
    have h4 := natDegree_add_le (A * (p * derivative q - derivative p * q) +
      A * (p * derivative q - derivative p * q)) (p * q * derivative A)
    omega
  · left
    rw [h2, add_zero]
    have h3 := natDegree_add_le (A * (p * derivative q - derivative p * q))
      (A * (p * derivative q - derivative p * q))
    omega
  · left
    rw [h1, add_zero, zero_add]
    exact h2
  · right
    rw [h1, h2, add_zero, add_zero]

/-- **The linear identity for two points, with the degree bounds.** -/
theorem pell_two_deg (A p q : K[X]) (g : ℕ) (κ c₁ c₂ β₁ β₂ : K) (n₁ n₂ : ℕ) (hκ : κ ≠ 0)
    (hA : A.natDegree = 2 * g + 1) (hpd : p.natDegree ≤ n₁ + n₂)
    (hqd : q.natDegree + g + 1 ≤ n₁ + n₂) (hc₁ : c₁′ = 0) (hc₂ : c₂′ = 0)
    (hK : p * p - A * (q * q) = C κ * ((X - C c₁) ^ (2 * n₁) * (X - C c₂) ^ (2 * n₂)))
    (hq₁ : q.eval c₁ ≠ 0) (hq₂ : 0 < n₂ → q.eval c₂ ≠ 0)
    (hp₁ : p.eval c₁ + q.eval c₁ * β₁ = 0)
    (hp₂ : 0 < n₂ → p.eval c₂ + q.eval c₂ * β₂ = 0) :
    ∃ S₂ Q₁ : K[X], S₂.natDegree ≤ g + 1 ∧ Q₁.natDegree ≤ g ∧
      2 * A * dC S₂ - S₂ * dC A =
        (X - C c₁) * (X - C c₂) * (2 * A * derivative Q₁ - Q₁ * derivative A) ∧
      S₂.eval c₁ = 2 * n₁ * β₁ * (c₁ - c₂) ∧
      (0 < n₂ → S₂.eval c₂ = 2 * n₂ * β₂ * (c₂ - c₁)) := by
  obtain ⟨S₂, Q₁, hW1, hW2, hL, hv₁, hv₂⟩ :=
    pell_two A p q κ c₁ c₂ β₁ β₂ n₁ n₂ hκ hc₁ hc₂ hK hq₁ hq₂ hp₁ hp₂
  have hE0 : (X - C c₁) ^ (2 * n₁) * (X - C c₂) ^ (2 * n₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero c₁)) (pow_ne_zero _ (X_sub_C_ne_zero c₂))
  have hN0 : p * p - A * (q * q) ≠ 0 := by rw [hK]; exact mul_ne_zero (C_ne_zero.mpr hκ) hE0
  have hNd : (p * p - A * (q * q)).natDegree = 2 * n₁ + 2 * n₂ := by
    rw [hK, natDegree_C_mul hκ, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c₁))
      (pow_ne_zero _ (X_sub_C_ne_zero c₂)), natDegree_pow, natDegree_pow, natDegree_X_sub_C,
      natDegree_X_sub_C, mul_one, mul_one]
  have hTd : ((X - C c₁) * (X - C c₂) : K[X]).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero c₁) (X_sub_C_ne_zero c₂), natDegree_X_sub_C,
      natDegree_X_sub_C]
  refine ⟨S₂, Q₁, ?_, ?_, hL, hv₁, hv₂⟩
  · by_cases hS : S₂ = 0
    · rw [hS, natDegree_zero]; exact Nat.zero_le _
    have h1 := congrArg natDegree hW1
    rw [natDegree_mul hN0 hS, hNd] at h1
    have h2 : (Wd dX p q A * ((X - C c₁) * (X - C c₂))).natDegree ≤
        (Wd dX p q A).natDegree + 2 := by
      refine natDegree_mul_le.trans ?_
      rw [hTd]
    rcases natDegree_WdX_lt p q A with h3 | h3
    · omega
    · rw [h3, zero_mul] at hW1
      exact absurd ((mul_eq_zero.mp hW1.symm).resolve_left hN0) hS
  · by_cases hQ : Q₁ = 0
    · rw [hQ, natDegree_zero]; exact Nat.zero_le _
    have h1 := congrArg natDegree hW2
    rw [natDegree_mul hN0 hQ, hNd] at h1
    have h3 := natDegree_WdC_le p q A
    omega

end PellManin
