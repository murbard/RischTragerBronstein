import RischTragerBronstein.Mixed.PellDegree

/-!
# The linear identity for `r` points

`pell_linear` for `E = ∏ⱼ (X − cⱼ)^{2nⱼ}`, `T = ∏ⱼ (X − cⱼ)`, the `cⱼ` distinct constants of the
derivation (`j : Fin r`): **`pell_multi`** gives `S`, `Q` with `deg S < g + r`, `deg Q ≤ g`, the
linear identity

  (L)  `2A·δS − S·δA = T·(2A·Q′ − Q·A′)`

and the values `S(cⱼ) = 2nⱼβⱼ ∏_{i ≠ j} (cⱼ − cᵢ)` wherever `nⱼ > 0` (from `p(cⱼ) + q(cⱼ)βⱼ = 0`,
`q(cⱼ) ≠ 0`). Points with `nⱼ = 0` are allowed: nothing is asked there. This generalizes
`pell_two`, `pell_two_deg`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace PellManin

variable {K : Type*} [Field K] [CharZero K] [Differential K]

lemma dC_prod_eq_zero {ι : Type*} (s : Finset ι) (f : ι → K[X]) (h : ∀ i ∈ s, dC (f i) = 0) :
    dC (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]
    simp

/-- `E′ T = E u` for `E = ∏ (X − cⱼ)^{eⱼ}`, `T = ∏ (X − cⱼ)`, `u = ∑ eⱼ ∏_{i ≠ j} (X − cᵢ)`. -/
lemma derivative_prod_pow_mul {r : ℕ} (c : Fin r → K) (e : Fin r → ℕ) :
    derivative (∏ j, (X - C (c j)) ^ e j) * ∏ j, (X - C (c j)) =
      (∏ j, (X - C (c j)) ^ e j) *
        ∑ j, C ((e j : ℕ) : K) * ∏ i ∈ Finset.univ.erase j, (X - C (c i)) := by
  classical
  rw [derivative_prod_finset, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := derivative_pow_mul (c j) (e j)
  have h2 : ∏ i, (X - C (c i)) = (X - C (c j)) * ∏ i ∈ Finset.univ.erase j, (X - C (c i)) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ X - C (c i)) (Finset.mem_univ j)).symm
  have h3 : ∏ i, (X - C (c i)) ^ e i =
      (X - C (c j)) ^ e j * ∏ i ∈ Finset.univ.erase j, (X - C (c i)) ^ e i :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (X - C (c i)) ^ e i) (Finset.mem_univ j)).symm
  rw [h2, h3]
  linear_combination (∏ i ∈ Finset.univ.erase j, (X - C (c i)) ^ e i) *
    (∏ i ∈ Finset.univ.erase j, (X - C (c i))) * h1

/-- **The linear identity for `r` points, with the degree bounds.** -/
theorem pell_multi (A p q : K[X]) (g : ℕ) (κ : K) {r : ℕ} (hr : 0 < r) (c β : Fin r → K)
    (n : Fin r → ℕ) (hκ : κ ≠ 0) (hA : A.natDegree = 2 * g + 1)
    (hpd : p.natDegree ≤ ∑ j, n j) (hqd : q.natDegree + g + 1 ≤ ∑ j, n j)
    (hc' : ∀ j, (c j)′ = 0)
    (hK : p * p - A * (q * q) = C κ * ∏ j, (X - C (c j)) ^ (2 * n j))
    (hq : ∀ j, 0 < n j → q.eval (c j) ≠ 0)
    (hp : ∀ j, 0 < n j → p.eval (c j) + q.eval (c j) * β j = 0) :
    ∃ S Q : K[X], S.natDegree < g + r ∧ Q.natDegree ≤ g ∧
      2 * A * dC S - S * dC A =
        (∏ j, (X - C (c j))) * (2 * A * derivative Q - Q * derivative A) ∧
      ∀ j, 0 < n j → S.eval (c j) =
        2 * n j * β j * ∏ i ∈ Finset.univ.erase j, (c j - c i) := by
  classical
  set E : K[X] := ∏ j, (X - C (c j)) ^ (2 * n j) with hE
  set T : K[X] := ∏ j, (X - C (c j)) with hT
  set u : K[X] := ∑ j, C ((2 * n j : ℕ) : K) * ∏ i ∈ Finset.univ.erase j, (X - C (c i)) with hu
  have hE0 : E ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)
  have hT0 : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero _
  have hδE : dC E = 0 := dC_prod_eq_zero _ _ fun j _ ↦ by
    rw [Derivation.leibniz_pow, dC_X_sub_C (c j) (hc' j)]
    simp
  have hδT : dC T = 0 := dC_prod_eq_zero _ _ fun j _ ↦ dC_X_sub_C (c j) (hc' j)
  have hE' : derivative E * T = E * u := derivative_prod_pow_mul c fun j ↦ 2 * n j
  have hcop : IsCoprime E q := IsCoprime.prod_left fun j _ ↦ by
    rcases Nat.eq_zero_or_pos (n j) with h | h
    · rw [h, mul_zero, pow_zero]
      exact isCoprime_one_left
    · exact (isCoprime_X_sub_C_of_eval (hq j h)).pow_left
  obtain ⟨S, Q, hW1, hW2, hL, hV⟩ := pell_linear A p q E T u κ hκ hK hE0 hδE hδT hE' hcop
  have hN0 : p * p - A * (q * q) ≠ 0 := by rw [hK]; exact mul_ne_zero (C_ne_zero.mpr hκ) hE0
  have hNd : (p * p - A * (q * q)).natDegree = 2 * ∑ j, n j := by
    rw [hK, natDegree_C_mul hκ, hE,
      natDegree_prod _ _ fun j _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hTd : T.natDegree = r := by
    rw [hT, natDegree_prod _ _ fun j _ ↦ X_sub_C_ne_zero _]
    simp
  refine ⟨S, Q, ?_, ?_, hL, fun j hj ↦ ?_⟩
  · by_cases hS : S = 0
    · rw [hS, natDegree_zero]; omega
    have h1 := congrArg natDegree hW1
    rw [natDegree_mul hN0 hS, hNd] at h1
    have h2 : (Wd dX p q A * T).natDegree ≤ (Wd dX p q A).natDegree + r := by
      refine natDegree_mul_le.trans ?_
      rw [hTd]
    rcases natDegree_WdX_lt p q A with h3 | h3
    · omega
    · rw [h3, zero_mul] at hW1
      exact absurd ((mul_eq_zero.mp hW1.symm).resolve_left hN0) hS
  · by_cases hQ : Q = 0
    · rw [hQ, natDegree_zero]; exact Nat.zero_le _
    have h1 := congrArg natDegree hW2
    rw [natDegree_mul hN0 hQ, hNd] at h1
    have h3 := natDegree_WdC_le p q A
    omega
  · have h := congrArg (eval (c j)) hV
    have hTj : T.eval (c j) = 0 := by
      rw [hT, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have huj : u.eval (c j) = (2 * n j : ℕ) * ∏ i ∈ Finset.univ.erase j, (c j - c i) := by
      rw [hu, eval_finsetSum, Finset.sum_eq_single j]
      · rw [eval_mul, eval_C, eval_prod]
        simp
      · intro i _ hij
        rw [eval_mul, eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) (by simp),
          mul_zero]
      · intro h0
        exact absurd (Finset.mem_univ j) h0
    rw [eval_mul, eval_sub, eval_mul, eval_mul, eval_mul, hTj, huj, mul_zero, zero_sub] at h
    have hpj : p.eval (c j) = -(q.eval (c j) * β j) := by linear_combination hp j hj
    rw [hpj] at h
    apply mul_left_cancel₀ (hq j hj)
    rw [h]
    push_cast
    ring

end PellManin
