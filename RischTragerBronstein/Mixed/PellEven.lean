import RischTragerBronstein.Mixed.PellDiff

/-!
# The linear identity without a bound on the degrees of the Pell data (any degree of `A`)

On `y² = A(x)` with `deg A` even there are two places at infinity (or one, not rational), and a
function with the finite divisor `∑ nⱼ (Pⱼ − ιPⱼ)` may have any order `λ` at them: its Pell data
`p² − A q² = κ ∏ (X − cⱼ)^{2nⱼ}` have `deg p`, `deg q` unbounded (they grow with `|λ|`; for
`n = 0` this is the classical Pell–Abel equation `p² − A q² = κ`). The polynomials `S`, `Q` of
the linear identity (L) are bounded all the same, by two expressions of each:

  `q S = 2 p′ T − p u`,   `p S = (2 A q′ + q A′) T − A q u`,
  `q Q = 2 δp − (δκ/κ) p`,   `p Q = 2 A δq + q δA − (δκ/κ) A q`,

so `2 deg S ≤ deg A + 2r − 2` and `2 deg Q ≤ deg A`: with `deg A ≤ 2g + 1`, `deg S < g + r` and
`deg Q ≤ g` (for `deg A = 2g + 1` the bounds of `pell_multi`; for `deg A = 2g`, i.e. genus
`g − 1`, one more coefficient of `S` — the residue at infinity — and one more of `Q`).
**`pell_multi_gen`**: `pell_multi` without the hypotheses on `deg p`, `deg q` and for any degree
of `A`. **`pell_multi_none_gen`**: `pell_multi_none` likewise; the certificate `CertD P g ts c`
is the same object, with `g = ⌊deg P / 2⌋`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace PellManin

section Ring

variable {R : Type*} [CommRing R]

lemma p_mul_Wd (d : Derivation ℤ R R) (p q A : R) :
    p * Wd d p q A = (p * p - A * (q * q)) * (2 * A * d q + q * d A) -
      A * q * d (p * p - A * (q * q)) := by
  simp only [Wd, map_sub, Derivation.leibniz, smul_eq_mul]
  ring

lemma Wd_zero_left (d : Derivation ℤ R R) (q A : R) : Wd d 0 q A = 0 := by
  simp [Wd]

lemma Wd_zero_right (d : Derivation ℤ R R) (p A : R) : Wd d p 0 A = 0 := by
  simp [Wd]

end Ring

variable {K : Type*} [Field K] [CharZero K] [Differential K]

lemma natDegree_two_mul_le (z : K[X]) : (2 * z).natDegree ≤ z.natDegree := by
  rw [two_mul]
  exact (natDegree_add_le _ _).trans (max_le le_rfl le_rfl)

/-- **The linear identity for `r` points, with the degree bounds, for Pell data of any degree
and `A` of any degree at most `2g + 1`.** -/
theorem pell_multi_gen (A p q : K[X]) (g : ℕ) (κ : K) {r : ℕ} (hr : 0 < r) (c β : Fin r → K)
    (n : Fin r → ℕ) (hκ : κ ≠ 0) (hA : A.natDegree ≤ 2 * g + 1)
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
  set N := p * p - A * (q * q) with hN
  have hN0 : N ≠ 0 := by rw [hK]; exact mul_ne_zero (C_ne_zero.mpr hκ) hE0
  have hTd : T.natDegree ≤ r := by
    rw [hT, natDegree_prod _ _ fun j _ ↦ X_sub_C_ne_zero _]
    simp
  have hud : u.natDegree ≤ r - 1 := by
    rw [hu]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod _ _ fun i _ ↦ X_sub_C_ne_zero _]
    simp
  -- the logarithmic derivatives of the norm
  have hdN1 : dX N * T = N * u := by
    rw [hK, Derivation.leibniz, dX_apply, dX_apply, derivative_C, smul_zero, add_zero,
      smul_eq_mul, mul_assoc, hE', mul_assoc]
  have hdN2 : dC N = C (κ′ / κ) * N := by
    rw [hK, Derivation.leibniz, hδE, dC_C]
    simp only [smul_eq_mul, mul_zero, zero_add]
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hκ, mul_comm]
  -- `W = 0` when `p = 0` or `q = 0`
  have hW0X : p = 0 ∨ q = 0 → Wd dX p q A = 0 := by
    rintro (h | h)
    · rw [h]; exact Wd_zero_left _ _ _
    · rw [h]; exact Wd_zero_right _ _ _
  have hW0C : p = 0 ∨ q = 0 → Wd dC p q A = 0 := by
    rintro (h | h)
    · rw [h]; exact Wd_zero_left _ _ _
    · rw [h]; exact Wd_zero_right _ _ _
  refine ⟨S, Q, ?_, ?_, hL, fun j hj ↦ ?_⟩
  · by_cases hS : S = 0
    · rw [hS, natDegree_zero]; omega
    have hpq : ¬ (p = 0 ∨ q = 0) := fun h ↦ hS (by
      rw [hW0X h, zero_mul] at hW1
      exact (mul_eq_zero.mp hW1.symm).resolve_left hN0)
    push Not at hpq
    obtain ⟨hp0, hq0⟩ := hpq
    have hpS : p * S = (2 * A * derivative q + q * derivative A) * T - A * q * u := by
      have hpW := p_mul_Wd dX p q A
      rw [← hN] at hpW
      have key : N * (p * S - ((2 * A * derivative q + q * derivative A) * T - A * q * u)) = 0 := by
        rw [← dX_apply q, ← dX_apply A]
        linear_combination T * hpW - p * hW1 - A * q * hdN1
      exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hN0)
    have h1 : (q * S).natDegree + 1 ≤ p.natDegree + r := by
      rw [hV]
      have ha : (2 * derivative p * T).natDegree + 1 ≤ p.natDegree + r := by
        rcases natDegree_mul_derivative (2 * T) p with h | h
        · have h2 := natDegree_two_mul_le T
          rw [show 2 * derivative p * T = 2 * T * derivative p by ring]
          omega
        · rw [show 2 * derivative p * T = 2 * T * derivative p by ring, h, natDegree_zero]
          omega
      have hb : (p * u).natDegree + 1 ≤ p.natDegree + r := by
        have := natDegree_mul_le (p := p) (q := u)
        omega
      have := natDegree_sub_le (2 * derivative p * T) (p * u)
      omega
    have h2 : (p * S).natDegree + 1 ≤ A.natDegree + q.natDegree + r := by
      rw [hpS]
      have ha : (2 * A * derivative q * T).natDegree + 1 ≤ A.natDegree + q.natDegree + r := by
        rcases natDegree_mul_derivative (2 * (A * T)) q with h | h
        · have h2 := natDegree_two_mul_le (A * T)
          have h3 := natDegree_mul_le (p := A) (q := T)
          rw [show 2 * A * derivative q * T = 2 * (A * T) * derivative q by ring]
          omega
        · rw [show 2 * A * derivative q * T = 2 * (A * T) * derivative q by ring, h,
            natDegree_zero]
          omega
      have hb : (q * derivative A * T).natDegree + 1 ≤ A.natDegree + q.natDegree + r := by
        rcases natDegree_mul_derivative (q * T) A with h | h
        · have h3 := natDegree_mul_le (p := q) (q := T)
          rw [show q * derivative A * T = q * T * derivative A by ring]
          omega
        · rw [show q * derivative A * T = q * T * derivative A by ring, h, natDegree_zero]
          omega
      have hc : (A * q * u).natDegree + 1 ≤ A.natDegree + q.natDegree + r := by
        have h3 := natDegree_mul_le (p := A * q) (q := u)
        have h4 := natDegree_mul_le (p := A) (q := q)
        omega
      have h5 := natDegree_sub_le ((2 * A * derivative q + q * derivative A) * T) (A * q * u)
      have h6 : ((2 * A * derivative q + q * derivative A) * T).natDegree ≤
          max (2 * A * derivative q * T).natDegree (q * derivative A * T).natDegree := by
        rw [add_mul]
        exact natDegree_add_le _ _
      omega
    rw [natDegree_mul hq0 hS] at h1
    rw [natDegree_mul hp0 hS] at h2
    omega
  · by_cases hQ : Q = 0
    · rw [hQ, natDegree_zero]; exact Nat.zero_le _
    have hpq : ¬ (p = 0 ∨ q = 0) := fun h ↦ hQ (by
      rw [hW0C h] at hW2
      exact (mul_eq_zero.mp hW2.symm).resolve_left hN0)
    push Not at hpq
    obtain ⟨hp0, hq0⟩ := hpq
    have hqQ : q * Q = 2 * dC p - C (κ′ / κ) * p := by
      have hqW := q_mul_Wd dC p q A
      rw [← hN] at hqW
      have key : N * (q * Q - (2 * dC p - C (κ′ / κ) * p)) = 0 := by
        linear_combination hqW - q * hW2 - p * hdN2
      exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hN0)
    have hpQ : p * Q = 2 * A * dC q + q * dC A - C (κ′ / κ) * (A * q) := by
      have hpW := p_mul_Wd dC p q A
      rw [← hN] at hpW
      have key : N * (p * Q - (2 * A * dC q + q * dC A - C (κ′ / κ) * (A * q))) = 0 := by
        linear_combination hpW - p * hW2 - A * q * hdN2
      exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hN0)
    have hdp := natDegree_dC_le p
    have hdq := natDegree_dC_le q
    have hdA := natDegree_dC_le A
    have h1 : (q * Q).natDegree ≤ p.natDegree := by
      rw [hqQ]
      have ha := natDegree_two_mul_le (dC p)
      have hb := natDegree_C_mul_le (κ′ / κ) p
      have := natDegree_sub_le (2 * dC p) (C (κ′ / κ) * p)
      omega
    have h2 : (p * Q).natDegree ≤ A.natDegree + q.natDegree := by
      rw [hpQ]
      have ha : (2 * A * dC q).natDegree ≤ A.natDegree + q.natDegree := by
        rw [mul_assoc]
        have h3 := natDegree_two_mul_le (A * dC q)
        have h4 := natDegree_mul_le (p := A) (q := dC q)
        omega
      have hb : (q * dC A).natDegree ≤ A.natDegree + q.natDegree := by
        have h4 := natDegree_mul_le (p := q) (q := dC A)
        omega
      have hc : (C (κ′ / κ) * (A * q)).natDegree ≤ A.natDegree + q.natDegree := by
        have h3 := natDegree_C_mul_le (κ′ / κ) (A * q)
        have h4 := natDegree_mul_le (p := A) (q := q)
        omega
      have h5 := natDegree_sub_le (2 * A * dC q + q * dC A) (C (κ′ / κ) * (A * q))
      have h6 := natDegree_add_le (2 * A * dC q) (q * dC A)
      omega
    rw [natDegree_mul hq0 hQ] at h1
    rw [natDegree_mul hp0 hQ] at h2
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

section Sound

variable {C K : Type*} [Field C] [CharZero C] [Differential C]
variable [Field K] [CharZero K] [Differential K] [Algebra C K]

/-- **No Pell data with a positive multiplicity at the point read by the certificate**, for
Pell data of any degree and `P` of any degree at most `2g + 1`. -/
theorem pell_multi_none_gen (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (P : C[X]) (p q : K[X]) (g : ℕ) (κ : K) {r : ℕ} (c : Fin r → C) (β : Fin r → K)
    (n : Fin r → ℕ) (hκ : κ ≠ 0) (hP : P.natDegree ≤ 2 * g + 1)
    (hinj : Function.Injective c)
    (hKe : p * p - P.map (algebraMap C K) * (q * q) =
      Polynomial.C κ * ∏ j, (X - Polynomial.C (algebraMap C K (c j))) ^ (2 * n j))
    (hq : ∀ j, 0 < n j → q.eval (algebraMap C K (c j)) ≠ 0)
    (hp : ∀ j, 0 < n j → p.eval (algebraMap C K (c j)) + q.eval (algebraMap C K (c j)) * β j = 0)
    (j₀ : Fin r) (hβ : β j₀ ≠ 0) (hcert : CertD P g (List.ofFn c) (c j₀)) : n j₀ = 0 := by
  set φ₀ := algebraMap C K with hφ₀
  obtain ⟨hc', a, ν, hν, hder, ha⟩ := hcert
  rw [List.length_ofFn] at hder ha
  by_contra hn
  have hn' : 0 < n j₀ := Nat.pos_of_ne_zero hn
  have hr : 0 < r := j₀.pos
  obtain ⟨S, Q, hSd, hQd, hL, hv⟩ := pell_multi_gen (P.map φ₀) p q g κ hr (fun j ↦ φ₀ (c j)) β n
    hκ (by rw [natDegree_map]; exact hP)
    (fun j ↦ by rw [hK, hc' (c j) (List.mem_ofFn.mpr ⟨j, rfl⟩), map_zero]) hKe hq hp
  have hT : ((List.ofFn c).map fun t ↦ X - Polynomial.C t).prod.map φ₀ =
      ∏ j, (X - Polynomial.C (φ₀ (c j))) := by
    rw [List.map_ofFn, List.prod_ofFn, Polynomial.map_prod]
    simp
  have hsum := hder.sound hK S Q hSd hQd (by rw [hT]; exact hL)
  have hev : φ₀ ν * S.eval (φ₀ (c j₀)) = 0 := by
    rw [eval_eq_sum_range' hSd, Finset.mul_sum, ← hsum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ha k (Finset.mem_range.mp hk), map_mul, map_pow]
    ring
  rw [hv j₀ hn'] at hev
  have hprod : ∏ i ∈ Finset.univ.erase j₀, (φ₀ (c j₀) - φ₀ (c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr fun h ↦
      (Finset.mem_erase.mp hi).1 (hinj (φ₀.injective h)).symm
  have h2 : (n j₀ : K) = 0 := by
    have h3 : φ₀ ν * (2 * β j₀ * ∏ i ∈ Finset.univ.erase j₀, (φ₀ (c j₀) - φ₀ (c i))) ≠ 0 :=
      mul_ne_zero ((map_ne_zero φ₀).mpr hν) (mul_ne_zero (mul_ne_zero two_ne_zero hβ) hprod)
    exact (mul_eq_zero.mp (by linear_combination hev :
      φ₀ ν * (2 * β j₀ * ∏ i ∈ Finset.univ.erase j₀, (φ₀ (c j₀) - φ₀ (c i))) * (n j₀ : K) = 0)
      ).resolve_left h3
  exact hn (by exact_mod_cast h2)

end Sound

end PellManin
