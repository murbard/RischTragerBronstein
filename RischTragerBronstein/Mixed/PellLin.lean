import RischTragerBronstein.Mixed.PellEven

/-!
# The Manin certificate for a combination of points

`PellManin.CertD P g ts c` reads one point: the row `ν (1, c, c², …)` is derivable from the
identity (L), so `S(c) = 0` for every solution. With several poles the derivable rows may contain
no such row and still contain a combination `∑ⱼ νⱼ (1, cⱼ, cⱼ², …)`: then `∑ⱼ νⱼ S(cⱼ) = 0`, and
with `S(cⱼ) = 2 nⱼ βⱼ ∏_{i≠j} (cⱼ − cᵢ)`

  `∑ⱼ νⱼ nⱼ βⱼ ∏_{i≠j} (cⱼ − cᵢ) = 0`

for the multiplicities `nⱼ` of any Pell data at the points `(cⱼ, βⱼ)`: one linear relation that
the multiplicities of a principal divisor must satisfy. A divisor whose multiplicities violate it
is not principal, whatever relation the points have otherwise.

* `PellManin.CertL P g ts a`: the abscissae `ts` are constants and the row `a` is derivable for
  `T = ∏ (X − t)`.
* **`pell_multi_all`**: `pell_multi_gen` with the value `S(cⱼ) = 2 nⱼ βⱼ ∏_{i≠j} (cⱼ − cᵢ)` at
  every point (it is `0` where `nⱼ = 0`: `q S = 2 p′ T − p u`, `p S = (2 A q′ + q A′) T − A q u`
  and `p`, `q` do not both vanish at a point where the norm does not).
* **`pell_multi_lin`**: for a certificate `CertL P g (cⱼ)ⱼ a` with `a_k = ∑ⱼ νⱼ cⱼᵏ`, Pell data of
  any degree with multiplicities `nⱼ` at the points `(cⱼ, βⱼ)` satisfy the relation above.
  (`pell_multi_none_gen` is the case of `ν` supported at one point.)
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace PellManin

lemma prod_erase_ite {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] (f : ι → M)
    (a : ι) : ∏ i ∈ Finset.univ.erase a, f i = ∏ i, if i = a then 1 else f i := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ if i = a then 1 else f i) (Finset.mem_univ a),
    if_pos rfl, one_mul]
  exact Finset.prod_congr rfl fun i hi ↦ (if_neg (Finset.ne_of_mem_erase hi)).symm

lemma prod_erase_succ {M : Type*} [CommMonoid M] {r : ℕ} (f : Fin (r + 1) → M) (q : Fin r) :
    ∏ i ∈ Finset.univ.erase q.succ, f i = f 0 * ∏ i ∈ Finset.univ.erase q, f i.succ := by
  rw [prod_erase_ite, prod_erase_ite, Fin.prod_univ_succ, if_neg (Fin.succ_ne_zero q).symm]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by simp only [Fin.succ_inj]

section Def

variable {C : Type*} [Field C] [CharZero C] [Differential C]

/-- **The Manin certificate for a row**: the abscissae `ts` are constants and the row `a` is
derivable from (L) for `y² = P`, `T = ∏ (X − t)`. -/
def CertL (P : C[X]) (g : ℕ) (ts : List C) (a : ℕ → C) : Prop :=
  (∀ t ∈ ts, t′ = 0) ∧ Der P (ts.map fun t ↦ X - Polynomial.C t).prod g (g + ts.length) a

end Def

variable {K : Type*} [Field K] [CharZero K] [Differential K]

/-- **The linear identity for `r` points with the values of `S` at every point**, of
multiplicity zero or not: `pell_multi_gen` for distinct abscissae, with
`S(cⱼ) = 2 nⱼ βⱼ ∏_{i≠j} (cⱼ − cᵢ)` for all `j` (`0` where `nⱼ = 0`). -/
theorem pell_multi_all (A p q : K[X]) (g : ℕ) (κ : K) {r : ℕ} (hr : 0 < r) (c β : Fin r → K)
    (n : Fin r → ℕ) (hκ : κ ≠ 0) (hA : A.natDegree ≤ 2 * g + 1)
    (hc' : ∀ j, (c j)′ = 0) (hinj : Function.Injective c)
    (hK : p * p - A * (q * q) = C κ * ∏ j, (X - C (c j)) ^ (2 * n j))
    (hq : ∀ j, 0 < n j → q.eval (c j) ≠ 0)
    (hp : ∀ j, 0 < n j → p.eval (c j) + q.eval (c j) * β j = 0) :
    ∃ S Q : K[X], S.natDegree < g + r ∧ Q.natDegree ≤ g ∧
      2 * A * dC S - S * dC A =
        (∏ j, (X - C (c j))) * (2 * A * derivative Q - Q * derivative A) ∧
      ∀ j, S.eval (c j) = 2 * n j * β j * ∏ i ∈ Finset.univ.erase j, (c j - c i) := by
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
  have hpS : p * S = (2 * A * derivative q + q * derivative A) * T - A * q * u := by
    have hpW := p_mul_Wd dX p q A
    rw [← hN] at hpW
    have key : N * (p * S - ((2 * A * derivative q + q * derivative A) * T - A * q * u)) = 0 := by
      rw [← dX_apply q, ← dX_apply A]
      linear_combination T * hpW - p * hW1 - A * q * hdN1
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hN0)
  refine ⟨S, Q, ?_, ?_, hL, fun j ↦ ?_⟩
  · by_cases hS : S = 0
    · rw [hS, natDegree_zero]; omega
    have hpq : ¬ (p = 0 ∨ q = 0) := fun h ↦ hS (by
      rw [hW0X h, zero_mul] at hW1
      exact (mul_eq_zero.mp hW1.symm).resolve_left hN0)
    push Not at hpq
    obtain ⟨hp0, hq0⟩ := hpq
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
    rcases Nat.eq_zero_or_pos (n j) with hj | hj
    · -- multiplicity zero: `S(cⱼ) = 0`, because `p` and `q` do not both vanish at `cⱼ`
      rw [hj] at h ⊢
      simp only [mul_zero, Nat.cast_zero, zero_mul, neg_zero] at h ⊢
      have h' := congrArg (eval (c j)) hpS
      simp only [eval_mul, eval_sub, hTj, huj, hj, mul_zero, Nat.cast_zero, zero_mul,
        sub_zero] at h'
      by_contra hS0
      have hq0 : q.eval (c j) = 0 := (mul_eq_zero.mp h).resolve_right hS0
      have hp0 : p.eval (c j) = 0 := (mul_eq_zero.mp h').resolve_right hS0
      have hNj : N.eval (c j) = 0 := by
        rw [hN, eval_sub, eval_mul, eval_mul, eval_mul, hp0, hq0]
        ring
      rw [hK, eval_mul, eval_C, hE, eval_prod] at hNj
      refine (mul_ne_zero hκ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)) hNj
      rw [eval_pow, eval_sub, eval_X, eval_C]
      by_cases hij : i = j
      · rw [hij, hj, mul_zero, pow_zero]
        exact one_ne_zero
      · exact pow_ne_zero _ (sub_ne_zero.mpr fun h0 ↦ hij (hinj h0).symm)
    · have hpj : p.eval (c j) = -(q.eval (c j) * β j) := by linear_combination hp j hj
      rw [hpj] at h
      apply mul_left_cancel₀ (hq j hj)
      rw [h]
      push_cast
      ring

section Sound

variable {C K : Type*} [Field C] [CharZero C] [Differential C]
variable [Field K] [CharZero K] [Differential K] [Algebra C K]

/-- **The linear relation on the multiplicities of Pell data** from a certificate for the row
`a_k = ∑ⱼ νⱼ cⱼᵏ`: `∑ⱼ νⱼ nⱼ βⱼ ∏_{i≠j} (cⱼ − cᵢ) = 0`. Pell data of any degree, `P` of any
degree at most `2g + 1`. -/
theorem pell_multi_lin (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (P : C[X]) (p q : K[X]) (g : ℕ) (κ : K) {r : ℕ} (hr : 0 < r) (c : Fin r → C)
    (β : Fin r → K) (n : Fin r → ℕ) (hκ : κ ≠ 0) (hP : P.natDegree ≤ 2 * g + 1)
    (hinj : Function.Injective c)
    (hKe : p * p - P.map (algebraMap C K) * (q * q) =
      Polynomial.C κ * ∏ j, (X - Polynomial.C (algebraMap C K (c j))) ^ (2 * n j))
    (hq : ∀ j, 0 < n j → q.eval (algebraMap C K (c j)) ≠ 0)
    (hp : ∀ j, 0 < n j → p.eval (algebraMap C K (c j)) + q.eval (algebraMap C K (c j)) * β j = 0)
    (a : ℕ → C) (ν : Fin r → C) (hcert : CertL P g (List.ofFn c) a)
    (ha : ∀ k < g + r, a k = ∑ j, ν j * c j ^ k) :
    ∑ j, algebraMap C K (ν j) * ((n j : K) * β j *
      ∏ i ∈ Finset.univ.erase j, (algebraMap C K (c j) - algebraMap C K (c i))) = 0 := by
  set φ₀ := algebraMap C K with hφ₀
  obtain ⟨hc', hder⟩ := hcert
  rw [List.length_ofFn] at hder
  obtain ⟨S, Q, hSd, hQd, hL, hv⟩ := pell_multi_all (P.map φ₀) p q g κ hr (fun j ↦ φ₀ (c j)) β n
    hκ (by rw [natDegree_map]; exact hP)
    (fun j ↦ by rw [hK, hc' (c j) (List.mem_ofFn.mpr ⟨j, rfl⟩), map_zero])
    (fun i j hij ↦ hinj (φ₀.injective hij)) hKe hq hp
  have hv' : ∀ j, S.eval (φ₀ (c j)) =
      2 * (n j : K) * β j * ∏ i ∈ Finset.univ.erase j, (φ₀ (c j) - φ₀ (c i)) := hv
  have hT : ((List.ofFn c).map fun t ↦ X - Polynomial.C t).prod.map φ₀ =
      ∏ j, (X - Polynomial.C (φ₀ (c j))) := by
    rw [List.map_ofFn, List.prod_ofFn, Polynomial.map_prod]
    simp
  have hsum := hder.sound hK S Q hSd hQd (by rw [hT]; exact hL)
  have hev : ∑ j, φ₀ (ν j) * S.eval (φ₀ (c j)) = 0 := by
    rw [← hsum]
    simp only [eval_eq_sum_range' hSd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ha k (Finset.mem_range.mp hk), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow]
    ring
  have h2 : (2 : K) * ∑ j, φ₀ (ν j) * ((n j : K) * β j *
      ∏ i ∈ Finset.univ.erase j, (φ₀ (c j) - φ₀ (c i))) = 0 := by
    rw [← hev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv' j]
    ring
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end Sound

end PellManin
