import RischTragerBronstein.Mixed.TorsReduce

/-!
# The torsion question modulo a family of principal divisors (a186)

`PrincipalMulN.transfer` (`Mixed/TorsReduce.lean`, a180) moves the torsion question of a divisor
along two principal divisors. Here along any integer combination of principal divisors on the
same family of points:

* **`PrincipalMulN.congrSum`**: if the divisors `λₖ` are principal and
  `m₃ = m₁ + ∑ₖ eₖ λₖ` (`eₖ ∈ ℤ`), then `N m₁` principal implies `N m₃` principal (the function
  `W₁ ∏ₖ Wₖ^{N eₖ}`);
* **`principalMulN_congrSum_iff`**: the two questions are the same;
* `principalMulN_zero`: the divisor `0` is principal.
-/

open Polynomial CPoly CPoly.Kron IntermediateField Differential Differential.SuperData

namespace Sup

section Congr

variable {F : Type*} [Field F] [PerfectField F]

set_option maxHeartbeats 1600000 in
/-- **The torsion question along an integer combination of principal divisors.** -/
theorem PrincipalMulN.congrSum (f : F[X]) {n : ℕ} (hn : 0 < n) (hsq : Squarefree f)
    (hd : 0 < f.natDegree) (hcop : Nat.Coprime n f.natDegree) (hnF : (n : F) ≠ 0)
    {r : ℕ} (α β : Fin r → F) (hP : Function.Injective fun q ↦ (α q, β q)) (hβ : ∀ q, β q ≠ 0)
    (hβf : ∀ q, β q ^ n = f.eval (α q))
    {K : ℕ} (lam : Fin K → Fin r → ℕ) (e : Fin K → ℤ) (m₁ m₃ : Fin r → ℕ)
    (hlam : ∀ k, PrincipalMulN f n f.natDegree α β (lam k) 1)
    (heq : ∀ q, (m₃ q : ℤ) = m₁ q + ∑ k, e k * (lam k q : ℤ)) {N : ℕ}
    (h1 : PrincipalMulN f n f.natDegree α β m₁ N) : PrincipalMulN f n f.natDegree α β m₃ N := by
  classical
  set S := stdSuper F f n hn hsq hd hnF with hS
  set Kb := AlgebraicClosure F
  set ι := algebraMap F Kb with hι_def
  have hιi : Function.Injective ι := ι.injective
  have hcopS : Nat.Coprime S.n S.p.natDegree := hcop
  have hpt : ∀ c d : F, d ^ n = f.eval c → (ι d) ^ S.n = (S.p.map ι).eval (ι c) :=
    fun c d h ↦ by
      show (ι d) ^ n = (f.map ι).eval (ι c)
      rw [← map_pow, h, eval_map, eval₂_hom]
  have hdiv : ∀ (μ : Fin r → ℕ) (s : ℕ), PrincipalMulN f n f.natDegree α β μ s →
      ∃ W : F[X][X], S.elemW W ≠ 0 ∧
      (∀ q, S.ordAt Kb (S.elemW W) (ι (α q)) (ι (β q)) = s * μ q) ∧
      (∀ a b : Kb, b ^ S.n = (S.p.map ι).eval a → (∀ q, (a, b) ≠ (ι (α q), ι (β q))) →
        S.ordAt Kb (S.elemW W) a b = 0) ∧
      S.ordInf Kb (S.elemW W) = -((s * ∑ q, μ q : ℕ) : ℤ) := by
    intro μ s ⟨W, hW0, hWs, hWv⟩
    obtain ⟨h1, -, h3, h4, h5⟩ := S.divisor_of_vanish (K := Kb) hcopS α β (fun q ↦ s * μ q) hP
      hβ hβf W hW0 (by rw [← Finset.mul_sum]; exact hWs) hWv
    refine ⟨W, h1, fun q ↦ by rw [h3 q]; push_cast; ring, h4, ?_⟩
    rw [h5, Finset.mul_sum]
  obtain ⟨W1, hA0, hAq, hAz, hAinf⟩ := hdiv m₁ N h1
  choose Wk hk0 hkq hkz hkinf using fun k ↦ hdiv (lam k) 1 (hlam k)
  set T := ∏ k : Fin K, S.elemW (Wk k) ^ ((N : ℤ) * e k) with hT_def
  have hTk0 : ∀ k ∈ (Finset.univ : Finset (Fin K)), S.elemW (Wk k) ^ ((N : ℤ) * e k) ≠ 0 :=
    fun k _ ↦ zpow_ne_zero _ (hk0 k)
  have hT0 : T ≠ 0 := Finset.prod_ne_zero_iff.mpr hTk0
  set G := S.elemW W1 * T with hG_def
  have hG0 : G ≠ 0 := mul_ne_zero hA0 hT0
  have hGo : ∀ a' b' : Kb, b' ^ S.n = (S.p.map ι).eval a' →
      S.ordAt Kb G a' b' = S.ordAt Kb (S.elemW W1) a' b' +
        ∑ k, ((N : ℤ) * e k) * S.ordAt Kb (S.elemW (Wk k)) a' b' := by
    intro a' b' hv
    rw [hG_def, S.ordAt_mul hv hA0 hT0, hT_def, S.ordAt_prod hv _ _ hTk0]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ S.ordAt_zpow hv _ _
  have hGq : ∀ q, S.ordAt Kb G (ι (α q)) (ι (β q)) = N * m₃ q := by
    intro q
    rw [hGo _ _ (hpt _ _ (hβf q)), hAq, heq q, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hkq k q]
    push_cast
    ring
  have hGint : S.IsIntegralS Kb G := by
    intro a' b' hv
    by_cases hA : ∃ q, (a', b') = (ι (α q), ι (β q))
    · obtain ⟨q, hq⟩ := hA
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hq
      rw [hGq]; positivity
    · push_neg at hA
      rw [hGo _ _ hv, hAz _ _ hv hA, Finset.sum_eq_zero fun k _ ↦ by rw [hkz k _ _ hv hA, mul_zero]]
      simp
  obtain ⟨φ, hφ⟩ := S.ordInf_hom (K := Kb) hcopS
  have hGinf : -((N * ∑ q, m₃ q : ℕ) : ℤ) ≤ S.ordInf Kb G := by
    have hsum : S.ordInf Kb G = S.ordInf Kb (S.elemW W1) +
        ∑ k, ((N : ℤ) * e k) * S.ordInf Kb (S.elemW (Wk k)) := by
      rw [hG_def, hφ, order_hom_mul φ hA0 hT0, hT_def, order_hom_prod φ _ _ hTk0, ← hφ]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [order_hom_zpow, ← hφ]
    refine le_of_eq ?_
    rw [hsum, hAinf]
    simp only [hkinf]
    have h3 : (∑ q, (m₃ q : ℤ)) = ∑ q, (m₁ q : ℤ) + ∑ k, e k * ∑ q, (lam k q : ℤ) := by
      rw [Finset.sum_congr rfl fun q _ ↦ heq q, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    have key : ∑ k, (N : ℤ) * e k * -((1 * ∑ q, lam k q : ℕ) : ℤ) =
        -((N : ℤ) * ∑ k, e k * ∑ q, (lam k q : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    have h3' : ((N * ∑ q, m₃ q : ℕ) : ℤ) =
        (N : ℤ) * (∑ q, (m₁ q : ℤ) + ∑ k, e k * ∑ q, (lam k q : ℤ)) := by
      push_cast
      rw [h3]
    rw [key, h3']
    push_cast
    ring
  obtain ⟨W, hWG, hW0, hWs⟩ := S.elem_repr (K := Kb) hcopS G hG0 hGint _ hGinf
  have hWW : ∀ i, S.n ≤ i → W.coeff i = 0 := by
    intro i hi
    by_contra h0
    obtain ⟨a', ha'⟩ : ∃ a', (W.coeff i).coeff a' ≠ 0 := by
      by_contra h1; push_neg at h1; exact h0 (Polynomial.ext h1)
    have := (hWs i a' ha').1
    omega
  refine ⟨W, hW0, hWs, fun q ↦ ?_⟩
  have hβK : ι (β q) ≠ 0 := (map_ne_zero_iff _ hιi).mpr (hβ q)
  have h1' := (S.le_ordAt_iff_vanish W hWW (by rw [hWG]; exact hG0) _ _ hβK (hpt _ _ (hβf q))
    (N * m₃ q)).mp (by rw [hWG, hGq]; push_cast; rfl)
  obtain ⟨V, hV⟩ := exists_branchN f hn (IsUnit.mk0 _ (mul_ne_zero hnF (pow_ne_zero _ (hβ q))))
    (hβf q) (N * m₃ q)
  exact vanishAtN_of_map ι hιi hn (hV.mono (Nat.le_succ _)) (S.unit_branch _ hβK) h1'

/-- **The torsion questions of `m₁` and `m₁ + ∑ eₖ λₖ` are the same.** -/
theorem principalMulN_congrSum_iff (f : F[X]) {n : ℕ} (hn : 0 < n) (hsq : Squarefree f)
    (hd : 0 < f.natDegree) (hcop : Nat.Coprime n f.natDegree) (hnF : (n : F) ≠ 0)
    {r : ℕ} (α β : Fin r → F) (hP : Function.Injective fun q ↦ (α q, β q)) (hβ : ∀ q, β q ≠ 0)
    (hβf : ∀ q, β q ^ n = f.eval (α q))
    {K : ℕ} (lam : Fin K → Fin r → ℕ) (e : Fin K → ℤ) (m₁ m₃ : Fin r → ℕ)
    (hlam : ∀ k, PrincipalMulN f n f.natDegree α β (lam k) 1)
    (heq : ∀ q, (m₃ q : ℤ) = m₁ q + ∑ k, e k * (lam k q : ℤ)) (N : ℕ) :
    PrincipalMulN f n f.natDegree α β m₁ N ↔ PrincipalMulN f n f.natDegree α β m₃ N := by
  refine ⟨PrincipalMulN.congrSum f hn hsq hd hcop hnF α β hP hβ hβf lam e m₁ m₃ hlam heq,
    PrincipalMulN.congrSum f hn hsq hd hcop hnF α β hP hβ hβf lam (fun k ↦ -e k) m₃ m₁ hlam
      fun q ↦ ?_⟩
  rw [heq q]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

end Congr

section Zero

variable {F : Type*} [Field F]

/-- The divisor `0` is principal (the function `1`). -/
lemma principalMulN_zero (f : F[X]) {n : ℕ} (hn : 0 < n) (d : ℕ) {r : ℕ} (α β : Fin r → F)
    (mq : Fin r → ℕ) (hmq : ∀ q, mq q = 0) (s : ℕ) : PrincipalMulN f n d α β mq s := by
  refine ⟨1, one_ne_zero, fun j a h ↦ ?_, fun q ↦ ?_⟩
  · have hj : j = 0 := by
      by_contra hj
      rw [Polynomial.coeff_one, if_neg hj] at h
      simp at h
    subst hj
    have ha : a = 0 := by
      by_contra ha
      rw [Polynomial.coeff_one_zero, Polynomial.coeff_one, if_neg ha] at h
      exact h rfl
    subst ha
    exact ⟨hn, by simp⟩
  · rw [hmq q, mul_zero]
    exact vanishAtN_zeroR f n 1 _ _

end Zero

end Sup
