import RischTragerBronstein.Algebraic.SuperJets
import RischTragerBronstein.Mixed.PellManin

/-!
# From a principal divisor on `y² = A(x)` to a Pell equation

`Differential.SuperData.principal_cert` (`Algebraic/SuperPrincipalSem.lean`) turns a principal
divisor `∑ mult(Q) (Q) − (∑ mult) ∞` on `yⁿ = f` into a polynomial `W = ∑ Wᵢ(x) yⁱ` with a weight
bound and vanishing conditions `VanishAtN` at the points. For `n = 2`, `W = p + q y`
(`wOf p q`), `deg A = 2g + 1` and the divisor `∑ 2 nⱼ (Pⱼ) − (2 ∑ nⱼ) ∞`, `Pⱼ = (cⱼ, βⱼ)`, this file
gives the data used by the Manin certificate (`agents/a53/PLAN.md`, session 2, step b):

**`pell_of_vanish`**: `p² − A q² = κ ∏ (x − cⱼ)^{2 nⱼ}` with `κ ≠ 0`, and at every point with
`nⱼ > 0`: `q(cⱼ) ≠ 0` and `p(cⱼ) + q(cⱼ) βⱼ = 0`.

Only polynomials are used: the norm `p² − A q²` vanishes to the order of `W` at each point
(`norm_dvd_of_vanish`), the powers of distinct `x − cⱼ` are coprime, and the degree bound makes
the quotient a constant (`prod_pow_dvd`).
-/

open Polynomial

namespace PellManin

variable {K : Type*} [Field K]

/-- The element `p + q y` as a bivariate polynomial. -/
noncomputable def wOf (p q : K[X]) : K[X][X] := C p + C q * X

lemma jetN_wOf (p q : K[X]) (α : K) (V : K[X]) :
    Sup.jetN (wOf p q) α V = p.comp (X + C α) + q.comp (X + C α) * V := by
  simp [Sup.jetN, wOf]

lemma dvd_of_comp_shift (P : K[X]) (α : K) (ℓ : ℕ) (h : X ^ ℓ ∣ P.comp (X + C α)) :
    (X - C α) ^ ℓ ∣ P := by
  obtain ⟨Q, hQ⟩ := h
  have h1 := congrArg (fun R : K[X] ↦ R.comp (X - C α)) hQ
  simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp,
    pow_comp] at h1
  exact ⟨_, h1⟩

/-- **The norm vanishes where `p + q y` does**: to the same order, the value of `p + q y` at the
point is `0`, and one more order if `q` vanishes at the abscissa. -/
theorem norm_dvd_of_vanish (A p q : K[X]) (α β : K) (ℓ : ℕ)
    (h : Sup.VanishAtN A 2 (wOf p q) α β ℓ) :
    (X - C α) ^ ℓ ∣ p ^ 2 - A * q ^ 2 ∧ (0 < ℓ → p.eval α + q.eval α * β = 0) ∧
      (0 < ℓ → q.eval α = 0 → (X - C α) ^ (ℓ + 1) ∣ p ^ 2 - A * q ^ 2) := by
  obtain ⟨V, ⟨hV0, hVd⟩, hj⟩ := h
  rw [jetN_wOf] at hj
  set p' := p.comp (X + C α) with hp'
  set q' := q.comp (X + C α) with hq'
  set A' := A.comp (X + C α) with hA'
  have hid : (p ^ 2 - A * q ^ 2).comp (X + C α) =
      (p' + q' * V) * (p' - q' * V) + q' ^ 2 * (V ^ 2 - A') := by
    simp only [sub_comp, mul_comp, pow_comp, ← hp', ← hq', ← hA']
    ring
  have hc0 : ∀ P : K[X], (P.comp (X + C α)).coeff 0 = P.eval α := fun P ↦ by
    rw [coeff_zero_eq_eval_zero, eval_comp]
    simp
  have hval : 0 < ℓ → p.eval α + q.eval α * β = 0 := by
    intro hℓ
    have hX : (X : K[X]) ∣ p' + q' * V := (dvd_pow_self X hℓ.ne').trans hj
    have h0 := X_dvd_iff.mp hX
    rw [coeff_add, mul_coeff_zero, hp', hq', hc0, hc0, hV0] at h0
    exact h0
  refine ⟨?_, hval, ?_⟩
  · apply dvd_of_comp_shift
    rw [hid]
    exact dvd_add (Dvd.dvd.mul_right hj _) (Dvd.dvd.mul_left hVd _)
  · intro hℓ hq0
    have hp0 : p.eval α = 0 := by
      have := hval hℓ
      rw [hq0, zero_mul, add_zero] at this
      exact this
    have hXp : (X : K[X]) ∣ p' := X_dvd_iff.mpr (by rw [hp', hc0, hp0])
    have hXq : (X : K[X]) ∣ q' := X_dvd_iff.mpr (by rw [hq', hc0, hq0])
    apply dvd_of_comp_shift
    rw [hid, pow_succ]
    refine dvd_add (mul_dvd_mul hj (dvd_sub hXp (Dvd.dvd.mul_right hXq _))) ?_
    rw [mul_comm (X ^ ℓ) X]
    exact mul_dvd_mul (dvd_pow hXq two_ne_zero) hVd

/-- Powers of distinct `x − cⱼ` dividing a non-zero polynomial: their product divides it and the
exponents sum to at most its degree. -/
theorem prod_pow_dvd {r : ℕ} (c : Fin r → K) (hc : Function.Injective c) (e : Fin r → ℕ)
    (N : K[X]) (hN : N ≠ 0) (h : ∀ j, (X - C (c j)) ^ e j ∣ N) :
    ∏ j, (X - C (c j)) ^ e j ∣ N ∧ ∑ j, e j ≤ N.natDegree := by
  have hd : ∏ j, (X - C (c j)) ^ e j ∣ N := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) fun j _ ↦ h j
    refine IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub ?_)
    exact (sub_ne_zero.mpr fun h' ↦ hij (hc h')).isUnit
  refine ⟨hd, ?_⟩
  have hdeg : (∏ j, (X - C (c j)) ^ e j).natDegree = ∑ j, e j := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (c j)).pow (e j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(monic_X_sub_C (c j)).natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [← hdeg]
  exact natDegree_le_of_dvd hd hN

/-- **The Pell equation of a principal divisor** `∑ 2 nⱼ (Pⱼ) − (2 ∑ nⱼ) ∞` on `y² = A(x)`,
`deg A = 2g + 1`, from the certificate `W = p + q y` of `principal_cert`. -/
theorem pell_of_vanish (A p q : K[X]) (g : ℕ) (hA : A.natDegree = 2 * g + 1) {r : ℕ}
    (c β : Fin r → K) (hc : Function.Injective c) (n : Fin r → ℕ)
    (hp : p.natDegree ≤ ∑ j, n j) (hq : q = 0 ∨ q.natDegree + g + 1 ≤ ∑ j, n j)
    (hW : p ≠ 0 ∨ q ≠ 0)
    (hv : ∀ j, Sup.VanishAtN A 2 (wOf p q) (c j) (β j) (2 * n j)) :
    ∃ κ : K, κ ≠ 0 ∧ p ^ 2 - A * q ^ 2 = C κ * ∏ j, (X - C (c j)) ^ (2 * n j) ∧
      ∀ j, 0 < n j → q.eval (c j) ≠ 0 ∧ p.eval (c j) + q.eval (c j) * β j = 0 := by
  classical
  have hA0 : A ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hA; omega
  set N := p ^ 2 - A * q ^ 2 with hNdef
  have hN0 : N ≠ 0 := by
    intro h0
    have heq : p ^ 2 = A * q ^ 2 := sub_eq_zero.mp h0
    by_cases hq0 : q = 0
    · rw [hq0, zero_pow two_ne_zero, mul_zero] at heq
      rcases hW with h | h
      · exact h (pow_eq_zero_iff two_ne_zero |>.mp heq)
      · exact h hq0
    · have h1 := congrArg natDegree heq
      rw [natDegree_pow, natDegree_mul hA0 (pow_ne_zero 2 hq0), natDegree_pow, hA] at h1
      omega
  have hdegN : N.natDegree ≤ 2 * ∑ j, n j := by
    have h1 : (p ^ 2).natDegree ≤ 2 * ∑ j, n j := by rw [natDegree_pow]; omega
    have h2 : (A * q ^ 2).natDegree ≤ 2 * ∑ j, n j := by
      rcases hq with hq0 | hq1
      · rw [hq0]; simp
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_pow, hA]
        omega
    exact (natDegree_sub_le _ _).trans (max_le h1 h2)
  have hall := fun j ↦ norm_dvd_of_vanish A p q (c j) (β j) (2 * n j) (hv j)
  obtain ⟨hd, -⟩ := prod_pow_dvd c hc (fun j ↦ 2 * n j) N hN0 fun j ↦ (hall j).1
  obtain ⟨R, hR⟩ := hd
  have hR0 : R ≠ 0 := fun h0 ↦ hN0 (by rw [hR, h0, mul_zero])
  have hP0 : ∏ j, (X - C (c j)) ^ (2 * n j) ≠ 0 := fun h0 ↦ hN0 (by rw [hR, h0, zero_mul])
  have hdegP : (∏ j, (X - C (c j)) ^ (2 * n j)).natDegree = ∑ j, 2 * n j := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (c j)).pow (2 * n j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(monic_X_sub_C (c j)).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hRdeg : R.natDegree = 0 := by
    have h1 := congrArg natDegree hR
    rw [natDegree_mul hP0 hR0, hdegP, ← Finset.mul_sum] at h1
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ : K, R = C κ := ⟨R.coeff 0, eq_C_of_natDegree_eq_zero hRdeg⟩
  refine ⟨κ, fun h0 ↦ hR0 (by rw [hκ, h0, C_0]), by rw [hR, hκ, mul_comm], fun j hj ↦ ?_⟩
  refine ⟨fun hq0 ↦ ?_, (hall j).2.1 (by omega)⟩
  have hbig := (hall j).2.2 (by omega) hq0
  obtain ⟨-, hsum⟩ := prod_pow_dvd c hc (fun i ↦ 2 * n i + if i = j then 1 else 0) N hN0
    fun i ↦ by
      by_cases hij : i = j
      · subst hij
        simpa using hbig
      · simpa [hij] using (hall i).1
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j),
    ← Finset.mul_sum] at hsum
  omega

end PellManin
