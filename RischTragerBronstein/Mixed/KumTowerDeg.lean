import RischTragerBronstein.Mixed.KEDeg
import RischTragerBronstein.Mixed.KRMain

/-!
# The degree lemma for radicals of any order over an exponential on top of a tower (a182)

`K = F(t)`, `t′ = η t`, no new constants (`e′ ≠ r η e` for `r > 0`, `e ≠ 0`), `F` any differential
field (in the applications the field of a tower of exponentials and logarithms of any height).
For `0 < j < n`, `A ∈ F[t]` squarefree of positive degree with `A(0) ≠ 0`, `A(0)ʲ` not a constant
times an `n`-th power (`n A(0) e′ + j A(0)′ e ≠ 0` for `e ≠ 0`) and `B ≠ 0` with `deg B < deg A`,
or `deg B = deg A` and `B(0) = 0`, the Risch equation of `∫ B A^{j/n} / A`,

  `y′ + (j/n) (A′/A) y = B/A`,

has no solution `y ∈ K` (**`Differential.kumRde_no_sol`**; `halfRde_no_sol` is the case
`j/n = 1/2`, and its proof is followed):

* at a normal prime `p` the residue of `(j/n) A′/A` is `0` or `j/n`, never a positive integer, and
  `B/A` has at most a simple pole, so `y` is regular (`kumRde_regularAt`);
* hence `y = N/tᵏ` and `n A (N′ − kηN) + j A′ N = n B tᵏ` in `F[t]`;
* the top coefficient (`deg N ≥ k`, the coefficient of `B tᵏ` there zero): `w = lc(A)ʲ lc(N)ⁿ`
  satisfies `w′ = −(n (deg N − k) + j deg A) η w`: impossible; so `deg N ≤ k`, and `deg N < k`
  unless `deg B = deg A`;
* the bottom coefficient (`i = ord_t N < k`): `w = A(0)ʲ N_iⁿ` satisfies `w′ = n (k − i) η w`:
  impossible; so `N = N_k tᵏ`, and then `n A(0) N_k′ + j A(0)′ N_k = n B(0) = 0`: impossible.

In the tower (`MTower.kumRde_none`), on the codes (`MTower.rdeOKFr_kum_false`: the plain branch
of `krDecideC` is `false`), and the decision **`krNeg`**, **`MTower.krNeg_correct`**: the answer
`some false` of `krNeg` is the decision of `∫ B θʲ/A`, `θⁿ = A`, by `krDecideC_correct`
(Bronstein's Kummer case over the tower: the logarithms of a Liouville form have no `θʲ`-part when
`A(0)` has no `n`-th root in `Fₘ` up to a constant, and the Risch equation remains). No Risch
equation is solved at the top level; two kernels are computed one level down.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Differential

section KumRde

variable {C' K : Type*} [Field C'] [CharZero C'] [Differential C'] [Differential C'[X]]
variable [Field K] [Algebra C'[X] K] [IsFractionRing C'[X] K] [Differential K]
variable [DifferentialAlgebra C'[X] K]

local notation "φ" => algebraMap C'[X] K

omit [Differential C'] [Differential C'[X]] [Differential K] [DifferentialAlgebra C'[X] K] in
/-- `j/n` is not a natural number for `0 < j < n`. -/
lemma jn_ne_natCast (n j : ℕ) (hj0 : 0 < j) (hjn : j < n) (k : ℕ) :
    ((j : C') / n) ≠ (k : C') := by
  intro h
  have hn0 : (n : C') ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [div_eq_iff hn0] at h
  have h' : j = k * n := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · nlinarith

/-- **No pole at a normal prime.** -/
theorem kumRde_regularAt (n j : ℕ) (hj0 : 0 < j) (hjn : j < n) (A B : C'[X]) (hA : Squarefree A)
    (y : K) (h : y′ + φ (C ((j : C') / n)) * (φ A′ / φ A) * y = φ B / φ A)
    (p : C'[X]) (hp : Irreducible p) (hnorm : ¬p ∣ p′) : y ∈ regularAt K p hp.prime := by
  have hpp := hp.prime
  have hinj : Function.Injective φ := IsFractionRing.injective C'[X] K
  have hAne : A ≠ 0 := hA.ne_zero
  have hnat : ∀ k : ℕ, k ≠ 0 → ¬p ∣ (k : C'[X]) := fun k hk ↦ not_dvd_natCast_polynomial hpp k hk
  have hφp : φ p ≠ 0 := (map_ne_zero_iff _ hinj).mpr hpp.ne_zero
  by_cases hpA : p ∣ A
  · obtain ⟨A1, rfl⟩ := hpA
    have hpA1 : ¬p ∣ A1 := by
      rintro ⟨c, rfl⟩
      exact hpp.not_isUnit (hA p ⟨c, by ring⟩)
    have hφA1 : φ A1 ≠ 0 := (map_ne_zero_iff _ hinj).mpr fun h0 ↦ hpA1 (h0 ▸ dvd_zero p)
    have hu : IsUnitAt K p (φ A1) := isUnitAt_algebraMap hpp hpA1
    have hR0 : φ (C ((j : C') / n)) * (φ A1′ * (φ A1)⁻¹) ∈ regularAt K p hpp :=
      mul_mem (algebraMap_mem_regularAt hpp _)
        (mul_mem (algebraMap_mem_regularAt hpp _) (hu.inv_mem_regularAt hpp))
    have hg : φ B / φ (p * A1) * φ p ^ (0 + 1) ∈ regularAt K p hpp := by
      have : φ B / φ (p * A1) * φ p ^ (0 + 1) = φ B * (φ A1)⁻¹ := by
        rw [zero_add, pow_one, map_mul]; field_simp
      rw [this]; exact mul_mem (algebraMap_mem_regularAt hpp _) (hu.inv_mem_regularAt hpp)
    have hrde : y′ + ((0 : K)′ + φ (C ((j : C') / n)) * (φ p′ / φ p) +
        φ (C ((j : C') / n)) * (φ A1′ * (φ A1)⁻¹)) * y = φ B / φ (p * A1) := by
      rw [← h, Derivation.map_zero, zero_add, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul]
      field_simp
      ring
    have hρ : ∀ k : ℕ, C ((j : C') / n) ≠ (k : C'[X]) → ¬p ∣ (C ((j : C') / n) - k) := by
      intro k hk hd
      have hC : C ((j : C') / n) - (k : C'[X]) = C ((j : C') / n - (k : C')) := by simp
      rw [hC] at hd
      have h0 := eq_zero_of_prime_dvd_C hpp hd
      apply hk
      rw [← C_eq_natCast]; congr 1; linear_combination h0
    rcases rde_pole_bound_res hpp hnorm hnat (C ((j : C') / n)) hρ 0 y _ _ hR0 0 hg hrde with
      h1 | ⟨k, -, hk, -⟩
    · simpa using h1
    · exfalso
      have hk' : ((j : C') / n) = k := by
        have := congrArg (fun P ↦ P.coeff 0) hk
        simpa using this
      exact jn_ne_natCast n j hj0 hjn k hk'
  · have hu : IsUnitAt K p (φ A) := isUnitAt_algebraMap hpp hpA
    have hR0 : φ (C ((j : C') / n)) * (φ A′ * (φ A)⁻¹) ∈ regularAt K p hpp :=
      mul_mem (algebraMap_mem_regularAt hpp _)
        (mul_mem (algebraMap_mem_regularAt hpp _) (hu.inv_mem_regularAt hpp))
    have hg : φ B / φ A * φ p ^ (0 + 1) ∈ regularAt K p hpp := by
      rw [div_eq_mul_inv]
      exact mul_mem (mul_mem (algebraMap_mem_regularAt hpp _) (hu.inv_mem_regularAt hpp))
        (pow_mem (algebraMap_mem_regularAt hpp _) _)
    have hrde : y′ + ((0 : K)′ + φ (0 : C'[X]) * (φ p′ / φ p) +
        φ (C ((j : C') / n)) * (φ A′ * (φ A)⁻¹)) * y = φ B / φ A := by
      rw [← h, Derivation.map_zero, map_zero, div_eq_mul_inv]; ring
    have hρ : ∀ k : ℕ, (0 : C'[X]) ≠ (k : C'[X]) → ¬p ∣ (0 - k) := by
      intro k hk hd
      rw [zero_sub, dvd_neg] at hd
      exact hnat k (by rintro rfl; exact hk (by simp)) hd
    rcases rde_pole_bound_res hpp hnorm hnat 0 hρ 0 y _ _ hR0 0 hg hrde with h1 | ⟨k, hk0, hk, -⟩
    · simpa using h1
    · exfalso
      have : (k : C'[X]) = 0 := hk.symm
      rw [Nat.cast_eq_zero] at this
      omega

/-- **The degree lemma for `y′ + (j/n)(A′/A) y = B/A`** over an exponential `t′ = η t`. -/
theorem kumRde_no_sol (η : C') (hD : ∀ P : C'[X], P′ = implicitDeriv (C η * X) P)
    (hnorm : ∀ p : C'[X], p.Monic → Irreducible p → p ≠ X → ¬p ∣ p′)
    (hη : ∀ r : ℕ, 0 < r → ∀ e : C', e ≠ 0 → e′ - r * η * e ≠ 0)
    (n j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (A B : C'[X]) (hA : Squarefree A) (hA0 : A.coeff 0 ≠ 0) (hdpos : 0 < A.natDegree)
    (hB : B ≠ 0) (hdeg : B.natDegree ≤ A.natDegree)
    (hB0 : B.natDegree = A.natDegree → B.coeff 0 = 0)
    (hker : ∀ e : C', e ≠ 0 → n * A.coeff 0 * e′ + j * (A.coeff 0)′ * e ≠ 0) (y : K)
    (h : y′ + φ (C ((j : C') / n)) * (φ A′ / φ A) * y = φ B / φ A) : False := by
  classical
  have hinj : Function.Injective φ := IsFractionRing.injective C'[X] K
  have hAne : A ≠ 0 := hA.ne_zero
  have hφA : φ A ≠ 0 := (map_ne_zero_iff _ hinj).mpr hAne
  have hX0 : φ X ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  have hn0 : (n : C') ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h1 : φ B / φ A = 0 := by rw [← h]; simp
    rcases div_eq_zero_iff.mp h1 with h1 | h1
    · exact hB ((map_eq_zero_iff _ hinj).mp h1)
    · exact hφA h1
  -- `y tᵏ` is a polynomial
  obtain ⟨z, g, hg, hyg⟩ :=
    exists_zpow_mul_isUnitAt (A := C'[X]) (K := K) (prime_X : Prime (X : C'[X])) hy0
  set k : ℕ := (-z).toNat with hk
  have hregX : y * φ X ^ k ∈ regularAt K (X : C'[X]) prime_X := by
    have hnk : 0 ≤ z + (k : ℤ) := by omega
    have e1 : (φ X) ^ (z + (k : ℤ)) = φ X ^ (z + k).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnk]
    have : y * φ X ^ k = φ X ^ (z + k).toNat * g := by
      rw [← e1, zpow_add₀ hX0, zpow_natCast, hyg]; ring
    rw [this]
    exact mul_mem (pow_mem (algebraMap_mem_regularAt (prime_X : Prime (X : C'[X])) X) _)
      (hg.mem_regularAt prime_X)
  have hall : ∀ (p : C'[X]) (_ : p.Monic) (hp : Irreducible p),
      y * φ X ^ k ∈ regularAt K p hp.prime := by
    intro p hm hp
    by_cases hpX : p = X
    · subst hpX; exact hregX
    · exact mul_mem (kumRde_regularAt (n' + 1) (j' + 1) hj0 hjn A B hA y h p hp
        (hnorm p hm hp hpX)) (pow_mem (algebraMap_mem_regularAt _ _) _)
  obtain ⟨N, hN⟩ := exists_polynomial_of_regularAt _ hall
  have hyN : y = φ N / φ X ^ k := by rw [← hN]; field_simp
  -- the identity in `F[t]`
  have hXk' : (φ X ^ k)′ = φ (C (k * η)) * φ X ^ k := by
    rw [← map_pow, deriv_algebraMap, hD, deriv_X_pow, map_mul, map_pow]
  have hρn : φ (C (((n' + 1 : ℕ) : C'))) * φ (C ((((j' + 1 : ℕ) : C')) / ((n' + 1 : ℕ) : C'))) =
      φ (C (((j' + 1 : ℕ) : C'))) := by
    rw [← map_mul, ← C_mul]
    congr 2
    field_simp
  have hid : C (((n' + 1 : ℕ) : C')) * (A * (N′ - C (k * η) * N)) +
      C (((j' + 1 : ℕ) : C')) * (A′ * N) = C (((n' + 1 : ℕ) : C')) * (B * X ^ k) := by
    apply hinj
    have h2 := h
    rw [hyN, Derivation.leibniz_div, hXk', deriv_algebraMap] at h2
    simp only [smul_eq_mul] at h2
    generalize C ((k : C') * η) = c at h2 ⊢
    simp only [map_mul, map_sub, map_add, map_pow]
    rw [← hρn]
    generalize φ (C ((((j' + 1 : ℕ) : C')) / ((n' + 1 : ℕ) : C'))) = ρ at h2 ⊢
    generalize φ (C (((n' + 1 : ℕ) : C'))) = ν at h2 ⊢
    have hXk : φ X ^ k ≠ 0 := pow_ne_zero _ hX0
    field_simp at h2
    linear_combination ν * h2
  have hNc : ∀ i, (N′ - C (k * η) * N).coeff i =
      (N.coeff i)′ + η * (i * N.coeff i) - k * η * N.coeff i := by
    intro i; rw [coeff_sub, hD, coeff_implicitDeriv_C_mul_X, coeff_C_mul]
  have hAc : ∀ i, (A′).coeff i = (A.coeff i)′ + η * (i * A.coeff i) := by
    intro i; rw [hD, coeff_implicitDeriv_C_mul_X]
  by_cases hN0 : N = 0
  · apply hy0; rw [hyN, hN0, map_zero, zero_div]
  set b := N.natDegree with hbdef
  set d := A.natDegree with hddef
  -- the top coefficient
  have htop : k ≤ b → B.natDegree < d + b - k → False := by
    intro hbk hlt
    have hQd : (N′ - C (k * η) * N).natDegree ≤ b :=
      natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        rw [hNc, coeff_eq_zero_of_natDegree_lt hi]; simp
    have hA'd : (A′).natDegree ≤ d :=
      natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        rw [hAc, coeff_eq_zero_of_natDegree_lt hi]; simp
    have hc := congrArg (fun P ↦ P.coeff (d + b)) hid
    simp only [coeff_add, coeff_C_mul] at hc
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl hQd, coeff_mul_add_eq_of_natDegree_le hA'd le_rfl,
      coeff_mul_X_pow', if_pos (by omega),
      coeff_eq_zero_of_natDegree_lt hlt, hNc, hAc] at hc
    have had : A.coeff d ≠ 0 := by
      rw [hddef]; exact mt leadingCoeff_eq_zero.mp hAne
    have hnb : N.coeff b ≠ 0 := by
      rw [hbdef]; exact mt leadingCoeff_eq_zero.mp hN0
    set w := A.coeff d ^ (j' + 1) * N.coeff b ^ (n' + 1) with hwdef
    have hw : w ≠ 0 := mul_ne_zero (pow_ne_zero _ had) (pow_ne_zero _ hnb)
    have hw' : w′ =
        -((((n' + 1 : ℕ) : C') * ((b : C') - k) + ((j' + 1 : ℕ) : C') * d) * η) * w := by
      rw [hwdef, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast at hc ⊢
      linear_combination (A.coeff d ^ j' * N.coeff b ^ n') * hc
    apply hη ((n' + 1) * (b - k) + (j' + 1) * d) (by positivity) w⁻¹ (inv_ne_zero hw)
    rw [Derivation.leibniz_inv, hw', smul_eq_mul]
    have hinv : w⁻¹ ^ 2 * w = w⁻¹ := by rw [pow_two, mul_assoc, inv_mul_cancel₀ hw, mul_one]
    push_cast [Nat.cast_sub hbk]
    linear_combination (((n' : C') + 1) * ((b : C') - k) + ((j' : C') + 1) * d) * η * hinv
  have hb : b ≤ k := by
    by_contra hbk
    exact htop (by omega) (by omega)
  have hbd : b = k → B.natDegree = d := by
    intro hbk
    by_contra hne
    exact htop (by omega) (by omega)
  -- the bottom coefficient
  set i₀ := N.natTrailingDegree with hidef
  have hib : i₀ ≤ b := natTrailingDegree_le_natDegree N
  have hlow : ∀ i < i₀, N.coeff i = 0 := fun i hi ↦ coeff_eq_zero_of_lt_natTrailingDegree hi
  have hmulj : ∀ P Q : C'[X], (∀ i < i₀, Q.coeff i = 0) →
      (P * Q).coeff i₀ = P.coeff 0 * Q.coeff i₀ := by
    intro P Q hQ
    rw [coeff_mul, Finset.sum_eq_single (0, i₀)]
    · rintro ⟨a, c⟩ hac hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hac
      have hc : c < i₀ := by
        by_contra hc
        apply hne
        ext <;> simp <;> omega
      rw [hQ c hc, mul_zero]
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h0
  have hni : N.coeff i₀ ≠ 0 := mt trailingCoeff_eq_zero.mp hN0
  have hc := congrArg (fun P ↦ P.coeff i₀) hid
  simp only [coeff_add, coeff_C_mul] at hc
  rw [hmulj _ _ (fun i hi ↦ by rw [hNc, hlow i hi]; simp), hmulj _ _ hlow, coeff_mul_X_pow',
    hNc, hAc] at hc
  by_cases hik : i₀ < k
  · rw [if_neg (by omega)] at hc
    set w := A.coeff 0 ^ (j' + 1) * N.coeff i₀ ^ (n' + 1) with hwdef
    have hw : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hA0) (pow_ne_zero _ hni)
    apply hη ((n' + 1) * (k - i₀)) (Nat.mul_pos (by omega) (by omega)) w hw
    rw [hwdef, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast [Nat.cast_sub (show i₀ ≤ k by omega)] at hc ⊢
    linear_combination (A.coeff 0 ^ j' * N.coeff i₀ ^ n') * hc
  -- `i₀ = b = k`: then `deg B = deg A`, `B(0) = 0`, and `n A(0) N_k′ + j A(0)′ N_k = 0`
  have hik' : i₀ = k := by omega
  have hbk : b = k := by omega
  rw [if_pos (by omega), show i₀ - k = 0 by omega, hB0 (hbd hbk)] at hc
  apply hker (N.coeff i₀) hni
  rw [show (k : C') = (i₀ : C') by rw [hik']] at hc
  push_cast at hc ⊢
  linear_combination hc

end KumRde

end Differential

open Polynomial Differential IntermediateField

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX IntermediateField

universe u

/-- The potential `(j/n) a₀′/a₀`, one level below the top. -/
def jnFr (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (m j n : ℕ) (a0 : LC m) : FRep (LC m) :=
  ⟨(MO Fc ks m).zero, [(mcst Fc ks m ((j : ℚ) / n), a0)]⟩

namespace MTower

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

lemma jnFr_ok (m j n : ℕ) (h : T.Tr m) (a0 : LC m) :
    FRepOK (T.MP m h) (jnFr Fc ks m j n a0) := by
  intro cw hcw
  simp only [jnFr, List.mem_singleton] at hcw
  subst hcw
  rw [T.sem_mcst, T.deriv_ratCast]

/-- The potential `(j/n) a₀′/a₀`. -/
lemma sem_jnFr (m j n : ℕ) (h : T.Tr m) (a0 : LC m) :
    (((T.MP m h).sem (fCode (MO Fc ks m) (jnFr Fc ks m j n a0)) : T.F m) : L) =
      ((j : ℚ) / n : L) * logDeriv (T.ev m a0) := by
  rw [sem_fCode, logSumV]
  simp only [jnFr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    (T.MP m h).sem_zero, Derivation.map_zero, zero_add]
  rw [IntermediateField.coe_mul, T.coe_logDeriv_FX, T.sem_mcst, T.sem_MP m h]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
-- the transfer to `F m (t)`
/-- **The degree lemma in the tower**: below an exponential level `t = tₘ` of a tower of any
height, for `0 < j < n`, `A ∈ Fₘ[t]` squarefree of positive degree with `A(0) ≠ 0`, `A(0)ʲ` not a
constant times an `n`-th power in `Fₘ`, and `B ≠ 0` of smaller degree (or of the same degree with
`B(0) = 0`), `z′ + (j/n) (A′/A) z = B/A` has no solution `z ∈ Fₘ₊₁`. -/
theorem kumRde_none (m : ℕ) (hM : T.MixHyp (m + 1)) {a : LC m} (hk : ks m = .exp a)
    (n j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (A B : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false)
    (hB : GPoly.isZero (MO Fc ks m) B = false)
    (hdB : degG (MO Fc ks m) B ≤ degG (MO Fc ks m) A)
    (hB0 : degG (MO Fc ks m) B = degG (MO Fc ks m) A →
      (MO Fc ks m).isZero (B.getD 0 (MO Fc ks m).zero) = true)
    (hker : ∀ e : L, e ∈ T.F m → e ≠ 0 →
      (n : L) * T.ev m (A.getD 0 (MO Fc ks m).zero) * e′ +
        (j : L) * (T.ev m (A.getD 0 (MO Fc ks m).zero))′ * e ≠ 0)
    (z : L) (hz : z ∈ T.F (m + 1))
    (heq : z′ + ((j : ℚ) / n : L) * logDeriv (T.evP m A) * z = T.evP m B / T.evP m A) :
    False := by
  classical
  have h := hM.tr
  have hTm : T.Tr m := h.of_succ
  have htr : Transcendental (T.F m) (T.ts m) := h m (by omega)
  set t := T.ts m with ht
  have hw := T.deriv_ts_aeval m
  let _ := algebraAdjoinSimple (F := T.F m) t
  let _ : Differential (T.F m)[X] := polynomialOfDeriv (T.wPoly m)
  let _ : Differential (T.F m)⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
  have hFR : IsFractionRing (T.F m)[X] (T.F m)⟮t⟯ := isFractionRing_adjoin_simple _ htr
  have hDA : DifferentialAlgebra (T.F m)[X] (T.F m)⟮t⟯ := differentialAlgebra_adjoin_simple _ _ hw
  have hcoe : ∀ P, ((algebraMap (T.F m)[X] (T.F m)⟮t⟯ P : (T.F m)⟮t⟯) : L) = aeval t P :=
    algebraMap_adjoinSimple _
  have hDe : ∀ P : (T.F m)[X], P′ = implicitDeriv (C (T.bX m h a) * X) P := fun P ↦ by
    change implicitDeriv (T.wPoly m) P = _
    rw [T.wPoly_eq_bX m h hk]
  set Ap := GPoly.toPoly (T.MP m hTm) A with hAp
  set Bp := GPoly.toPoly (T.MP m hTm) B with hBp
  have hAev : aeval t Ap = T.evP m A := T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) A
  have hBev : aeval t Bp = T.evP m B := T.aeval_toPoly (T.MP m hTm) (T.sem_MP m hTm) B
  have hder : ∀ P : (T.F m)[X], aeval t P′ = (aeval t P)′ := fun P ↦
    (deriv_aeval_eq_implicitDeriv t (T.wPoly m) hw P).symm
  have hnc : ∀ k : ℕ, (((k : T.F m)) : L) = (k : L) := fun k ↦ by norm_cast
  set zK : (T.F m)⟮t⟯ := ⟨z, (T.mem_F_succ).mp hz⟩ with hzK
  have hK : zK′ + algebraMap (T.F m)[X] (T.F m)⟮t⟯ (C ((j : T.F m) / n)) *
      (algebraMap (T.F m)[X] (T.F m)⟮t⟯ Ap′ / algebraMap (T.F m)[X] (T.F m)⟮t⟯ Ap) * zK =
      algebraMap (T.F m)[X] (T.F m)⟮t⟯ Bp / algebraMap (T.F m)[X] (T.F m)⟮t⟯ Ap := by
    apply Subtype.ext
    have hzz : ((zK : (T.F m)⟮t⟯) : L) = z := rfl
    have hCc : aeval t (C ((j : T.F m) / n)) = (j : L) / n := by
      rw [aeval_C]
      change (((j : T.F m) / n : T.F m) : L) = _
      rw [IntermediateField.coe_div, hnc, hnc]
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div,
      hcoe, hder, hAev, hBev, hzz, hCc]
    change z′ + _ = _
    rw [← heq, logDeriv]
    push_cast
    ring
  refine Differential.kumRde_no_sol (K := (T.F m)⟮t⟯) (T.bX m h a) hDe ?_ ?_ n j hj0 hjn Ap Bp
    (GPoly.squarefreeCheck_sound (T.MP m hTm) hsqc) ?_ ?_ ?_ ?_ ?_ ?_ zK hK
  · intro p hm hp hpX
    have hXp : ¬X ∣ p := fun hX ↦ hpX (eq_of_monic_of_associated hm monic_X
      (associated_of_dvd_dvd (irreducible_X.dvd_symm hp hX) hX))
    exact T.normal_exp m htr hk p hp hXp
  · intro r hr e he
    have := hM.homX T (Nat.lt_succ_self m) hk h (-(r : ℤ)) (by omega) e he
    intro h0; apply this
    push_cast
    linear_combination h0
  · rw [coeff_zero_eq_eval_zero, T.toPoly_eval_zero m hTm A]
    intro h0
    rw [← (T.MP m hTm).isZero_iff] at h0
    rw [h0] at ha0; exact Bool.noConfusion ha0
  · rw [hAp, ← degG_eq (T.MP m hTm) A]; exact hdegpos
  · intro h0
    rw [hBp, ← GPoly.isZero_iff (T.MP m hTm)] at h0
    rw [h0] at hB; exact Bool.noConfusion hB
  · rw [hAp, hBp, ← degG_eq (T.MP m hTm) A, ← degG_eq (T.MP m hTm) B]; exact hdB
  · intro hdd
    rw [hAp, hBp, ← degG_eq (T.MP m hTm) A, ← degG_eq (T.MP m hTm) B] at hdd
    rw [hBp, coeff_zero_eq_eval_zero, T.toPoly_eval_zero m hTm B]
    exact ((T.MP m hTm).isZero_iff _).mp (hB0 hdd)
  · intro e he h0
    apply hker (e : L) e.2 (fun h1 ↦ he (Subtype.ext h1))
    rw [hAp, coeff_zero_eq_eval_zero, T.toPoly_eval_zero m hTm A] at h0
    have := congrArg Subtype.val h0
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv,
      IntermediateField.coe_zero, T.sem_MP m hTm, hnc] at this
    exact this

/-- **The Risch equation of `∫ B θʲ / A`, `θⁿ = A`, has no solution** (the plain branch of
`krDecideC`), by the degree lemma and a kernel one level down. -/
theorem rdeOKFr_kum_false (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ)
    (hn : T.n = m + 1) (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g)
    (n j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (A B : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (ha0 : (MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) = false)
    (hB : GPoly.isZero (MO Fc ks m) B = false)
    (hdB : degG (MO Fc ks m) B ≤ degG (MO Fc ks m) A)
    (hB0 : degG (MO Fc ks m) B = degG (MO Fc ks m) A →
      (MO Fc ks m).isZero (B.getD 0 (MO Fc ks m).zero) = true)
    (hfind : (prdeC Fc ks lv m (jnFr Fc ks m j n (A.getD 0 (MO Fc ks m).zero)) []).find?
      (fun r ↦ !(MO Fc ks m).isZero r.2) = none) :
    rdeOKFr Fc ks lv (m + 1) (kpFr Fc ks m j n A) ((B, denC Fc ks m 0 1 A) : LC (m + 1)) =
      false := by
  have MS := T.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : T.Tr (m + 1) := MS.hyp.tr
  have hTm : T.Tr m := hTr.of_succ
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  have MSm := T.mspecs hmon hdeg lv m (by omega) hcm
  set a0 := A.getD 0 (MO Fc ks m).zero with ha0def
  have ha0v : T.ev m a0 ≠ 0 := fun h0 ↦ by
    rw [← T.sem_MP m hTm, ← IntermediateField.coe_zero (T.F m), Subtype.coe_inj,
      ← (T.MP m hTm).isZero_iff] at h0
    rw [h0] at ha0; exact Bool.noConfusion ha0
  have hnL : (n : L) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hker : ∀ e : L, e ∈ T.F m → e ≠ 0 →
      (n : L) * T.ev m a0 * e′ + (j : L) * (T.ev m a0)′ * e ≠ 0 := by
    intro e he he0 h0
    obtain ⟨r, hr, hr0⟩ := T.halfKer_complete (lv := lv) m hTm (jnFr Fc ks m j n a0)
      (MSm.rde _ (T.jnFr_ok m j n hTm a0)) ⟨e, he⟩ (fun h1 ↦ he0 (congrArg Subtype.val h1)) (by
        apply Subtype.ext
        rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv,
          T.sem_jnFr m j n hTm a0, IntermediateField.coe_zero, logDeriv]
        change e′ + _ * e = 0
        push_cast
        field_simp
        linear_combination h0)
    have := List.find?_eq_none.mp hfind r hr
    simp [hr0] at this
  have hspec := MS.rde _ (T.kpFr_ok m hTr j n A)
  by_contra hne
  rw [Bool.not_eq_false] at hne
  obtain ⟨z, hz⟩ := (T.rdeOKFr_iff (m + 1) hTr _ hspec _).mpr hne
  have hzL := congrArg Subtype.val hz
  rw [IntermediateField.coe_add, IntermediateField.coe_mul, MTower.coe_deriv, T.sem_kpFr m hTr,
    T.sem_frac_code m hTr, T.evP_denC m hTr.of_succ] at hzL
  simp only [pow_zero, one_mul, pow_one] at hzL
  exact T.kumRde_none m MS.hyp hk n j hj0 hjn A B hsqc hdegpos ha0 hB hdB hB0 hker z z.2
    (by rw [← hzL])

end MTower

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- **The negative decision of the degree lemma for an `n`-th root** below an exponential on top
of the tower: `some false` for `∫ B θʲ / A`, `θⁿ = A`, when `0 < j < n`, `gcd(j, n) = 1`,
`A(0) ≠ 0`, `B ≠ 0`, `deg B < deg A` (or `deg B = deg A` and `B(0) = 0`), `A(0)` is not a constant
times an `n`-th power in `Fₘ` (`krZ` finds nothing: the kernel of `krDecideC` is empty) and
`A(0)ʲ` is not one either (the kernel of `(j/n) A(0)′/A(0)`); `none` otherwise. No Risch equation
is solved at the top level. -/
def krNeg (m n j : ℕ) (A B : GPoly (LC m)) (k l : ℕ) : Option Bool :=
  if k == 0 && l == 1 && decide (0 < j) && decide (j < n) && decide (Nat.Coprime j n) &&
      !(MO Fc ks m).isZero (A.getD 0 (MO Fc ks m).zero) &&
      !GPoly.isZero (MO Fc ks m) B &&
      decide (degG (MO Fc ks m) B ≤ degG (MO Fc ks m) A) &&
      (degG (MO Fc ks m) B != degG (MO Fc ks m) A ||
        (MO Fc ks m).isZero (B.getD 0 (MO Fc ks m).zero)) &&
      (krZ Fc ks lv m n A).isNone &&
      ((prdeC Fc ks lv m (jnFr Fc ks m j n (A.getD 0 (MO Fc ks m).zero)) []).find?
        (fun r ↦ !(MO Fc ks m).isZero r.2)).isNone then some false
  else none

namespace MTower

variable {Fc} {ks} {lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

open Classical in
/-- **`krNeg` is correct** (Bronstein's Kummer case over a tower of any height, the negative
side without a Risch equation at the top level): its answer is `krDecideC`'s, hence the decision
of `∫ B θʲ/(tᵏ Aˡ)` for every realization of the tower and every `n`-th root `θ` of `A`
generating the field. -/
theorem krNeg_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    [Fact (Irreducible (toPoly (cycK Fc m n)))]
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A) (hcop : Nat.Coprime n (degG (MO Fc ks m) A))
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (k l : ℕ) (b : Bool)
    (hdec : krNeg Fc ks lv m n j A B k l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ k * T.evP m A ^ l) * θ ^ j) ↔ b = true := by
  unfold krNeg at hdec
  split_ifs at hdec with hg
  obtain rfl := (Option.some.inj hdec).symm
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_true_eq, Option.isNone_iff_eq_none] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hj0⟩, hjn⟩, hjc⟩, ha0⟩, hB⟩, hdB⟩, hB0⟩, hZ⟩, hfind⟩ := hg
  have hB0' : degG (MO Fc ks m) B = degG (MO Fc ks m) A →
      (MO Fc ks m).isZero (B.getD 0 (MO Fc ks m).zero) = true := by
    intro hdd
    rw [hdd] at hB0
    simpa using hB0
  have hplain := T.rdeOKFr_kum_false hmon hdeg m hn hc hk n j hj0 hjn A B hsqc hdegpos ha0 hB hdB
    hB0' hfind
  have hdec' : krDecideC Fc ks lv m n j A B 0 1 (fun fK ↦ searchCert fK n) [] 0 (fun _ ↦ 0) =
      some false := by
    unfold krDecideC
    dsimp only
    have h1n : 1 < n := by omega
    rw [if_neg (by simp [h1n, hj0, hjn, hjc]), if_neg (by rw [ha0]; exact Bool.false_ne_true), hZ,
      hplain]
  exact T.krDecideC_correct hmon hdeg m hn hc hk n j A hsqc hdegpos hcop θ hθ hgen B 0 1 [] 0
    (fun _ ↦ 0) _ false hdec'

end MTower

end Curves.MT
