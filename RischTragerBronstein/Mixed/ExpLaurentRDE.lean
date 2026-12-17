import RischTragerBronstein.Computable.RDENonCancelHexp
import RischTragerBronstein.RDE.ExpArgConstants
import RischTragerBronstein.RDE.ExponentialDenominatorPoly

/-!
# The Risch equation with a Laurent coefficient over a hyperexponential (a141)

`K₂ = K₁(t₁)`, `t₁′ = η t₁`. For `t₂ = exp a` with `a` a *Laurent* polynomial in `t₁`
(`sin(sin(sin x))`: `a = (T₁ − 1/T₁)/2`, `T₁ = exp(i sin x)`), `a′ = G / t₁ᵏ` with `G ∈ K₁[t₁]`,
`k ≥ 1`, `t₁ ∤ G` and `deg G > k` (both a pole at `t₁ = 0` and a positive degree at `∞`):

* `no_rde_homogeneous_laurent`: `e′ + (G/t₁ᵏ) e = 0` has no non-zero solution in `K₂` (degree
  count on `t₁ᵏ (P′Q − PQ′) + G P Q = 0`); `transcendental_exp_laurent`,
  `exp_laurent_no_new_constants`: `t₂` is a monomial over `K₂` without new constants;
* `rde_regularAt_X_laurent`, `rde_denominator_laurent`: a solution of
  `y′ + (G/t₁ᵏ) y = A/(t₁ˢ D₁)` (`t₁ ∤ D₁`) is `Y/(t₁ˢ D₁)`, `Y` a polynomial with
  `t₁ᵏ D₁ Y′ + (G D₁ − t₁ᵏ (s η D₁ + D₁′)) Y = A t₁ᵏ D₁` — the order at `t₁ = 0` is forced by
  the pole of the coefficient (no cancellation there, unlike the polynomial case);
* `GPoly.rdeNCLoop_complete`: the top-down loop of `GPoly.rdeNC` is complete for any
  `Dm Y′ + P₀ Y = Rm` with `deg (Dm Z′) < deg P₀ + deg Z`;
* `Tower.rdeEL` (the executable solver on codes), `rdeEL_sound`, `rdeEL_complete`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Differential

section Homogeneous

variable {K₁ K₂ : Type*} [Field K₁] [CharZero K₁] [Differential K₁] [Differential K₁[X]]
variable [Field K₂] [Algebra K₁[X] K₂] [IsFractionRing K₁[X] K₂] [Differential K₂]
variable [DifferentialAlgebra K₁[X] K₂]

local notation "φ₂" => algebraMap K₁[X] K₂

/-- **No non-zero solution of `e′ + (G/t₁ᵏ) e = 0` when `deg G > k`.** -/
theorem no_rde_homogeneous_laurent (hder : ∀ P : K₁[X], (P′).natDegree ≤ P.natDegree)
    (G : K₁[X]) (k : ℕ) (hG : k < G.natDegree) (e : K₂) (he : e ≠ 0) :
    e′ + φ₂ G / φ₂ X ^ k * e ≠ 0 := by
  intro h
  have hinj : Function.Injective φ₂ := IsFractionRing.injective K₁[X] K₂
  obtain ⟨P, Q, hQ, hPQ⟩ := IsFractionRing.div_surjective (A := K₁[X]) e
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hφQ : φ₂ Q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hQ0
  have hφX : φ₂ X ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact he (by rw [← hPQ, map_zero, zero_div])
  have hG0 : G ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hG
    exact absurd hG (by omega)
  rw [← hPQ, Derivation.leibniz_div, deriv_algebraMap, deriv_algebraMap] at h
  simp only [smul_eq_mul] at h
  have h' : φ₂ (X ^ k * (P′ * Q - P * Q′) + G * P * Q) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow]
    have hXk : φ₂ X ^ k ≠ 0 := pow_ne_zero _ hφX
    field_simp at h
    linear_combination h
  have h'' : X ^ k * (P′ * Q - P * Q′) + G * P * Q = 0 := hinj (by rw [h', map_zero])
  have hgPQ : (G * P * Q).natDegree = G.natDegree + P.natDegree + Q.natDegree := by
    rw [natDegree_mul (mul_ne_zero hG0 hP0) hQ0, natDegree_mul hG0 hP0]
  have hlt : (X ^ k * (P′ * Q - P * Q′)).natDegree < (G * P * Q).natDegree := by
    rw [hgPQ]
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have : (P′ * Q - P * Q′).natDegree ≤ P.natDegree + Q.natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · calc (P′ * Q).natDegree ≤ (P′).natDegree + Q.natDegree := natDegree_mul_le
          _ ≤ P.natDegree + Q.natDegree := by have := hder P; omega
      · calc (P * Q′).natDegree ≤ P.natDegree + (Q′).natDegree := natDegree_mul_le
          _ ≤ P.natDegree + Q.natDegree := by have := hder Q; omega
    omega
  have hne : X ^ k * (P′ * Q - P * Q′) + G * P * Q ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_zero, hgPQ] at this
    omega
  exact hne h''

variable {E : Type*} [Field E] [Algebra K₂ E] [Differential E] [DifferentialAlgebra K₂ E]
variable [CharZero K₂]

/-- **`exp a` is transcendental over `K₂` when `a′ = G/t₁ᵏ`, `deg G > k`.** -/
theorem transcendental_exp_laurent (hder : ∀ P : K₁[X], (P′).natDegree ≤ P.natDegree)
    (G : K₁[X]) (k : ℕ) (hG : k < G.natDegree) {t : E} (ht0 : t ≠ 0)
    (ht : t′ = algebraMap K₂ E (φ₂ G / φ₂ X ^ k) * t) : Transcendental K₂ t := by
  refine transcendental_exponential (φ₂ G / φ₂ X ^ k) ht0 ht fun n hn b hb ↦ ?_
  by_contra hb0
  have hG' : k < (-(C (n : K₁)) * G).natDegree := by
    rw [natDegree_mul (neg_ne_zero.mpr (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)))
      (fun h0 ↦ by rw [h0, natDegree_zero] at hG; omega), natDegree_neg, natDegree_C]
    omega
  refine no_rde_homogeneous_laurent hder _ k hG' b hb0 ?_
  rw [hb, map_mul, map_neg, show (C (n : K₁) : K₁[X]) = (n : K₁[X]) from map_natCast C n,
    map_natCast]
  ring

variable [Differential K₂[X]]

/-- **No new constants** when adjoining `exp a`, `a′ = G/t₁ᵏ`, `deg G > k`, to `K₂`. -/
theorem exp_laurent_no_new_constants (hder : ∀ P : K₁[X], (P′).natDegree ≤ P.natDegree)
    (G : K₁[X]) (k : ℕ) (hG : k < G.natDegree)
    (hD₃ : ∀ P : K₂[X], P′ = implicitDeriv (C (φ₂ G / φ₂ X ^ k) * X) P)
    (P : K₂[X]) (n : ℕ) (h : P′ * X ^ n = P * (X ^ n)′) : ∃ e : K₂, P = C e * X ^ n := by
  set η := φ₂ G / φ₂ X ^ k with hη
  refine ⟨P.coeff n, ?_⟩
  have hP : implicitDeriv (C η * X) P = C (n * η) * P := by
    rw [hD₃, hD₃, deriv_X_pow] at h
    have hX : (X : K₂[X]) ^ n ≠ 0 := pow_ne_zero _ X_ne_zero
    apply mul_right_cancel₀ hX
    rw [h]; ring
  ext j
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs with hjn
  · rw [hjn, mul_one]
  rw [mul_zero]
  have hc := congrArg (fun Q : K₂[X] ↦ Q.coeff j) hP
  simp only [coeff_implicitDeriv_C_mul_X, coeff_C_mul] at hc
  have hG0 : G ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hG; omega
  have hG' : k < (C ((j : K₁) - n) * G).natDegree := by
    rw [natDegree_mul (C_ne_zero.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hjn))) hG0,
      natDegree_C]
    omega
  by_contra hne
  refine no_rde_homogeneous_laurent hder _ k hG' (P.coeff j) hne ?_
  rw [map_mul, C_sub, map_sub, show (C (j : K₁) : K₁[X]) = (j : K₁[X]) from map_natCast C j,
    show (C (n : K₁) : K₁[X]) = (n : K₁[X]) from map_natCast C n, map_natCast, map_natCast]
  rw [hη] at hc
  linear_combination hc

end Homogeneous

section Denominator

variable {C' K : Type*} [Field C'] [CharZero C'] [Differential C'] [Differential C'[X]]
variable [Field K] [Algebra C'[X] K] [IsFractionRing C'[X] K] [Differential K]
variable [DifferentialAlgebra C'[X] K]

local notation "φ" => algebraMap C'[X] K

/-- **The order at `X` with a Laurent coefficient**: `y′ + (G/Xᵏ) y = A/(Xˢ D₁)`, `k ≥ 1`,
`X ∤ G`, forces `ord_X y ≥ k − s ≥ −s`. -/
theorem rde_regularAt_X_laurent (η : C') (hD : ∀ P : C'[X], P′ = implicitDeriv (C η * X) P)
    (G : C'[X]) (k : ℕ) (hk : 1 ≤ k) (hG : ¬X ∣ G) (A D₁ : C'[X]) (hD₁ : ¬X ∣ D₁) (s : ℕ)
    (y : K) (h : y′ + φ G / φ X ^ k * y = φ A / (φ X ^ s * φ D₁)) :
    y * φ X ^ s ∈ regularAt K (X : C'[X]) prime_X := by
  have hinj : Function.Injective φ := IsFractionRing.injective C'[X] K
  have hXp : Prime (X : C'[X]) := prime_X
  have hXm : φ X ∈ regularAt K X hXp := algebraMap_mem_regularAt hXp X
  have hX0 : φ X ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  by_cases hy0 : y = 0
  · rw [hy0, zero_mul]; exact zero_mem _
  obtain ⟨n, u, hu, hy⟩ := exists_zpow_mul_isUnitAt hXp hy0
  rcases le_or_gt (-(s : ℤ)) n with hn | hn
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, n + s = i := ⟨(n + s).toNat, by omega⟩
    rw [hy, mul_comm, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hX0, add_comm, hi, zpow_natCast]
    exact mul_mem (pow_mem hXm i) (hu.mem_regularAt hXp)
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℕ, s < r ∧ n = -(r : ℤ) := ⟨n.natAbs, by omega, by omega⟩
  exfalso
  have hy' : y = u / φ X ^ r := by rw [hy, zpow_neg, zpow_natCast]; field_simp
  have hXr : (φ X ^ r)′ = φ (C (r * η)) * φ X ^ r := by
    rw [← map_pow, deriv_algebraMap, hD, deriv_X_pow, map_mul, map_pow]
  -- `(y′ + g y) X ^ (r + k) = X ^ k (u′ − r η u) + G u`
  have hkey : (y′ + φ G / φ X ^ k * y) * φ X ^ (r + k) =
      φ X ^ k * (u′ - φ (C (r * η)) * u) + φ G * u := by
    rw [hy', Derivation.leibniz_div, hXr]
    simp only [smul_eq_mul]
    have hXr0 : φ X ^ r ≠ 0 := pow_ne_zero _ hX0
    have hXk0 : φ X ^ k ≠ 0 := pow_ne_zero _ hX0
    rw [pow_add]
    field_simp
  -- `G u` is a unit at `X`
  have hGu : IsUnitAt K (X : C'[X]) (φ G * u) := by
    obtain ⟨a, b, ha, hb, hab⟩ := hu
    refine ⟨G * a, b, fun hd ↦ (hXp.dvd_or_dvd hd).elim hG ha, hb, ?_⟩
    rw [map_mul, ← hab]; ring
  obtain ⟨j, hj⟩ : ∃ j, r + k = s + (j + 1) := ⟨r + k - s - 1, by omega⟩
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hφD₁ : φ D₁ ≠ 0 := map_ne_zero_of_not_dvd hXp hD₁
  refine hGu.ne_mul hXp (f := φ A * φ X ^ j / φ D₁ - φ X ^ k' * (u′ - φ (C (r * η)) * u))
    (sub_mem ⟨A * X ^ j, D₁, hD₁, by rw [map_mul, map_pow]; field_simp⟩
      (mul_mem (pow_mem hXm _) (sub_mem (deriv_mem_regularAt hXp (hu.mem_regularAt hXp))
        (mul_mem (algebraMap_mem_regularAt hXp _) (hu.mem_regularAt hXp))))) ?_
  have := hkey
  rw [h] at this
  have e : φ A / (φ X ^ s * φ D₁) * φ X ^ (r + k) = φ X * (φ A * φ X ^ j / φ D₁) := by
    rw [hj, pow_add, pow_succ]
    field_simp
  rw [e, hk', pow_succ] at this
  linear_combination -this

/-- **The denominator with a Laurent coefficient**: `y Xˢ D₁` is a polynomial `Y`, and
`Xᵏ D₁ Y′ + (G D₁ − Xᵏ (s η D₁ + D₁′)) Y = A Xᵏ D₁`. -/
theorem rde_denominator_laurent (η : C') (hD : ∀ P : C'[X], P′ = implicitDeriv (C η * X) P)
    (hnorm : ∀ p : C'[X], p.Monic → Irreducible p → p ≠ X → ¬p ∣ p′) (G : C'[X]) (k : ℕ)
    (hk : 1 ≤ k) (hG : ¬X ∣ G) (A D₁ : C'[X]) (hD₁ : ¬X ∣ D₁) (s : ℕ) (y : K)
    (h : y′ + φ G / φ X ^ k * y = φ A / (φ X ^ s * φ D₁)) :
    ∃ Y : C'[X], y * (φ X ^ s * φ D₁) = φ Y ∧
      X ^ k * D₁ * Y′ + (G * D₁ - X ^ k * (C (s * η) * D₁ + D₁′)) * Y = A * (X ^ k * D₁) := by
  have hinj : Function.Injective φ := IsFractionRing.injective C'[X] K
  have hD₁0 : D₁ ≠ 0 := fun h0 ↦ hD₁ (h0 ▸ dvd_zero X)
  have hφD₁ : φ D₁ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hD₁0
  have hX0 : φ X ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  obtain ⟨Y, hY⟩ : ∃ Y : C'[X], y * (φ X ^ s * φ D₁) = φ Y := by
    refine exists_polynomial_of_regularAt _ fun p hm hp ↦ ?_
    by_cases hpX : p = X
    · subst hpX
      rw [← mul_assoc]
      exact mul_mem (rde_regularAt_X_laurent η hD G k hk hG A D₁ hD₁ s y h)
        (algebraMap_mem_regularAt _ D₁)
    · have hpXk : ¬p ∣ X ^ k := fun hd ↦ hpX (by
        have hdX := hp.prime.dvd_of_dvd_pow hd
        exact eq_of_monic_of_associated hm monic_X
          (associated_of_dvd_dvd hdX (hp.dvd_symm irreducible_X hdX)))
      have hreg := rde_regularAt_of_normal p hp (hnorm p hm hp hpX) (φ G / φ X ^ k)
        ⟨G, X ^ k, hpXk, by
          rw [map_pow]; field_simp⟩ A (X ^ s * D₁)
        (mul_ne_zero (pow_ne_zero _ X_ne_zero) hD₁0) y (by rw [map_mul, map_pow]; exact h)
      rwa [map_mul, map_pow] at hreg
  refine ⟨Y, hY, ?_⟩
  have hyY : y = φ Y / (φ X ^ s * φ D₁) := by rw [← hY]; field_simp
  apply hinj
  simp only [map_add, map_mul, map_sub, map_pow, ← deriv_algebraMap]
  have hXs' : (φ X ^ s)′ = φ (C (s : C')) * φ (C η) * φ X ^ s := by
    rw [← map_pow, deriv_algebraMap, hD, deriv_X_pow, C_mul, map_mul, map_mul, map_pow]
  have h2 := h
  rw [hyY, Derivation.leibniz_div, Derivation.leibniz, hXs'] at h2
  simp only [smul_eq_mul] at h2
  have hXs0 : φ X ^ s ≠ 0 := pow_ne_zero _ hX0
  have hXk0 : φ X ^ k ≠ 0 := pow_ne_zero _ hX0
  field_simp at h2
  field_simp
  linear_combination h2

end Denominator

end Differential

namespace GPoly

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
variable [Differential K[X]]

/-- **Completeness of the top-down loop** for `Dm Y′ + P₀ Y = Rm`, whenever
`deg (Dm Z′) < deg P₀ + deg Z` for every `Z ≠ 0`. -/
theorem rdeNCLoop_complete (w Dm P₀ : GPoly α)
    (hD : ∀ P : K[X], P′ = implicitDeriv (toPoly M w) P) (htP : trim O P₀ ≠ [])
    (hkey0 : ∀ Z : K[X], Z ≠ 0 →
      (toPoly M Dm * Z′).natDegree < (toPoly M P₀).natDegree + Z.natDegree)
    (Rm : GPoly α) (Z : K[X]) (hZ : toPoly M Dm * Z′ + toPoly M P₀ * Z = toPoly M Rm) :
    isZero O (rdeNCLoop O w Dm P₀ (O.inv (lead O (trim O P₀))) ((trim O P₀).length - 1)
      ((trim O Rm).length - ((trim O P₀).length - 1)) [] Rm).2 = true := by
  classical
  obtain ⟨hm, hlcP, hlc0⟩ := natDegree_toPoly_of_trim_ne_nil M htP
  set m := (trim O P₀).length - 1 with hmdef
  have hP₀0 : toPoly M P₀ ≠ 0 := fun h0 ↦ htP ((trim_eq_nil_iff M P₀).mpr h0)
  have hlcP' : M.sem (lead O (trim O P₀)) = (toPoly M P₀).leadingCoeff := by
    rw [leadingCoeff, hm, hlcP]
  have hkey : ∀ Z : K[X], Z ≠ 0 → (toPoly M Dm * Z′).natDegree < m + Z.natDegree :=
    fun Z hZ0 ↦ by rw [← hm]; exact hkey0 Z hZ0
  have hloop : ∀ (fuel : ℕ) (Y Rm : GPoly α) (Z : K[X]),
      toPoly M Dm * Z′ + toPoly M P₀ * Z = toPoly M Rm → Z.degree < fuel →
      isZero O (rdeNCLoop O w Dm P₀ (O.inv (lead O (trim O P₀))) m fuel Y Rm).2 = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro Y Rm Z hZ hdeg
      have hZ0 : Z = 0 := degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp (by exact_mod_cast hdeg))
      rw [hZ0, map_zero, mul_zero, mul_zero, add_zero] at hZ
      show isZero O Rm = true
      exact (isZero_iff M Rm).mpr hZ.symm
    | succ fuel ih =>
      intro Y Rm Z hZ hdeg
      have hZdeg : Z.natDegree ≤ fuel := by
        by_cases hZ0 : Z = 0
        · rw [hZ0, natDegree_zero]; exact Nat.zero_le _
        · have := (degree_eq_natDegree hZ0) ▸ hdeg
          exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
      have hcoeff : (toPoly M Rm).coeff (fuel + m) = (toPoly M P₀).leadingCoeff * Z.coeff fuel := by
        rw [← hZ, coeff_add, add_comm fuel m]
        have h0 : (toPoly M Dm * Z′).coeff (m + fuel) = 0 := by
          by_cases hZ0 : Z = 0
          · rw [hZ0, map_zero, mul_zero, coeff_zero]
          · exact coeff_eq_zero_of_natDegree_lt ((hkey Z hZ0).trans_le (by omega))
        rw [h0, zero_add]
        rcases Nat.lt_or_ge Z.natDegree fuel with hlt | hge
        · have h1 : (toPoly M P₀ * Z).coeff (m + fuel) = 0 :=
            coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
          rw [h1, coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
        · have hZn : Z.natDegree = fuel := le_antisymm hZdeg hge
          rw [← hZn, ← hm, coeff_mul_degree_add_degree]
          rfl
      have hc : M.sem (O.mul (coeffAt O Rm (fuel + m)) (O.inv (lead O (trim O P₀)))) =
          Z.coeff fuel := by
        rw [M.sem_mul, M.sem_inv, sem_coeffAt, hcoeff, hlcP']
        have : (toPoly M P₀).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP₀0
        field_simp
      rw [rdeNCLoop]
      refine ih _ _ (Z - C (Z.coeff fuel) * X ^ fuel) ?_ ?_
      · simp only [toPoly_sub, toPoly_add, toPoly_mul, toPoly_derivT, toPoly_monomial, hc, map_sub]
        rw [← hZ, ← hD]
        ring
      · rw [degree_lt_iff_coeff_zero]
        intro n hn
        rw [coeff_sub, coeff_C_mul, coeff_X_pow]
        rcases Nat.lt_or_ge fuel n with hlt | hge
        · rw [if_neg (by omega), mul_zero, sub_zero]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
        · have : n = fuel := by omega
          subst this
          simp
  refine hloop _ [] Rm Z hZ ?_
  by_cases hZ0 : Z = 0
  · rw [hZ0, degree_zero]; exact WithBot.bot_lt_coe _
  have hPZ : (toPoly M P₀ * Z).natDegree = m + Z.natDegree := by rw [natDegree_mul hP₀0 hZ0, hm]
  have hAD : (toPoly M Rm).natDegree = m + Z.natDegree := by
    rw [← hZ, natDegree_add_eq_right_of_natDegree_lt (by rw [hPZ]; exact hkey Z hZ0), hPZ]
  have hAD0 : toPoly M Rm ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hAD
    have h1 : toPoly M P₀ * Z ≠ 0 := mul_ne_zero hP₀0 hZ0
    have h2 : toPoly M Dm * Z′ + toPoly M P₀ * Z = 0 := by rw [hZ, h0]
    have h3 : (toPoly M Dm * Z′ + toPoly M P₀ * Z).natDegree = m + Z.natDegree := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hPZ]; exact hkey Z hZ0), hPZ]
    rw [h2, natDegree_zero] at h3
    have h4 : (toPoly M P₀ * Z).natDegree = 0 := by omega
    have h5 := hkey Z hZ0
    omega
  have htAD : trim O Rm ≠ [] := fun h0 ↦ hAD0 ((trim_eq_nil_iff M _).mp h0)
  obtain ⟨hlen, -, -⟩ := natDegree_toPoly_of_trim_ne_nil M htAD
  have hpos := List.length_pos_of_ne_nil htAD
  rw [degree_eq_natDegree hZ0]
  exact_mod_cast (by omega : Z.natDegree < (trim O Rm).length - m)

end GPoly

namespace Tower

section Defs

variable {R : Type*} [Field R] [DecidableEq R] [HasNatTest R]

/-- The data of the loop for `y′ + z (G/t₁ᵏ) y = A/D`: `(σ, D₁, Dm, P₀, Rm)` with
`D = t₁^σ D₁`, `Dm = t₁ᵏ D₁`, `P₀ = z G D₁ − t₁ᵏ (σ η D₁ + D₁′)`, `Rm = A t₁ᵏ D₁`. -/
def rdeELData (Hn Hd : CPoly R) (G : GPoly (GFrac R)) (k : ℕ) (z : ℤ) (A D : GPoly (GFrac R)) :
    ℕ × GPoly (GFrac R) × GPoly (GFrac R) × GPoly (GFrac R) × GPoly (GFrac R) :=
  let O := ops₁g R
  let sp := GPoly.splitX O D
  let Xk := GPoly.monomial O k O.one
  let Dm := GPoly.mul O Xk sp.2
  let P₀ := GPoly.sub O (GPoly.mul O (GPoly.smul O (constZ z) G) sp.2)
    (GPoly.mul O Xk (GPoly.add O (GPoly.mul O (mEtaH Hn Hd sp.1) sp.2)
      (GPoly.derivT O (hexpW Hn Hd) sp.2)))
  (sp.1, sp.2, Dm, P₀, GPoly.mul O A Dm)

/-- **The solver** of `y′ + z (G/t₁ᵏ) y = A/D` over `R(x)(t₁)`: `Y` with `y = Y/D`. -/
def rdeEL (Hn Hd : CPoly R) (G : GPoly (GFrac R)) (k : ℕ) (z : ℤ) (A D : GPoly (GFrac R)) :
    Option (GPoly (GFrac R)) :=
  let O := ops₁g R
  let d := rdeELData Hn Hd G k z A D
  let tP := GPoly.trim O d.2.2.2.1
  if tP = [] then none
  else
    let st := GPoly.rdeNCLoop O (hexpW Hn Hd) d.2.2.1 d.2.2.2.1 (O.inv (GPoly.lead O tP))
      (tP.length - 1) ((GPoly.trim O d.2.2.2.2).length - (tP.length - 1)) [] d.2.2.2.2
    if GPoly.isZero O st.2 then some st.1 else none

end Defs

variable {R S K₁ K₂ : Type*} [Field R] [DecidableEq R] [CharZero R] [HasNatTest R] [Field S]
variable [CPoly.HasRatRoots R] [DecidableEq S] [CharZero S]
variable [Differential S] [Differential S[X]] [Field K₁] [CharZero K₁] [Algebra S[X] K₁]
variable [IsFractionRing S[X] K₁] [Differential K₁] [DifferentialAlgebra S[X] K₁]
variable [Differential K₁[X]] [Field K₂] [Differential K₂] [Algebra K₁[X] K₂]
variable [IsFractionRing K₁[X] K₂] [DifferentialAlgebra K₁[X] K₂]
variable (ι : R →+* S) (h0 : ∀ s : S, s′ = 0) (hD : ∀ P : S[X], P′ = derivative P)

local notation "φ" => algebraMap S[X] K₁
local notation "φ₂" => algebraMap K₁[X] K₂
local notation "𝓜₁" => M₁In (K₁ := K₁) ι h0 hD

include h0 hD

lemma rdeELData_spec (Hn Hd : CPoly R)
    (hD₂ : ∀ P : K₁[X], P′ = implicitDeriv (C (ηh ι Hn Hd) * X) P)
    (G : GPoly (GFrac R)) (k : ℕ) (z : ℤ) (A D : GPoly (GFrac R)) :
    GPoly.toPoly 𝓜₁ D = X ^ (rdeELData Hn Hd G k z A D).1 *
        GPoly.toPoly 𝓜₁ (rdeELData Hn Hd G k z A D).2.1 ∧
      GPoly.toPoly 𝓜₁ (rdeELData Hn Hd G k z A D).2.2.1 =
        X ^ k * GPoly.toPoly 𝓜₁ (rdeELData Hn Hd G k z A D).2.1 ∧
      GPoly.toPoly 𝓜₁ (rdeELData Hn Hd G k z A D).2.2.2.1 =
        (z : K₁[X]) * GPoly.toPoly 𝓜₁ G * GPoly.toPoly 𝓜₁ (rdeELData Hn Hd G k z A D).2.1 -
          X ^ k * (C (((rdeELData Hn Hd G k z A D).1 : K₁) * ηh ι Hn Hd) *
            GPoly.toPoly 𝓜₁ (rdeELData Hn Hd G k z A D).2.1 +
            (GPoly.toPoly 𝓜₁ (rdeELData Hn Hd G k z A D).2.1)′) ∧
      GPoly.toPoly 𝓜₁ (rdeELData Hn Hd G k z A D).2.2.2.2 =
        GPoly.toPoly 𝓜₁ A * (X ^ k * GPoly.toPoly 𝓜₁ (rdeELData Hn Hd G k z A D).2.1) := by
  have hDW : ∀ P : K₁[X], P′ = implicitDeriv (GPoly.toPoly 𝓜₁ (hexpW Hn Hd)) P := fun P ↦ by
    rw [toPoly_hexpW_In]; exact hD₂ P
  refine ⟨GPoly.toPoly_splitX 𝓜₁ D, ?_, ?_, ?_⟩
  · simp only [rdeELData, GPoly.toPoly_mul, toPoly_monomial_one ι h0 hD]
  · simp only [rdeELData, GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_add, GPoly.toPoly_smul,
      GPoly.toPoly_derivT, toPoly_monomial_one ι h0 hD, toPoly_mEtaH ι h0 hD, sem_constZ ι h0 hD,
      ← hDW]
    rw [show (C (z : K₁) : K₁[X]) = (z : K₁[X]) from map_intCast (C : K₁ →+* K₁[X]) z]
  · simp only [rdeELData, GPoly.toPoly_mul, toPoly_monomial_one ι h0 hD]

/-- **Soundness** of `rdeEL`: `Y / D` solves `y′ + z (G/t₁ᵏ) y = A/D`. -/
theorem rdeEL_sound (Hn Hd : CPoly R)
    (hD₂ : ∀ P : K₁[X], P′ = implicitDeriv (C (ηh ι Hn Hd) * X) P)
    (G : GPoly (GFrac R)) (k : ℕ) (z : ℤ) (A D : GPoly (GFrac R))
    (hD0 : GPoly.toPoly 𝓜₁ D ≠ 0) {Y : GPoly (GFrac R)} (h : rdeEL Hn Hd G k z A D = some Y) :
    (φ₂ (GPoly.toPoly 𝓜₁ Y) / φ₂ (GPoly.toPoly 𝓜₁ D))′ +
      (z : K₂) * (φ₂ (GPoly.toPoly 𝓜₁ G) / φ₂ X ^ k) *
        (φ₂ (GPoly.toPoly 𝓜₁ Y) / φ₂ (GPoly.toPoly 𝓜₁ D)) =
      φ₂ (GPoly.toPoly 𝓜₁ A) / φ₂ (GPoly.toPoly 𝓜₁ D) := by
  have hinj : Function.Injective φ₂ := IsFractionRing.injective K₁[X] K₂
  have hDW : ∀ P : K₁[X], P′ = implicitDeriv (GPoly.toPoly 𝓜₁ (hexpW Hn Hd)) P := fun P ↦ by
    rw [toPoly_hexpW_In]; exact hD₂ P
  obtain ⟨hsp, hDm, hP₀, hRm⟩ := rdeELData_spec ι h0 hD Hn Hd hD₂ G k z A D
  simp only [rdeEL] at h
  generalize rdeELData Hn Hd G k z A D = d at h hsp hDm hP₀ hRm
  obtain ⟨σ, D₁, Dm, P₀, Rm⟩ := d
  simp only at h hsp hDm hP₀ hRm
  split_ifs at h with h1 h2
  have hinv := GPoly.rdeNCLoop_invariant 𝓜₁ (hexpW Hn Hd) Dm P₀
    ((ops₁g R).inv (GPoly.lead (ops₁g R) (GPoly.trim (ops₁g R) P₀)))
    ((GPoly.trim (ops₁g R) P₀).length - 1) hDW
    ((GPoly.trim (ops₁g R) Rm).length - ((GPoly.trim (ops₁g R) P₀).length - 1)) [] Rm
  rw [Option.some.inj h, (GPoly.isZero_iff 𝓜₁ _).mp h2, add_zero] at hinv
  simp only [GPoly.toPoly_nil, map_zero, mul_zero, zero_add] at hinv
  rw [hDm, hP₀, hRm] at hinv
  have hD₁0 : GPoly.toPoly 𝓜₁ D₁ ≠ 0 := fun h0' ↦ hD0 (by rw [hsp, h0', mul_zero])
  have hφD₁ : φ₂ (GPoly.toPoly 𝓜₁ D₁) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hD₁0
  have hX0 : φ₂ (X : K₁[X]) ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  have hXσ : (φ₂ (X : K₁[X]) ^ σ)′ = φ₂ (C (σ : K₁)) * φ₂ (C (ηh ι Hn Hd)) * φ₂ X ^ σ := by
    rw [← map_pow, deriv_algebraMap, hD₂, deriv_X_pow, C_mul, map_mul, map_mul, map_pow]
  have := congrArg φ₂ hinv
  simp only [map_add, map_mul, map_sub, map_pow, map_intCast, ← deriv_algebraMap] at this
  rw [hsp, map_mul, map_pow, Derivation.leibniz_div, Derivation.leibniz, hXσ]
  simp only [smul_eq_mul]
  have hXσ0 : φ₂ (X : K₁[X]) ^ σ ≠ 0 := pow_ne_zero _ hX0
  have hXk0 : φ₂ (X : K₁[X]) ^ k ≠ 0 := pow_ne_zero _ hX0
  field_simp
  linear_combination this

/-- **Completeness** of `rdeEL`: `z ≠ 0`, `k ≥ 1`, `t₁ ∤ G`, `deg G > k`, `t₁` a monomial
without new constants; a solution `y ∈ K₂` forces `rdeEL` to succeed. -/
theorem rdeEL_complete (Hn Hd : CPoly R)
    (hD₂ : ∀ P : K₁[X], P′ = implicitDeriv (C (ηh ι Hn Hd) * X) P)
    (hconst : ∀ (P : K₁[X]) (n : ℕ), P′ * X ^ n = P * (X ^ n)′ → ∃ e : K₁, P = C e * X ^ n)
    (G : GPoly (GFrac R)) (k : ℕ) (hk : 1 ≤ k) (hGX : ¬X ∣ GPoly.toPoly 𝓜₁ G)
    (hGdeg : k < (GPoly.toPoly 𝓜₁ G).natDegree) (z : ℤ) (hz : z ≠ 0) (A D : GPoly (GFrac R))
    (hD0 : GPoly.toPoly 𝓜₁ D ≠ 0) (y : K₂)
    (hy : y′ + (z : K₂) * (φ₂ (GPoly.toPoly 𝓜₁ G) / φ₂ X ^ k) * y =
      φ₂ (GPoly.toPoly 𝓜₁ A) / φ₂ (GPoly.toPoly 𝓜₁ D)) :
    (rdeEL Hn Hd G k z A D).isSome = true := by
  have hinj : Function.Injective φ₂ := IsFractionRing.injective K₁[X] K₂
  have hDW : ∀ P : K₁[X], P′ = implicitDeriv (GPoly.toPoly 𝓜₁ (hexpW Hn Hd)) P := fun P ↦ by
    rw [toPoly_hexpW_In]; exact hD₂ P
  have hnorm := normal_of_hconst (ηh ι Hn Hd) hD₂ hconst
  have hder : ∀ P : K₁[X], (P′).natDegree ≤ P.natDegree := fun P ↦ by
    rw [hD₂]; exact natDegree_implicitDeriv_C_mul_X_le _ P
  have hXD₁ : ¬X ∣ GPoly.toPoly 𝓜₁ (GPoly.splitX (ops₁g R) D).2 := GPoly.not_X_dvd_splitX 𝓜₁ D hD0
  obtain ⟨hsp, hDm, hP₀, hRm⟩ := rdeELData_spec ι h0 hD Hn Hd hD₂ G k z A D
  simp only [rdeEL]
  have hsp2 : (rdeELData Hn Hd G k z A D).2.1 = (GPoly.splitX (ops₁g R) D).2 := rfl
  rw [hsp2] at hsp hDm hP₀ hRm
  generalize rdeELData Hn Hd G k z A D = d at hsp hDm hP₀ hRm ⊢
  obtain ⟨σ, D₁', Dm, P₀, Rm⟩ := d
  simp only at hsp hDm hP₀ hRm ⊢
  set D₁ := GPoly.toPoly 𝓜₁ (GPoly.splitX (ops₁g R) D).2 with hD₁def
  have hD₁0 : D₁ ≠ 0 := fun h0' ↦ hXD₁ (h0' ▸ dvd_zero X)
  set Gp := GPoly.toPoly 𝓜₁ G with hGp
  have hzK : (z : K₁) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hzG : ¬X ∣ (z : K₁[X]) * Gp := by
    rw [show ((z : K₁[X])) = C (z : K₁) from (map_intCast (C : K₁ →+* K₁[X]) z).symm]
    intro hd
    exact hGX ((dvd_C_mul hzK).mp hd)
  have hzGdeg : ((z : K₁[X]) * Gp).natDegree = Gp.natDegree := by
    rw [show ((z : K₁[X])) = C (z : K₁) from (map_intCast (C : K₁ →+* K₁[X]) z).symm, natDegree_C_mul hzK]
  -- the solution is `Y / (t₁^σ D₁)`
  obtain ⟨Y, -, hYeq⟩ := rde_denominator_laurent (K := K₂) (ηh ι Hn Hd) hD₂ hnorm
    ((z : K₁[X]) * Gp) k hk hzG (GPoly.toPoly 𝓜₁ A) D₁ hXD₁ σ y (by
      have h' := hy
      rw [hsp, map_mul, map_pow] at h'
      rw [map_mul, map_intCast]
      linear_combination h')
  -- the degree of `P₀`
  have hGp0 : Gp ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hGdeg; omega
  have hzGp0 : (z : K₁[X]) * Gp ≠ 0 := by
    rw [show ((z : K₁[X])) = C (z : K₁) from (map_intCast (C : K₁ →+* K₁[X]) z).symm]
    exact mul_ne_zero (C_ne_zero.mpr hzK) hGp0
  have hlow : (X ^ k * (C ((σ : K₁) * ηh ι Hn Hd) * D₁ + D₁′)).natDegree ≤ k + D₁.natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have : (C ((σ : K₁) * ηh ι Hn Hd) * D₁ + D₁′).natDegree ≤ D₁.natDegree :=
      (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_le _ _) (hder D₁))
    omega
  have hP₀deg : (GPoly.toPoly 𝓜₁ P₀).natDegree = Gp.natDegree + D₁.natDegree := by
    rw [hP₀, natDegree_sub_eq_left_of_natDegree_lt]
    · rw [natDegree_mul hzGp0 hD₁0, hzGdeg]
    · rw [natDegree_mul hzGp0 hD₁0, hzGdeg]; omega
  have hP₀0 : GPoly.toPoly 𝓜₁ P₀ ≠ 0 := by
    intro h
    rw [hP₀, sub_eq_zero] at h
    have := congrArg natDegree h
    rw [natDegree_mul hzGp0 hD₁0, hzGdeg] at this
    have := hlow
    omega
  have htP : GPoly.trim (ops₁g R) P₀ ≠ [] := fun h ↦ hP₀0 ((GPoly.trim_eq_nil_iff 𝓜₁ P₀).mp h)
  rw [if_neg htP]
  rw [if_pos (GPoly.rdeNCLoop_complete 𝓜₁ (hexpW Hn Hd) Dm P₀ hDW htP (fun Z hZ0 ↦ by
      rw [hDm, hP₀deg]
      calc (X ^ k * D₁ * Z′).natDegree ≤ (X ^ k * D₁).natDegree + (Z′).natDegree := natDegree_mul_le
        _ ≤ k + D₁.natDegree + Z.natDegree := by
          have := hder Z
          have : (X ^ k * D₁).natDegree ≤ k + D₁.natDegree := by
            refine natDegree_mul_le.trans ?_; rw [natDegree_X_pow]
          omega
        _ < Gp.natDegree + D₁.natDegree + Z.natDegree := by omega) Rm Y (by
      rw [hDm, hP₀, hRm]
      linear_combination hYeq))]
  rfl

end Tower
