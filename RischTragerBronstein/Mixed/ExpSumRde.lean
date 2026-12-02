import RischTragerBronstein.Mixed.ExpSumBaseLog
import RischTragerBronstein.Mixed.ExpSumParam

/-!
# The Risch equation of a term over the bases `C(x)(eˣ)` and `C(x)(log x)`

The splitting theorems over the bases are kept in their Risch form (as
`exists_rde_of_sum_poly` over `C(x)`), and two necessary conditions for
`y′ + χ y = a`, `y ∈ C(x)(v)`, are proved for an arbitrary field of constants.

* `Differential.XB.hsum`: `∑ cₖ vᵏ` for a list of coefficients;
* **`Differential.rde_window_exp`**: `t` exponential and transcendental over `F`
  (`t′ = η t`), `G ∈ F[t]` with `e′ + (G₀ + r η) e ≠ 0` for `e ≠ 0` in `F` and `r ∈ ℤ`: if
  `y′ + G(t) y = B(t)` has a solution `y ∈ F(t)` and the degrees of the monomials of `B` lie in
  a window of width `< deg G`, then `B = 0`. (`y = Y/tᴺ` is a Laurent polynomial — the normal
  primes by `rde_regularAt_of_normal`; the highest and the lowest terms of
  `Y′ − Nη Y + G Y = B tᴺ` are `deg G` apart or more.)
* **`Differential.XB.rde_window_expBase`**: the same in `C(x)(v)`, `v = exp p(x)`, with lists;
* **`Differential.XB.rde_top_logBase`**: `v = log(x − a)`, `μ ≠ 0` a polynomial in `x`: if
  `y′ + μ y = ∑_{k ≤ n} cₖ vᵏ`, `cₖ ∈ C(x)`, has a solution `y ∈ C(x)(v)`, then
  `z′ + μ z = cₙ` has a solution `z ∈ C(x)` (the leading coefficients of `y = P(v)/D(v)`);
* **`Differential.XB.exists_rde_of_sum_expBase`**, **`exists_rde_of_sum_logBase`**: the
  splitting theorems of `ExpSumBaseExp.lean`, `ExpSumBaseLog.lean`, the Risch equation of a term
  kept.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

section Window

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]

set_option maxHeartbeats 3200000 in
-- the Laurent polynomial, then its highest and lowest terms
/-- **A right-hand side in a window narrower than the degree of the coefficient.** -/
theorem rde_window_exp (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    (hconst : ∀ x ∈ F⟮t⟯, x′ = 0 → x ∈ Set.range (algebraMap F E)) (G : F[X])
    (hg : ∀ r : ℤ, ∀ e : F, e ≠ 0 → e′ + (G.coeff 0 + (r : F) * η) * e ≠ 0)
    (y : E) (hy : y ∈ F⟮t⟯) (B : F[X]) (h : y′ + aeval t G * y = aeval t B)
    (hwin : ∀ k k' : ℕ, B.coeff k ≠ 0 → B.coeff k' ≠ 0 → k' < k + G.natDegree) : B = 0 := by
  classical
  have hw : t′ = aeval t (C η * X) := by rw [map_mul, aeval_C, aeval_X, ht]
  let _ := algebraAdjoinSimple (F := F) t
  let _ : Differential F[X] := polynomialOfDeriv (C η * X)
  let _ : Differential F⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
  have hFR : IsFractionRing F[X] F⟮t⟯ := isFractionRing_adjoin_simple t htr
  have hDA : DifferentialAlgebra F[X] F⟮t⟯ := differentialAlgebra_adjoin_simple t _ hw
  have hinjt : Function.Injective (aeval t : F[X] →ₐ[F] E) := transcendental_iff_injective.mp htr
  have hinjφ : Function.Injective (algebraMap F[X] F⟮t⟯) := IsFractionRing.injective _ _
  -- no new constants, at the level of polynomials
  have hconstE : ∀ (P : F[X]) (n : ℕ), P′ * X ^ n = P * (X ^ n)′ → ∃ e : F, P = C e * X ^ n := by
    intro P n hP
    have hXn : algebraMap F[X] F⟮t⟯ (X ^ n) ≠ 0 :=
      (map_ne_zero_iff _ hinjφ).mpr (pow_ne_zero _ X_ne_zero)
    have h0 : (algebraMap F[X] F⟮t⟯ P / algebraMap F[X] F⟮t⟯ (X ^ n))′ = 0 := by
      rw [Derivation.leibniz_div, deriv_algebraMap, deriv_algebraMap]
      simp only [smul_eq_mul, ← map_mul, ← map_sub]
      rw [show X ^ n * P′ - P * (X ^ n)′ = 0 by rw [← hP]; ring, map_zero, mul_zero]
    have h1 : ((algebraMap F[X] F⟮t⟯ P / algebraMap F[X] F⟮t⟯ (X ^ n) : F⟮t⟯) : E)′ = 0 := by
      exact congrArg Subtype.val h0
    obtain ⟨e, he⟩ := hconst _ (algebraMap F[X] F⟮t⟯ P / algebraMap F[X] F⟮t⟯ (X ^ n)).2 h1
    refine ⟨e, hinjt ?_⟩
    have hXnE : aeval t (X ^ n : F[X]) ≠ 0 := by
      rw [← algebraMap_adjoinSimple]
      exact fun h' ↦ hXn (Subtype.ext h')
    rw [map_mul, aeval_C, he, IntermediateField.coe_div, algebraMap_adjoinSimple,
      algebraMap_adjoinSimple]
    field_simp
  have hD : ∀ P : F[X], P′ = implicitDeriv (C η * X) P := fun _ ↦ rfl
  have hnorm : ∀ p : F[X], p.Monic → Irreducible p → p ≠ X → ¬p ∣ p′ := fun p hm hp hX ↦
    not_dvd_deriv_of_monic_ne_X η hconstE hm hp hX
  -- the equation in `F⟮t⟯`
  obtain ⟨y', hy'⟩ : ∃ y' : F⟮t⟯, (y' : E) = y := ⟨⟨y, hy⟩, rfl⟩
  have h' : y'′ + algebraMap F[X] F⟮t⟯ G * y' =
      algebraMap F[X] F⟮t⟯ B / algebraMap F[X] F⟮t⟯ 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv_of_derivClosed,
      IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple,
      algebraMap_adjoinSimple, map_one, div_one, hy']
    exact h
  have hX0 : algebraMap F[X] F⟮t⟯ X ≠ 0 := (map_ne_zero_iff _ hinjφ).mpr X_ne_zero
  -- a polynomial after multiplication by a power of `X`
  obtain ⟨N, Y, hY⟩ : ∃ (N : ℕ) (Y : F[X]),
      y' * algebraMap F[X] F⟮t⟯ X ^ N = algebraMap F[X] F⟮t⟯ Y := by
    by_cases hy0 : y' = 0
    · exact ⟨0, 0, by rw [hy0, zero_mul, map_zero]⟩
    obtain ⟨n, u, hu, hyu⟩ := exists_zpow_mul_isUnitAt (K := F⟮t⟯) (prime_X (R := F)) hy0
    refine ⟨(-n).toNat, ?_⟩
    refine exists_polynomial_of_regularAt _ fun p hm hp ↦ ?_
    by_cases hpX : p = X
    · subst hpX
      obtain ⟨i, hi⟩ : ∃ i : ℕ, n + ((-n).toNat : ℤ) = i := ⟨(n + (-n).toNat).toNat, by omega⟩
      have e1 : y' * algebraMap F[X] F⟮t⟯ X ^ (-n).toNat =
          algebraMap F[X] F⟮t⟯ X ^ i * u := by
        rw [hyu, ← zpow_natCast, ← zpow_natCast, mul_right_comm, ← zpow_add₀ hX0, hi]
      rw [e1]
      exact mul_mem (pow_mem (algebraMap_mem_regularAt _ X) i) (hu.mem_regularAt _)
    · have hreg := rde_regularAt_of_normal p hp (hnorm p hm hp hpX) (algebraMap F[X] F⟮t⟯ G)
        (algebraMap_mem_regularAt hp.prime _) B 1 one_ne_zero y' h'
      rw [map_one, mul_one] at hreg
      exact mul_mem hreg (pow_mem (algebraMap_mem_regularAt hp.prime X) _)
  have hXN0 : algebraMap F[X] F⟮t⟯ X ^ N ≠ 0 := pow_ne_zero _ hX0
  have hyY : y' = algebraMap F[X] F⟮t⟯ Y / algebraMap F[X] F⟮t⟯ X ^ N := by
    rw [← hY]
    field_simp
  have hXN : (algebraMap F[X] F⟮t⟯ X ^ N)′ =
      algebraMap F[X] F⟮t⟯ (C ((N : F) * η)) * algebraMap F[X] F⟮t⟯ X ^ N := by
    rw [← map_pow, deriv_algebraMap, hD, deriv_X_pow, map_mul, map_pow]
  have hW : Y′ - C ((N : F) * η) * Y + G * Y = B * X ^ N := by
    apply hinjφ
    simp only [map_add, map_sub, map_mul, map_pow, ← deriv_algebraMap]
    rw [hyY, Derivation.leibniz_div, hXN, map_one, div_one] at h'
    simp only [smul_eq_mul] at h'
    field_simp at h'
    simp only [map_mul] at h'
    linear_combination h'
  by_cases hY0 : Y = 0
  · have h0 : B * X ^ N = 0 := by
      rw [← hW, hY0]
      simp
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ X_ne_zero)
  by_contra hB
  have hog : Y.natTrailingDegree ≤ Y.natDegree := natTrailingDegree_le_natDegree Y
  have hYo : Y.coeff Y.natTrailingDegree ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hY0
  have hGY : (G * Y).coeff Y.natTrailingDegree = G.coeff 0 * Y.coeff Y.natTrailingDegree := by
    rw [coeff_mul, Finset.sum_eq_single (0, Y.natTrailingDegree)]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      simp only at hij
      have hj : j < Y.natTrailingDegree := by
        rcases Nat.lt_or_ge j Y.natTrailingDegree with h1 | h1
        · exact h1
        · exfalso
          apply hne
          have h2 : i = 0 := by omega
          have h3 : j = Y.natTrailingDegree := by omega
          rw [h2, h3]
      simp only
      rw [coeff_eq_zero_of_lt_natTrailingDegree hj, mul_zero]
    · intro h1
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)) h1
  have hWo : (Y′ - C ((N : F) * η) * Y + G * Y).coeff Y.natTrailingDegree =
      (Y.coeff Y.natTrailingDegree)′ +
        (G.coeff 0 + (((Y.natTrailingDegree : ℤ) - (N : ℤ) : ℤ) : F) * η) *
          Y.coeff Y.natTrailingDegree := by
    rw [coeff_add, coeff_sub, coeff_C_mul, hGY, hD, coeff_implicitDeriv_C_mul_X]
    push_cast
    ring
  have hWo0 : (Y′ - C ((N : F) * η) * Y + G * Y).coeff Y.natTrailingDegree ≠ 0 := by
    rw [hWo]
    exact hg _ _ hYo
  rw [hW, coeff_mul_X_pow'] at hWo0
  split_ifs at hWo0 with hNo
  · by_cases hd : G.natDegree = 0
    · have h1 := hwin _ _ hWo0 hWo0
      omega
    · have hG0 : G ≠ 0 := fun h0 ↦ hd (by rw [h0, natDegree_zero])
      have hWg : (Y′ - C ((N : F) * η) * Y + G * Y).coeff (G.natDegree + Y.natDegree) =
          G.leadingCoeff * Y.leadingCoeff := by
        have hlt : Y.natDegree < G.natDegree + Y.natDegree := by omega
        rw [coeff_add, coeff_sub, coeff_C_mul, hD, coeff_implicitDeriv_C_mul_X,
          coeff_eq_zero_of_natDegree_lt hlt, coeff_mul_degree_add_degree]
        simp
      have hWg0 : (Y′ - C ((N : F) * η) * Y + G * Y).coeff (G.natDegree + Y.natDegree) ≠ 0 := by
        rw [hWg]
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr hG0) (leadingCoeff_ne_zero.mpr hY0)
      rw [hW, coeff_mul_X_pow'] at hWg0
      split_ifs at hWg0 with hNg
      · have h1 := hwin _ _ hWo0 hWg0
        omega
      · exact hWg0 rfl
  · exact hWo0 rfl

end Window

namespace XB

open XP

section Base

variable {E : Type*} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

/-- `∑ cₖ vᵏ`. -/
def hsum (v : E) : List E → E
  | [] => 0
  | c :: l => c + v * hsum v l

lemma exists_poly_of_list (M : IntermediateField (constants E) E) (v : E) :
    ∀ cs : List E, (∀ c ∈ cs, c ∈ M) →
      ∃ A : M[X], aeval v A = hsum v cs ∧ ∀ k : ℕ, ((A.coeff k : M) : E) = cs.getD k 0
  | [], _ => ⟨0, by simp [hsum], fun k ↦ by simp⟩
  | c :: l, h => by
    obtain ⟨A, hA, hk⟩ := exists_poly_of_list M v l fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')
    refine ⟨C ⟨c, h c (List.mem_cons_self ..)⟩ + X * A, ?_, fun k ↦ ?_⟩
    · rw [map_add, map_mul, aeval_C, aeval_X, hA]
      rfl
    · cases k with
      | zero => simp
      | succ k => simp [hk k]

variable (x : E)

set_option maxHeartbeats 3200000 in
-- the fraction field of `C(x)[X]` inside `E`
/-- **A window narrower than the degree of the character, over `C(x)(v)`, `v = exp p(x)`.**
`χ = ∑ qₖ vᵏ` with `qₖ` polynomials in `x`, `q_d ≠ 0`, `q₀ + r lv ≠ 0` for every integer `r`;
`y′ + χ y = ∑ cₖ vᵏ` with `cₖ ∈ C(x)` and `y ∈ C(x)(v)`: if two nonzero `cₖ` are always less
than `d` apart, all the `cₖ` vanish. -/
theorem rde_window_expBase (hx : x′ = 1) (v lv : E) (hv0 : v ≠ 0) (hv : v′ = lv * v)
    (hl : lv ∈ PX x) (hl0 : lv ≠ 0) (qs : List E) (hqs : ∀ q ∈ qs, q ∈ PX x) (d : ℕ)
    (hqd : qs.getD d 0 ≠ 0) (hg : ∀ r : ℤ, qs.getD 0 0 + (r : E) * lv ≠ 0)
    (y : E) (hy : y ∈ Fl x [v]) (cs : List E) (hcs : ∀ c ∈ cs, c ∈ Fl x [])
    (h : y′ + hsum v qs * y = hsum v cs)
    (hwin : ∀ k k' : ℕ, cs.getD k 0 ≠ 0 → cs.getD k' 0 ≠ 0 → k' < k + d) :
    ∀ k : ℕ, cs.getD k 0 = 0 := by
  classical
  have hcl : DerivClosed (Fl x []) := derivClosed_Fl' x [] (fun _ h ↦ by cases h) hx
  have htr0 := transcendental_expBase x hx v lv hv0 hv hl hl0
  have hq0 : qs.getD 0 0 ∈ PX x := by
    cases qs with
    | nil => exact zero_mem _
    | cons q l => exact hqs q (List.mem_cons_self ..)
  have hbase : ∀ (r : ℤ) (e : E), e ∈ Fl x [] →
      e′ + (qs.getD 0 0 + (r : E) * lv) * e = 0 → e = 0 := fun r e he h0 ↦
    hom_base' x hx (-(qs.getD 0 0 + (r : E) * lv))
      (neg_mem (add_mem hq0 (mul_mem (intCast_mem _ r) hl))) (neg_ne_zero.mpr (hg r)) e he
      (by linear_combination h0)
  have hconstM : ∀ z : E, z′ = 0 → z ∈ Fl x [] := fun z hz ↦ const_mem_Fl x [] hz
  have hlM : lv ∈ Fl x [] := PX_le_Fl x [] hl
  have hqsM : ∀ q ∈ qs, q ∈ Fl x [] := fun q hq ↦ PX_le_Fl x [] (hqs q hq)
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField (constants E) E, M = Fl x [] := ⟨_, rfl⟩
  rw [← hMdef] at hcl htr0 hbase hconstM hlM hqsM hcs
  let _ : Differential M := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
  have _ : CharZero M := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
  obtain ⟨η, hηdef⟩ : ∃ η : M, (η : E) = lv := ⟨⟨lv, hlM⟩, rfl⟩
  obtain ⟨G, hG, hGk⟩ := exists_poly_of_list M v qs hqsM
  obtain ⟨B, hB, hBk⟩ := exists_poly_of_list M v cs hcs
  have hy' : y ∈ (M⟮v⟯ : IntermediateField M E) := by
    have h1 : y ∈ Fl x [] ⊔ (constants E)⟮v⟯ := hy
    rw [← hMdef, ← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
    exact h1
  have hcoe0 : ∀ m : M, (m : E) = 0 → m = 0 := fun m hm ↦ Subtype.ext hm
  have hB0 : B = 0 := rde_window_exp v htr0 η
    (by
      change v′ = (η : E) * v
      rw [hηdef, hv])
    (fun z _ hz ↦ ⟨⟨z, hconstM z hz⟩, rfl⟩) G
    (fun r e he h0 ↦ he (hcoe0 e (hbase r e e.2 (by
      have h1 := congrArg (algebraMap M E) h0
      simp only [map_add, map_mul, map_intCast, map_zero, ← deriv_algebraMap] at h1
      change (e : E)′ + (((G.coeff 0 : M) : E) + (r : E) * (η : E)) * (e : E) = 0 at h1
      rw [hGk, hηdef] at h1
      exact h1)))) y hy' B (by rw [hG, hB]; exact h)
    (fun k k' hk hk' ↦ by
      have h1 : cs.getD k 0 ≠ 0 := by
        rw [← hBk]
        exact fun h0 ↦ hk (hcoe0 _ h0)
      have h2 : cs.getD k' 0 ≠ 0 := by
        rw [← hBk]
        exact fun h0 ↦ hk' (hcoe0 _ h0)
      have h3 := hwin k k' h1 h2
      have h4 : d ≤ G.natDegree := le_natDegree_of_ne_zero fun h0 ↦ hqd (by
        rw [← hGk, h0]
        rfl)
      omega)
  intro k
  rw [← hBk, hB0]
  simp

set_option maxHeartbeats 3200000 in
-- the leading coefficients of `y = P(v)/D(v)`
/-- **The top coefficient over `C(x)(v)`, `v = log(x − a)`.** -/
theorem rde_top_logBase (hx : x′ = 1) (v a : E) (ha : a′ = 0) (hv : v′ * (x - a) = 1)
    (μ : E) (hμ : μ ∈ PX x) (hμ0 : μ ≠ 0) (y : E) (hy : y ∈ Fl x [v]) (cs : List E)
    (hcs : ∀ c ∈ cs, c ∈ Fl x []) (n : ℕ) (hn : cs.length ≤ n + 1)
    (h : y′ + μ * y = hsum v cs) : ∃ z ∈ Fl x [], z′ + μ * z = cs.getD n 0 := by
  classical
  have hxa : x - a ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hv
    exact zero_ne_one hv
  have hcl : DerivClosed (Fl x []) := derivClosed_Fl' x [] (fun _ h ↦ by cases h) hx
  have htr0 := transcendental_logBase x hx v a ha hv
  have hη0 : (x - a)⁻¹ ∈ Fl x [] := inv_mem (sub_mem (x_mem_Fl x []) (const_mem_Fl x [] ha))
  have hμ1 : μ ∈ Fl x [] := PX_le_Fl x [] hμ
  have hbase : ∀ z ∈ Fl x [], z′ + μ * z = 0 → z = 0 := fun z hz hzd ↦
    hom_base' x hx (-μ) (neg_mem hμ) (neg_ne_zero.mpr hμ0) z hz (by linear_combination hzd)
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField (constants E) E, M = Fl x [] := ⟨_, rfl⟩
  rw [← hMdef] at hcl htr0 hη0 hμ1 hbase hcs ⊢
  let _ : Differential M := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
  have hinj : Function.Injective (aeval v : M[X] →ₐ[M] E) := transcendental_iff_injective.mp htr0
  obtain ⟨η, hηdef⟩ : ∃ η : M, (η : E) = (x - a)⁻¹ := ⟨⟨_, hη0⟩, rfl⟩
  obtain ⟨μM, hμM⟩ : ∃ μM : M, (μM : E) = μ := ⟨⟨_, hμ1⟩, rfl⟩
  obtain ⟨A, hA, hAk⟩ := exists_poly_of_list M v cs hcs
  have hcoe0 : ∀ m : M, (m : E) = 0 → m = 0 := fun m hm ↦ Subtype.ext hm
  have hAdeg : A.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hcoe0 _ (by
    rw [hAk, List.getD_eq_default _ _ (by omega)])
  have hw : v′ = aeval v (C η) := by
    rw [aeval_C]
    change v′ = (η : E)
    rw [hηdef]
    exact eq_inv_of_mul_eq_one_left hv
  -- the case `y = 0`
  have hzero : y = 0 → ∃ z ∈ M, z′ + μ * z = cs.getD n 0 := fun hy0 ↦ by
    rw [hy0, map_zero, mul_zero, add_zero, ← hA] at h
    have hA0 : A = 0 := hinj (by rw [← h, map_zero])
    refine ⟨0, zero_mem _, ?_⟩
    rw [← hAk, hA0]
    simp
  -- `y = P(v)/D(v)`
  have he' : y ∈ (M⟮v⟯ : IntermediateField M E) := by
    have h1 : y ∈ Fl x [] ⊔ (constants E)⟮v⟯ := hy
    rw [← hMdef, ← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
    exact h1
  obtain ⟨P, D, hPD⟩ := (mem_adjoin_simple_iff M y).mp he'
  by_cases hD0 : aeval v D = 0
  · exact hzero (by rw [hPD, hD0, div_zero])
  by_cases hP0 : P = 0
  · exact hzero (by rw [hPD, hP0, map_zero, zero_div])
  have hDne : D ≠ 0 := fun h0 ↦ hD0 (by rw [h0, map_zero])
  have hdP := deriv_aeval_eq_implicitDeriv v (C η) hw P
  have hdD := deriv_aeval_eq_implicitDeriv v (C η) hw D
  have hpoly : D * implicitDeriv (C η) P - P * implicitDeriv (C η) D + C μM * (P * D) =
      A * (D * D) := by
    apply hinj
    simp only [map_add, map_sub, map_mul, aeval_C]
    rw [← hdP, ← hdD, hA]
    change _ + (μM : E) * _ = _
    rw [hμM]
    rw [hPD, Derivation.leibniz_div] at h
    simp only [smul_eq_mul] at h
    field_simp at h
    linear_combination h
  have hdegI : ∀ Y : M[X], (implicitDeriv (C η) Y).natDegree ≤ Y.natDegree := fun Y ↦ by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt hk,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_lt hk), map_zero, zero_mul, mul_zero,
      add_zero]
  have htop : ∀ Y : M[X], (implicitDeriv (C η) Y).coeff Y.natDegree = (Y.leadingCoeff)′ :=
    fun Y ↦ by
      rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul,
        mul_zero, add_zero, coeff_natDegree]
  have hc1 : (D * implicitDeriv (C η) P).coeff (D.natDegree + P.natDegree) =
      D.leadingCoeff * (P.leadingCoeff)′ := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdegI P), htop, coeff_natDegree]
  have hc2 : (P * implicitDeriv (C η) D).coeff (P.natDegree + D.natDegree) =
      P.leadingCoeff * (D.leadingCoeff)′ := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdegI D), htop, coeff_natDegree]
  have hc3 : (C μM * (P * D)).coeff (P.natDegree + D.natDegree) =
      μM * (P.leadingCoeff * D.leadingCoeff) := by
    rw [coeff_C_mul, coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl, coeff_natDegree,
      coeff_natDegree]
  have hlP : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hlD : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hDne
  obtain ⟨z, hzdef⟩ : ∃ z : M, z = P.leadingCoeff / D.leadingCoeff := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := by
    rw [hzdef]
    exact div_ne_zero hlP hlD
  have hcz : D.leadingCoeff * (P.leadingCoeff)′ - P.leadingCoeff * (D.leadingCoeff)′ +
      μM * (P.leadingCoeff * D.leadingCoeff) =
      (z′ + μM * z) * (D.leadingCoeff * D.leadingCoeff) := by
    rw [hzdef, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hzE : ∀ w : M, z′ + μM * z = w → (z : E)′ + μ * (z : E) = (w : E) := fun w hw' ↦ by
    have h1 := congrArg Subtype.val hw'
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv_of_derivClosed, hμM] at h1
    exact h1
  have hzne : z′ + μM * z ≠ 0 := fun h0 ↦ hz0 (hcoe0 z (hbase z z.2 (by
    have := hzE 0 h0
    simpa using this)))
  have hL : (D * implicitDeriv (C η) P - P * implicitDeriv (C η) D + C μM * (P * D)).coeff
      (P.natDegree + D.natDegree) = (z′ + μM * z) * (D.leadingCoeff * D.leadingCoeff) := by
    rw [coeff_add, coeff_sub, hc2, hc3, add_comm P.natDegree D.natDegree, hc1, hcz]
  have hLne : (A * (D * D)).coeff (P.natDegree + D.natDegree) ≠ 0 := by
    rw [← hpoly, hL]
    exact mul_ne_zero hzne (mul_ne_zero hlD hlD)
  have hLdeg : (A * (D * D)).natDegree ≤ P.natDegree + D.natDegree := by
    rw [← hpoly]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · refine natDegree_mul_le.trans ?_
      have := hdegI P
      omega
    · refine natDegree_mul_le.trans ?_
      have := hdegI D
      omega
    · exact (natDegree_C_mul_le _ _).trans natDegree_mul_le
  have hA0 : A ≠ 0 := fun h0 ↦ hLne (by rw [h0, zero_mul, coeff_zero])
  have hdeq : A.natDegree + (D.natDegree + D.natDegree) = P.natDegree + D.natDegree := by
    have h1 : (A * (D * D)).natDegree = A.natDegree + (D.natDegree + D.natDegree) := by
      rw [natDegree_mul hA0 (mul_ne_zero hDne hDne), natDegree_mul hDne hDne]
    have h2 := le_natDegree_of_ne_zero hLne
    omega
  have hR : (A * (D * D)).coeff (P.natDegree + D.natDegree) =
      A.leadingCoeff * (D.leadingCoeff * D.leadingCoeff) := by
    rw [← hdeq, coeff_mul_add_eq_of_natDegree_le le_rfl natDegree_mul_le,
      coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl, coeff_natDegree, coeff_natDegree]
  have hzA : z′ + μM * z = A.leadingCoeff := by
    have h1 : (z′ + μM * z) * (D.leadingCoeff * D.leadingCoeff) =
        A.leadingCoeff * (D.leadingCoeff * D.leadingCoeff) := by
      rw [← hL, hpoly, hR]
    exact mul_right_cancel₀ (mul_ne_zero hlD hlD) h1
  by_cases hAn : A.natDegree = n
  · refine ⟨z, z.2, ?_⟩
    rw [hzE _ hzA, ← hAk, ← hAn]
    rfl
  · refine ⟨0, zero_mem _, ?_⟩
    have h1 : A.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [← hAk, h1]
    simp

end Base

/-! ### The splitting theorems, the Risch equation kept -/

section Main

variable {L : Type} [Field L] [Differential L] [CharZero L]

attribute [local instance] constDiff constDA constCharZero

set_option maxHeartbeats 3200000 in
-- the strong Liouville theorem, then the splitting over the base `C(x)(v)`
/-- **Sums of exponentials over `C(x)(v)`, `v = exp p(x)`: the Risch equation of a term.** -/
theorem exists_rde_of_sum_expBase (x : L) (hx : x′ = 1) (v lv : L)
    (hv0 : v ≠ 0) (hv : v′ = lv * v) (hl : lv ∈ PX x) (hl0 : lv ≠ 0)
    (hlp : ∃ p ∈ PX x, p′ = lv) (gs : List (L × L))
    (hgs : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 ∧ g.2 ∈ PXV x v ∧ ∃ p ∈ RXV x v, p′ = g.2)
    (hspan : ∀ (c : List ℤ) (n : ℤ), lin gs c = n * lv → n = 0)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : L | c′ = 0}))
    (terms : List (List ℤ × L)) (hterms : ∀ p ∈ terms, p.2 ∈ RXV x v)
    (hnd : (terms.map fun p ↦ lin gs p.1).Nodup) (w : List ℤ × L) (hw : w ∈ terms)
    (hw0 : lin gs w.1 ≠ 0)
    (h : HasElementaryIntegral ((terms.map (termVal' gs)).sum)) :
    ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : CharZero E) (ψ : L →+* E),
      (∀ a : L, (ψ a)′ = ψ a′) ∧
        ∃ y ∈ Fl (ψ x) [ψ v], y′ + ψ (lin gs w.1) * y = ψ w.2 := by
  classical
  obtain ⟨E, _, _, _, _, hE, G, hG⟩ := h
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  set ψ := algebraMap L E with hψ
  have hψd : ∀ a : L, (ψ a)′ = ψ a′ := fun a ↦ deriv_algebraMap a
  have hψc : ∀ a : L, a′ = 0 → (ψ a)′ = 0 := fun a ha ↦ by rw [hψd, ha, map_zero]
  set mp : L × L → E × E := fun g ↦ (ψ g.1, ψ g.2) with hmp
  set mt : List ℤ × L → List ℤ × E := fun p ↦ (p.1, ψ p.2) with hmt
  set xE := ψ x with hxEd
  set vE := ψ v with hvEd
  have hxE : xE′ = 1 := by rw [hψd, hx, map_one]
  have hvE0 : vE ≠ 0 := (map_ne_zero_iff _ ψ.injective).mpr hv0
  have hvE : vE′ = ψ lv * vE := by rw [hψd, hv, map_mul]
  have hlE : ψ lv ∈ PX xE := PX_map ψ hψd x hl
  have hlE0 : ψ lv ≠ 0 := (map_ne_zero_iff _ ψ.injective).mpr hl0
  have hlpE : ∃ p ∈ PX xE, p′ = ψ lv := by
    obtain ⟨p, hp, hp'⟩ := hlp
    exact ⟨ψ p, PX_map ψ hψd x hp, by rw [hψd, hp']⟩
  have hvalt : ∀ p : List ℤ × L, ψ (termVal' gs p) = termVal' (gs.map mp) (mt p) := fun p ↦ by
    simp only [termVal', hmt, hmp, map_mul, mono_map]
  have hval : ψ ((terms.map (termVal' gs)).sum) =
      ((terms.map mt).map (termVal' (gs.map mp))).sum := by
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ ↦ hvalt p
  have hlinE : ∀ c : List ℤ, lin (gs.map mp) c = ψ (lin gs c) := fun c ↦ lin_map ψ gs c
  -- the base
  obtain ⟨A, hAdef⟩ : ∃ A : AddSubgroup E, A = (Vsp (gs.map mp)).toAddSubgroup := ⟨_, rfl⟩
  have hAmem : ∀ μ ∈ A, ∃ c : List ℤ, μ = ψ (lin gs c) := by
    intro μ hμ
    rw [hAdef] at hμ
    obtain ⟨c, -, hc⟩ := exists_lin_of_mem_Vsp (gs.map mp) (y := μ) hμ
    exact ⟨c, by rw [← hc, hlinE]⟩
  have hgsV : ∀ g ∈ gs, g.2 ∈ PXV x v := fun g hg ↦ (hgs g hg).2.2.1
  have hgenE : GenP xE [(vE, ψ lv)] := fun g hg ↦ by
    rw [List.mem_singleton.mp hg]
    exact ⟨hvE0, hvE, hlE, hlpE⟩
  have hB : BaseOK xE [vE] A :=
    { closed := derivClosed_Fl' xE [(vE, ψ lv)] hgenE hxE
      sub := fun μ hμ ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact PXV_le_Fl xE vE (PXV_map ψ hψd x v (lin_mem_PXV x v gs hgsV c))
      hom := fun μ hμ hμ0 e he heq ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        refine hom_expBase xE hxE vE (ψ lv) hvE0 hvE hlE hlE0 hlpE _
          (PXV_map ψ hψd x v (lin_mem_PXV x v gs hgsV c)) (fun n hn ↦ ?_) e he heq
        have h1 : ψ (lin gs c) = ψ ((n : L) * lv) := by rw [hn, map_mul, map_intCast]
        have h2 := hspan c n (ψ.injective h1)
        rw [h2] at hn
        exact hμ0 (by rw [hn]; simp) }
  have hRXV : ∀ a : L, a ∈ RXV x v → ψ a ∈ Fl xE [vE] := by
    intro a ha
    have hle : RXV x v ≤ (Fl xE [vE]).toSubfield.comap ψ := by
      rw [RXV, Subfield.closure_le]
      rintro z (rfl | rfl | hz)
      · change xE ∈ Fl xE [vE]
        exact x_mem_Fl xE _
      · change vE ∈ Fl xE [vE]
        exact mem_Fl_of_mem xE [vE] (List.mem_singleton_self _)
      · change ψ z ∈ Fl xE [vE]
        exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hgsE : GenB xE [vE] A (gs.map mp) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨h1, h2, -, p, hp, hp'⟩ := hgs g' hg'
    refine ⟨(map_ne_zero_iff _ ψ.injective).mpr h1, ?_, ?_, ψ p, hRXV p hp, ?_⟩
    · simp only [hmp]
      rw [hψd, h2, map_mul]
    · rw [hAdef]
      exact Submodule.subset_span (List.mem_map_of_mem (List.mem_map_of_mem hg'))
    · simp only [hmp]
      rw [hψd, hp']
  -- `L` lands in the tower
  set Ftop := Fl xE ((gs.map mp).map Prod.fst ++ [vE]) with hFtop
  have hLin : ∀ a : L, ψ a ∈ Ftop := by
    intro a
    have ha := gen a
    have hle : Subfield.closure (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪
        {c : L | c′ = 0}) ≤ Ftop.toSubfield.comap ψ := by
      rw [Subfield.closure_le]
      rintro z (hz | hz)
      · rcases hz with rfl | rfl | hz
        · change xE ∈ Ftop
          exact x_mem_Fl xE _
        · change vE ∈ Ftop
          exact mem_Fl_of_mem xE _ (List.mem_append_right _ (List.mem_singleton_self _))
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
          change ψ g.1 ∈ Ftop
          exact mem_Fl_of_mem xE _ (List.mem_append_left _
            (List.mem_map.mpr ⟨mp g, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩))
      · change ψ z ∈ Ftop
        exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hcf : ∀ z ∈ Differential.constField L E, z ∈ Ftop := by
    let N : IntermediateField L E := { Ftop.toSubfield with algebraMap_mem' := hLin }
    have : Differential.constField L E ≤ N :=
      adjoin_le_iff.mpr fun z hz ↦ const_mem_Fl xE _ hz
    exact fun z hz ↦ this hz
  have htermsE : ∀ p ∈ terms.map mt, p.2 ∈ Fl xE [vE] := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hRXV _ (hterms q hq)
  have hndE : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1).Nodup := by
    have h1 : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1) =
        (terms.map fun p ↦ lin gs p.1).map ψ := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ ↦ hlinE p.1
    rw [h1]
    exact hnd.map ψ.injective
  -- the strong Liouville theorem, then the splitting
  obtain ⟨ι, s, c, u, v', hdata, hv', heq⟩ := liouville_strong hE _ G hG
  obtain ⟨y, hy1, hy⟩ := liou_split_dep hB s c (fun i hi ↦ (hdata i hi).1) (gs.map mp) hgsE
    (terms.map mt) htermsE hndE u v'
    (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩)
    (hcf _ hv') (by rw [← hval]; exact heq) (mt w) (List.mem_map_of_mem hw)
    (by
      change lin (gs.map mp) w.1 ≠ 0
      rw [hlinE]
      exact (map_ne_zero_iff _ ψ.injective).mpr hw0)
  refine ⟨E, inferInstance, inferInstance, hcharE, ψ, hψd, y, hy1, ?_⟩
  simp only [hmt] at hy
  rw [hlinE] at hy
  exact hy

set_option maxHeartbeats 3200000 in
-- the strong Liouville theorem, then the splitting over the base `C(x)(v)`
/-- **Sums of exponentials of polynomials over `C(x)(log(x − a))`: the Risch equation of a
term.** -/
theorem exists_rde_of_sum_logBase (x : L) (hx : x′ = 1) (v a : L)
    (ha : a′ = 0) (hv : v′ * (x - a) = 1) (gs : List (L × L)) (hgs : GenP x gs)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : L | c′ = 0}))
    (terms : List (List ℤ × L)) (hterms : ∀ p ∈ terms, p.2 ∈ RXV x v)
    (hnd : (terms.map fun p ↦ lin gs p.1).Nodup) (w : List ℤ × L) (hw : w ∈ terms)
    (hw0 : lin gs w.1 ≠ 0)
    (h : HasElementaryIntegral ((terms.map (termVal' gs)).sum)) :
    ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : CharZero E) (ψ : L →+* E),
      (∀ a : L, (ψ a)′ = ψ a′) ∧
        ∃ y ∈ Fl (ψ x) [ψ v], y′ + ψ (lin gs w.1) * y = ψ w.2 := by
  classical
  obtain ⟨E, _, _, _, _, hE, G, hG⟩ := h
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  set ψ := algebraMap L E with hψ
  have hψd : ∀ a : L, (ψ a)′ = ψ a′ := fun a ↦ deriv_algebraMap a
  have hψc : ∀ a : L, a′ = 0 → (ψ a)′ = 0 := fun a ha ↦ by rw [hψd, ha, map_zero]
  set mp : L × L → E × E := fun g ↦ (ψ g.1, ψ g.2) with hmp
  set mt : List ℤ × L → List ℤ × E := fun p ↦ (p.1, ψ p.2) with hmt
  set xE := ψ x with hxEd
  set vE := ψ v with hvEd
  have hxE : xE′ = 1 := by rw [hψd, hx, map_one]
  have haE : (ψ a)′ = 0 := hψc a ha
  have hvE : vE′ * (xE - ψ a) = 1 := by rw [hψd, ← map_sub, ← map_mul, hv, map_one]
  have hvalt : ∀ p : List ℤ × L, ψ (termVal' gs p) = termVal' (gs.map mp) (mt p) := fun p ↦ by
    simp only [termVal', hmt, hmp, map_mul, mono_map]
  have hval : ψ ((terms.map (termVal' gs)).sum) =
      ((terms.map mt).map (termVal' (gs.map mp))).sum := by
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ ↦ hvalt p
  have hlinE : ∀ c : List ℤ, lin (gs.map mp) c = ψ (lin gs c) := fun c ↦ lin_map ψ gs c
  -- the base
  obtain ⟨A, hAdef⟩ : ∃ A : AddSubgroup E, A = (Vsp (gs.map mp)).toAddSubgroup := ⟨_, rfl⟩
  have hAmem : ∀ μ ∈ A, ∃ c : List ℤ, μ = ψ (lin gs c) := by
    intro μ hμ
    rw [hAdef] at hμ
    obtain ⟨c, -, hc⟩ := exists_lin_of_mem_Vsp (gs.map mp) (y := μ) hμ
    exact ⟨c, by rw [← hc, hlinE]⟩
  have hlinP : ∀ c : List ℤ, ψ (lin gs c) ∈ PX xE := fun c ↦
    PX_map ψ hψd x (lin_mem_PX x gs hgs c).1
  have hB : BaseOK xE [vE] A :=
    { closed := by
        have h0 : DerivClosed (Fl xE []) := derivClosed_Fl' xE [] (fun _ h ↦ by cases h) hxE
        change DerivClosed (Fl xE [] ⊔ (constants E)⟮vE⟯)
        refine h0.adjoin vE ?_
        rw [eq_inv_of_mul_eq_one_left hvE]
        exact (le_sup_left : Fl xE [] ≤ _)
          (inv_mem (sub_mem (x_mem_Fl xE []) (const_mem_Fl xE [] haE)))
      sub := fun μ hμ ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact PX_le_Fl xE [vE] (hlinP c)
      hom := fun μ hμ hμ0 e he heq ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact hom_logBase xE hxE vE (ψ a) haE hvE _ (hlinP c) hμ0 e he heq }
  have hRXV : ∀ a : L, a ∈ RXV x v → ψ a ∈ Fl xE [vE] := by
    intro a ha
    have hle : RXV x v ≤ (Fl xE [vE]).toSubfield.comap ψ := by
      rw [RXV, Subfield.closure_le]
      rintro z (rfl | rfl | hz)
      · change xE ∈ Fl xE [vE]
        exact x_mem_Fl xE _
      · change vE ∈ Fl xE [vE]
        exact mem_Fl_of_mem xE [vE] (List.mem_singleton_self _)
      · change ψ z ∈ Fl xE [vE]
        exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hgsE : GenB xE [vE] A (gs.map mp) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨h1, h2, -, p, hp, hp'⟩ := hgs g' hg'
    refine ⟨(map_ne_zero_iff _ ψ.injective).mpr h1, ?_, ?_, ψ p,
      PX_le_Fl xE [vE] (PX_map ψ hψd x hp), ?_⟩
    · simp only [hmp]
      rw [hψd, h2, map_mul]
    · rw [hAdef]
      exact Submodule.subset_span (List.mem_map_of_mem (List.mem_map_of_mem hg'))
    · simp only [hmp]
      rw [hψd, hp']
  -- `L` lands in the tower
  set Ftop := Fl xE ((gs.map mp).map Prod.fst ++ [vE]) with hFtop
  have hLin : ∀ a : L, ψ a ∈ Ftop := by
    intro a
    have ha := gen a
    have hle : Subfield.closure (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪
        {c : L | c′ = 0}) ≤ Ftop.toSubfield.comap ψ := by
      rw [Subfield.closure_le]
      rintro z (hz | hz)
      · rcases hz with rfl | rfl | hz
        · change xE ∈ Ftop
          exact x_mem_Fl xE _
        · change vE ∈ Ftop
          exact mem_Fl_of_mem xE _ (List.mem_append_right _ (List.mem_singleton_self _))
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
          change ψ g.1 ∈ Ftop
          exact mem_Fl_of_mem xE _ (List.mem_append_left _
            (List.mem_map.mpr ⟨mp g, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩))
      · change ψ z ∈ Ftop
        exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hcf : ∀ z ∈ Differential.constField L E, z ∈ Ftop := by
    let N : IntermediateField L E := { Ftop.toSubfield with algebraMap_mem' := hLin }
    have : Differential.constField L E ≤ N :=
      adjoin_le_iff.mpr fun z hz ↦ const_mem_Fl xE _ hz
    exact fun z hz ↦ this hz
  have htermsE : ∀ p ∈ terms.map mt, p.2 ∈ Fl xE [vE] := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hRXV _ (hterms q hq)
  have hndE : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1).Nodup := by
    have h1 : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1) =
        (terms.map fun p ↦ lin gs p.1).map ψ := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ ↦ hlinE p.1
    rw [h1]
    exact hnd.map ψ.injective
  -- the strong Liouville theorem, then the splitting
  obtain ⟨ι, s, c, u, v', hdata, hv', heq⟩ := liouville_strong hE _ G hG
  obtain ⟨y, hy1, hy⟩ := liou_split_dep hB s c (fun i hi ↦ (hdata i hi).1) (gs.map mp) hgsE
    (terms.map mt) htermsE hndE u v'
    (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩)
    (hcf _ hv') (by rw [← hval]; exact heq) (mt w) (List.mem_map_of_mem hw)
    (by
      change lin (gs.map mp) w.1 ≠ 0
      rw [hlinE]
      exact (map_ne_zero_iff _ ψ.injective).mpr hw0)
  refine ⟨E, inferInstance, inferInstance, hcharE, ψ, hψd, y, hy1, ?_⟩
  simp only [hmt] at hy
  rw [hlinE] at hy
  exact hy

end Main

end XB

end Differential
