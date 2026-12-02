import RischTragerBronstein.Mixed.ExpSumRde
import RischTragerBronstein.Mixed.UnifiedPairV

/-!
# The Risch equation over `C(x)(v)`: the edge of the window, and the second coefficient

`rde_window_exp` (`ExpSumRde.lean`) excludes a solution of `y′ + G(t) y = B(t)` in `F(t)`,
`t′ = η t`, when the monomials of `B` lie in a window narrower than `d = deg G`. Here the
window of width exactly `d`, and a homogeneous equation that is only excluded where it matters:

* **`Differential.rde_edge_exp`**: the monomials of `B` in degrees `lo ≤ k ≤ hi ≤ lo + d`,
  `d = deg G ≥ 1`, and `e′ + (G₀ + r η) e ≠ 0` for `e ≠ 0` and the integers `r ≤ hi − d` only.
  If the equation has a solution in `F(t)`, there is `z ∈ F` with
  `z′ + (G₀ + lo η) z = B_lo` and `lc(G) z = B_{lo + d}`: the solution is `z t^lo`. Proof: the
  Laurent polynomial `Y`, its highest term first (`lc G · lc Y` at `deg Y + d`, so
  `deg Y ≤ hi − d`), then its lowest term (the homogeneous equation at an exponent `≤ hi − d`).
  Both conditions are linear in `B`.
* `Differential.XB.rde_edge_expBase`: the statement in `C(x)(v)`, `v = exp p(x)`, with lists.
* `Differential.XB.edge_alg`: the two conditions as one identity between numerators, for a
  right-hand side `B_s + K B_t` with a constant `K`.
* `Differential.rde_deg0_exp`, `Differential.XB.rde_deg0_expBase`: the coefficient `g` free of
  `t`: the equation decouples, `z′ + (g + j η) z = B_j` has a solution in `F` for every `j`.
* `Uni.solOK` (`solOK_val`): the check that `Y/D` solves `z′ + χ z = N/D`.
* **`Differential.XB.rde_top2_logBase`** (`v = log(x − a)`): if `y′ + μ y = ∑_{k ≤ n} cₖ vᵏ`
  has a solution in `C(x)(v)` and `z ∈ C(x)` solves the equation of the top coefficient,
  `z′ + μ z = cₙ`, then `w′ + μ w = c_{n−1} − n z/(x − a)` has a solution `w ∈ C(x)`
  (`rde_top_logBase` for `y − z vⁿ`).
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

section Edge

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]

set_option maxHeartbeats 3200000 in
-- the Laurent polynomial, its highest term, then its lowest term
/-- **A right-hand side in a window of the width of the degree of the coefficient.** -/
theorem rde_edge_exp (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    (hconst : ∀ x ∈ F⟮t⟯, x′ = 0 → x ∈ Set.range (algebraMap F E)) (G : F[X])
    (hd : G.natDegree ≠ 0) (lo hi : ℕ) (hhi : hi ≤ lo + G.natDegree)
    (hg : ∀ r : ℤ, r + G.natDegree ≤ hi → ∀ e : F, e ≠ 0 →
      e′ + (G.coeff 0 + (r : F) * η) * e ≠ 0)
    (y : E) (hy : y ∈ F⟮t⟯) (B : F[X]) (h : y′ + aeval t G * y = aeval t B)
    (hsupp : ∀ k : ℕ, B.coeff k ≠ 0 → lo ≤ k ∧ k ≤ hi) :
    ∃ z : F, z′ + (G.coeff 0 + (lo : F) * η) * z = B.coeff lo ∧
      G.leadingCoeff * z = B.coeff (lo + G.natDegree) := by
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
    have hB0 : B = 0 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ X_ne_zero)
    exact ⟨0, by simp [hB0], by simp [hB0]⟩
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
  -- the highest term
  have hG0 : G ≠ 0 := fun h0 ↦ hd (by rw [h0, natDegree_zero])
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
  swap
  · exact absurd rfl hWg0
  have htop := (hsupp _ hWg0).2
  -- the lowest term
  have hWo0 : (Y′ - C ((N : F) * η) * Y + G * Y).coeff Y.natTrailingDegree ≠ 0 := by
    rw [hWo]
    exact hg _ (by omega) _ hYo
  rw [hW, coeff_mul_X_pow'] at hWo0
  split_ifs at hWo0 with hNo
  swap
  · exact absurd rfl hWo0
  have hbot := (hsupp _ hWo0).1
  have ho : Y.natTrailingDegree = lo + N := by omega
  have hgd : Y.natDegree = lo + N := by omega
  refine ⟨Y.coeff (lo + N), ?_, ?_⟩
  · have h1 := hWo
    rw [hW, ho, coeff_mul_X_pow] at h1
    rw [h1]
    push_cast
    ring
  · have h1 := hWg
    rw [hW, hgd, show G.natDegree + (lo + N) = lo + G.natDegree + N by omega,
      coeff_mul_X_pow] at h1
    have hlc : Y.leadingCoeff = Y.coeff (lo + N) := by rw [leadingCoeff, hgd]
    rw [h1, hlc]

set_option maxHeartbeats 3200000 in
-- the Laurent polynomial, coefficient by coefficient
/-- **A coefficient free of `t`**: `y′ + g y = B(t)` with `g ∈ F`, `B ∈ F[t]` and a solution in
`F(t)`, `t′ = η t`: every `z′ + (g + j η) z = B_j` has a solution in `F`. -/
theorem rde_deg0_exp (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    (hconst : ∀ x ∈ F⟮t⟯, x′ = 0 → x ∈ Set.range (algebraMap F E)) (g : F)
    (y : E) (hy : y ∈ F⟮t⟯) (B : F[X]) (h0 : y′ + algebraMap F E g * y = aeval t B) (j : ℕ) :
    ∃ z : F, z′ + (g + (j : F) * η) * z = B.coeff j := by
  obtain ⟨G, hGdef⟩ : ∃ G : F[X], G = C g := ⟨_, rfl⟩
  have h : y′ + aeval t G * y = aeval t B := by rw [hGdef, aeval_C]; exact h0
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
  refine ⟨Y.coeff (j + N), ?_⟩
  have h1 : (Y′ - C ((N : F) * η) * Y + G * Y).coeff (j + N) = (B * X ^ N).coeff (j + N) := by
    rw [hW]
  rw [coeff_mul_X_pow, coeff_add, coeff_sub, coeff_C_mul, hGdef, coeff_C_mul, hD,
    coeff_implicitDeriv_C_mul_X] at h1
  rw [← h1]
  push_cast
  ring

end Edge

namespace XB

open XP

section Base

variable {E : Type*} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

variable (x : E)

set_option maxHeartbeats 3200000 in
-- the fraction field of `C(x)[X]` inside `E`
/-- **The edge of the window over `C(x)(v)`, `v = exp p(x)`.** `χ = ∑_{k ≤ d} qₖ vᵏ` with `qₖ`
polynomials in `x`, `q_d ≠ 0`, `d ≥ 1`, `q₀ + r lv ≠ 0` for the integers `r ≤ hi − d`;
`y′ + χ y = ∑ cₖ vᵏ` with `cₖ ∈ C(x)`, zero outside `lo ≤ k ≤ hi ≤ lo + d`, and `y ∈ C(x)(v)`:
there is `z ∈ C(x)` with `z′ + (q₀ + lo lv) z = c_lo` and `q_d z = c_{lo + d}`. -/
theorem rde_edge_expBase (hx : x′ = 1) (v lv : E) (hv0 : v ≠ 0) (hv : v′ = lv * v)
    (hl : lv ∈ PX x) (hl0 : lv ≠ 0) (qs : List E) (hqs : ∀ q ∈ qs, q ∈ PX x) (d : ℕ)
    (hqlen : qs.length ≤ d + 1) (hqd : qs.getD d 0 ≠ 0) (hd : d ≠ 0) (lo hi : ℕ)
    (hhi : hi ≤ lo + d) (hg : ∀ r : ℤ, r + d ≤ hi → qs.getD 0 0 + (r : E) * lv ≠ 0)
    (y : E) (hy : y ∈ Fl x [v]) (cs : List E) (hcs : ∀ c ∈ cs, c ∈ Fl x [])
    (h : y′ + hsum v qs * y = hsum v cs)
    (hsupp : ∀ k : ℕ, cs.getD k 0 ≠ 0 → lo ≤ k ∧ k ≤ hi) :
    ∃ z ∈ Fl x [], z′ + (qs.getD 0 0 + (lo : E) * lv) * z = cs.getD lo 0 ∧
      qs.getD d 0 * z = cs.getD (lo + d) 0 := by
  classical
  have hcl : DerivClosed (Fl x []) := derivClosed_Fl' x [] (fun _ h ↦ by cases h) hx
  have htr0 := transcendental_expBase x hx v lv hv0 hv hl hl0
  have hq0 : qs.getD 0 0 ∈ PX x := by
    cases qs with
    | nil => exact zero_mem _
    | cons q l => exact hqs q (List.mem_cons_self ..)
  have hbase : ∀ (r : ℤ), r + d ≤ hi → ∀ e : E, e ∈ Fl x [] →
      e′ + (qs.getD 0 0 + (r : E) * lv) * e = 0 → e = 0 := fun r hr e he h0 ↦
    hom_base' x hx (-(qs.getD 0 0 + (r : E) * lv))
      (neg_mem (add_mem hq0 (mul_mem (intCast_mem _ r) hl))) (neg_ne_zero.mpr (hg r hr)) e he
      (by linear_combination h0)
  have hconstM : ∀ z : E, z′ = 0 → z ∈ Fl x [] := fun z hz ↦ const_mem_Fl x [] hz
  have hlM : lv ∈ Fl x [] := PX_le_Fl x [] hl
  have hqsM : ∀ q ∈ qs, q ∈ Fl x [] := fun q hq ↦ PX_le_Fl x [] (hqs q hq)
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField (constants E) E, M = Fl x [] := ⟨_, rfl⟩
  rw [← hMdef] at hcl htr0 hbase hconstM hlM hqsM hcs ⊢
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
  have hGd : G.natDegree = d := by
    refine le_antisymm ?_ ?_
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hcoe0 _ ?_
      rw [hGk, List.getD_eq_default _ _ (by omega)]
    · exact le_natDegree_of_ne_zero fun h0 ↦ hqd (by
        rw [← hGk, h0]
        rfl)
  obtain ⟨z, hz1, hz2⟩ := rde_edge_exp v htr0 η
    (by
      change v′ = (η : E) * v
      rw [hηdef, hv])
    (fun z _ hz ↦ ⟨⟨z, hconstM z hz⟩, rfl⟩) G (by rw [hGd]; exact hd) lo hi
    (by rw [hGd]; exact hhi)
    (fun r hr e he h0 ↦ he (hcoe0 e (hbase r (by rw [hGd] at hr; exact hr) e e.2 (by
      have h1 := congrArg (algebraMap M E) h0
      simp only [map_add, map_mul, map_intCast, map_zero, ← deriv_algebraMap] at h1
      change (e : E)′ + (((G.coeff 0 : M) : E) + (r : E) * (η : E)) * (e : E) = 0 at h1
      rw [hGk, hηdef] at h1
      exact h1)))) y hy' B (by rw [hG, hB]; exact h)
    (fun k hk ↦ hsupp k (by
      rw [← hBk]
      exact fun h0 ↦ hk (hcoe0 _ h0)))
  refine ⟨(z : E), z.2, ?_, ?_⟩
  · have h1 := congrArg (algebraMap M E) hz1
    simp only [map_add, map_mul, map_natCast, ← deriv_algebraMap] at h1
    change (z : E)′ + (((G.coeff 0 : M) : E) + (lo : E) * (η : E)) * (z : E) =
      ((B.coeff lo : M) : E) at h1
    rw [hGk, hBk, hηdef] at h1
    exact h1
  · have h1 := congrArg (algebraMap M E) hz2
    rw [leadingCoeff, hGd, map_mul] at h1
    change ((G.coeff d : M) : E) * (z : E) = ((B.coeff (lo + d) : M) : E) at h1
    rw [hGk, hBk] at h1
    exact h1

set_option maxHeartbeats 3200000 in
-- the fraction field of `C(x)[X]` inside `E`
/-- **A character free of `v`, over `C(x)(v)`, `v = exp p(x)`**: `y′ + g y = ∑ cₖ vᵏ` with `g`,
`cₖ ∈ C(x)` and `y ∈ C(x)(v)`: every `z′ + (g + j lv) z = c_j` has a solution in `C(x)`. -/
theorem rde_deg0_expBase (hx : x′ = 1) (v lv : E) (hv0 : v ≠ 0) (hv : v′ = lv * v)
    (hl : lv ∈ PX x) (hl0 : lv ≠ 0) (g : E) (hg : g ∈ Fl x [])
    (y : E) (hy : y ∈ Fl x [v]) (cs : List E) (hcs : ∀ c ∈ cs, c ∈ Fl x [])
    (h : y′ + g * y = hsum v cs) (j : ℕ) :
    ∃ z ∈ Fl x [], z′ + (g + (j : E) * lv) * z = cs.getD j 0 := by
  classical
  have hcl : DerivClosed (Fl x []) := derivClosed_Fl' x [] (fun _ h ↦ by cases h) hx
  have htr0 := transcendental_expBase x hx v lv hv0 hv hl hl0
  have hconstM : ∀ z : E, z′ = 0 → z ∈ Fl x [] := fun z hz ↦ const_mem_Fl x [] hz
  have hlM : lv ∈ Fl x [] := PX_le_Fl x [] hl
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField (constants E) E, M = Fl x [] := ⟨_, rfl⟩
  rw [← hMdef] at hcl htr0 hconstM hlM hcs hg ⊢
  let _ : Differential M := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
  have _ : CharZero M := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
  obtain ⟨η, hηdef⟩ : ∃ η : M, (η : E) = lv := ⟨⟨lv, hlM⟩, rfl⟩
  obtain ⟨g', hg'def⟩ : ∃ g' : M, (g' : E) = g := ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨B, hB, hBk⟩ := exists_poly_of_list M v cs hcs
  have hy' : y ∈ (M⟮v⟯ : IntermediateField M E) := by
    have h1 : y ∈ Fl x [] ⊔ (constants E)⟮v⟯ := hy
    rw [← hMdef, ← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
    exact h1
  obtain ⟨z, hz⟩ := rde_deg0_exp v htr0 η
    (by
      change v′ = (η : E) * v
      rw [hηdef, hv])
    (fun z _ hz ↦ ⟨⟨z, hconstM z hz⟩, rfl⟩) g' y hy' B
    (by
      change y′ + (g' : E) * y = aeval v B
      rw [hg'def, hB]
      exact h) j
  refine ⟨(z : E), z.2, ?_⟩
  have h1 := congrArg (algebraMap M E) hz
  simp only [map_add, map_mul, map_natCast, ← deriv_algebraMap] at h1
  change (z : E)′ + ((g' : E) + (j : E) * (η : E)) * (z : E) = ((B.coeff j : M) : E) at h1
  rw [hBk, hηdef, hg'def] at h1
  exact h1

/-- The two conditions of `rde_edge_expBase` for a right-hand side `B_s + K B_t`, as one
identity between numerators: `z = n_s/δ_s + K n_t/δ_t` (the top coefficients over `q_d`) and
`z′ + g z = l_s q/δ_s + K l_t q/δ_t`. -/
lemma edge_alg (ns ls δs nt lt δt q g K z : E) (hδs : δs ≠ 0) (hδt : δt ≠ 0) (hK : K′ = 0)
    (hz : z = ns / δs + K * (nt / δt))
    (heq : z′ + g * z = ls * q / δs + K * (lt * q / δt)) :
    (ns′ * δs - ns * δs′ + g * ns * δs - ls * q * δs) * δt ^ 2 +
      K * ((nt′ * δt - nt * δt′ + g * nt * δt - lt * q * δt) * δs ^ 2) = 0 := by
  have d1 : (ns / δs)′ = (ns′ * δs - ns * δs′) / δs ^ 2 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    ring
  have d2 : (nt / δt)′ = (nt′ * δt - nt * δt′) / δt ^ 2 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    ring
  have hz' : z′ = (ns′ * δs - ns * δs′) / δs ^ 2 + K * ((nt′ * δt - nt * δt′) / δt ^ 2) := by
    rw [hz, map_add, Derivation.leibniz, hK, d1, d2]
    simp
  rw [hz', hz] at heq
  have h1 : (ns′ * δs - ns * δs′ + g * ns * δs - ls * q * δs) * δt ^ 2 +
      K * ((nt′ * δt - nt * δt′ + g * nt * δt - lt * q * δt) * δs ^ 2) =
      δs ^ 2 * δt ^ 2 * ((ns′ * δs - ns * δs′) / δs ^ 2 +
        K * ((nt′ * δt - nt * δt′) / δt ^ 2) +
        g * (ns / δs + K * (nt / δt)) - (ls * q / δs + K * (lt * q / δt))) := by
    field_simp
    ring
  rw [h1, heq, sub_self, mul_zero]

set_option maxHeartbeats 3200000 in
-- `rde_top_logBase` for `y − z vⁿ`
/-- **The second coefficient over `C(x)(v)`, `v = log(x − a)`.** -/
theorem rde_top2_logBase (hx : x′ = 1) (v a : E) (ha : a′ = 0) (hv : v′ * (x - a) = 1)
    (μ : E) (hμ : μ ∈ PX x) (hμ0 : μ ≠ 0) (y : E) (hy : y ∈ Fl x [v]) (cs : List E)
    (hcs : ∀ c ∈ cs, c ∈ Fl x []) (n : ℕ) (hn : cs.length ≤ n + 2)
    (h : y′ + μ * y = hsum v cs) (z : E) (hz : z ∈ Fl x [])
    (hzeq : z′ + μ * z = cs.getD (n + 1) 0) :
    ∃ w ∈ Fl x [], w′ + μ * w = cs.getD n 0 - ((n : E) + 1) * z * v′ := by
  have hxa : x - a ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hv
    exact zero_ne_one hv
  have hv' : v′ = (x - a)⁻¹ := eq_inv_of_mul_eq_one_left hv
  have hvM : v′ ∈ Fl x [] := by
    rw [hv']
    exact inv_mem (sub_mem (x_mem_Fl x []) (const_mem_Fl x [] ha))
  have hgM : ∀ k : ℕ, cs.getD k 0 ∈ Fl x [] := fun k ↦ by
    rcases Nat.lt_or_ge k cs.length with hk | hk
    · rw [List.getD_eq_getElem _ _ hk]
      exact hcs _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ hk]
      exact zero_mem _
  obtain ⟨cs', hcs'def⟩ : ∃ cs' : List E, cs' = (List.range (n + 1)).map fun k ↦
      if k = n then cs.getD n 0 - ((n : E) + 1) * z * v′ else cs.getD k 0 := ⟨_, rfl⟩
  have hlen : cs'.length ≤ n + 1 := by rw [hcs'def]; simp
  have hget : ∀ k < n + 1, cs'.getD k 0 =
      if k = n then cs.getD n 0 - ((n : E) + 1) * z * v′ else cs.getD k 0 := fun k hk ↦ by
    rw [hcs'def, List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  have hmem : ∀ c ∈ cs', c ∈ Fl x [] := by
    rw [hcs'def]
    intro c hc
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
    split_ifs
    · exact sub_mem (hgM n) (mul_mem (mul_mem
        (add_mem (IntermediateField.natCast_mem _ n) (one_mem _)) hz) hvM)
    · exact hgM k
  have hvmem : v ∈ Fl x [v] := by
    have h1 : v ∈ (constants E)⟮v⟯ := mem_adjoin_simple_self _ v
    exact (le_sup_right : (constants E)⟮v⟯ ≤ Fl x [] ⊔ (constants E)⟮v⟯) h1
  have hzmem : z ∈ Fl x [v] :=
    (le_sup_left : Fl x [] ≤ Fl x [] ⊔ (constants E)⟮v⟯) hz
  have key : (y - z * v ^ (n + 1))′ + μ * (y - z * v ^ (n + 1)) = hsum v cs' := by
    rw [Uni.hsum_sum v cs' (n + 1) hlen, Finset.sum_congr rfl fun k hk ↦ by
      rw [hget k (Finset.mem_range.mp hk)]]
    have h2 := h
    rw [Uni.hsum_sum v cs (n + 2) hn, Finset.sum_range_succ] at h2
    rw [Finset.sum_range_succ, if_pos rfl]
    have h3 : ∑ k ∈ Finset.range n,
        (if k = n then cs.getD n 0 - ((n : E) + 1) * z * v′ else cs.getD k 0) * v ^ k =
        ∑ k ∈ Finset.range n, cs.getD k 0 * v ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hk))]
    rw [h3]
    rw [Finset.sum_range_succ] at h2
    rw [map_sub, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, Nat.add_sub_cancel]
    linear_combination h2 - v ^ (n + 1) * hzeq
  exact rde_top_logBase x hx v a ha hv μ hμ hμ0 _
    (sub_mem hy (mul_mem hzmem (pow_mem hvmem _))) cs' hmem n hlen key |>.imp fun w hw ↦
      ⟨hw.1, by rw [hw.2, hget n (by omega), if_pos rfl]⟩

end Base

end XB

end Differential

namespace Uni

open CPoly Differential

/-- `z = Y/D` solves `z′ + χ z = N/D`: the identity `Y′ D − Y D′ + χ Y D = N D`. -/
def solOK {R : Type*} [Field R] [DecidableEq R] (Gn Y N D : CPoly R) : Bool :=
  isZero (CPoly.sub (CPoly.add (CPoly.sub (CPoly.mul (CPoly.deriv Y) D)
    (CPoly.mul Y (CPoly.deriv D))) (CPoly.mul (CPoly.mul Gn Y) D)) (CPoly.mul N D))

lemma solOK_val {R : Type*} [Field R] [DecidableEq R] {E : Type*} [Field E] [Differential E]
    (ι : R →+* E) (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) (Gn Y N D : CPoly R)
    (h : solOK Gn Y N D = true) (hD : eval₂ ι x (toPoly D) ≠ 0) :
    (eval₂ ι x (toPoly Y) / eval₂ ι x (toPoly D))′ +
      eval₂ ι x (toPoly Gn) * (eval₂ ι x (toPoly Y) / eval₂ ι x (toPoly D)) =
      eval₂ ι x (toPoly N) / eval₂ ι x (toPoly D) := by
  unfold solOK at h
  have h1 := congrArg (eval₂ ι x) ((CPoly.isZero_iff _).mp h)
  simp only [toPoly_sub, toPoly_add, toPoly_mul, toPoly_deriv, eval₂_sub, eval₂_add, eval₂_mul,
    eval₂_zero] at h1
  rw [← deriv_eval₂_const ι hι x hx, ← deriv_eval₂_const ι hι x hx] at h1
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  linear_combination h1

end Uni
