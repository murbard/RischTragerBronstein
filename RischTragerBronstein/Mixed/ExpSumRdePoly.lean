import RischTragerBronstein.Mixed.ExpSumRdeEdge

/-!
# The Risch equation over `C(x)(v)`, `v = exp p(x)`: the solution is a polynomial in `v`

`rde_edge_exp` (`ExpSumRdeEdge.lean`) reads two coefficients of a solution of
`y′ + G(t) y = B(t)`, `t′ = η t`, when the right-hand side lies in a window of width `deg G`.
Here every coefficient: when `e′ + (G₀ + r η) e = 0` has no nonzero solution in `F` for the
**negative** integers `r` only, a solution `y ∈ F(t)` is a polynomial `Z(t)` with
`deg Z + deg G ≤ deg B`, and its coefficients satisfy
`Z_k′ + k η Z_k + (G Z)_k = B_k` for every `k`.

The equations of the degrees `k ≥ deg G` give `Z_{k − deg G}` from the higher coefficients
(division by `lc G`), so `Z` is determined by `B`, and the equations of the degrees
`k < deg G` are the conditions — linear in `B`, which is what a parameter in `B` needs
(`x eˣ cos(eˣ) + x cos(eˣ + 1)`: `G = i t`, `G₀ = 0`, the condition at `k = 0`).

* **`Differential.rde_poly_exp`**;
* **`Differential.XB.rde_poly_expBase`**: the statement in `C(x)(v)` with lists, the coefficient
  equations written with `∑_{j ≤ d} [j ≤ k] q_j z_{k−j}`.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

section Poly

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]

set_option maxHeartbeats 3200000 in
-- the Laurent polynomial, its lowest term, then its highest term
/-- **The solution is a polynomial in `t`**: no homogeneous solution at the negative
exponents. -/
theorem rde_poly_exp (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    (hconst : ∀ x ∈ F⟮t⟯, x′ = 0 → x ∈ Set.range (algebraMap F E)) (G : F[X])
    (hd : G.natDegree ≠ 0)
    (hg : ∀ r : ℤ, r < 0 → ∀ e : F, e ≠ 0 → e′ + (G.coeff 0 + (r : F) * η) * e ≠ 0)
    (y : E) (hy : y ∈ F⟮t⟯) (B : F[X]) (h : y′ + aeval t G * y = aeval t B) :
    ∃ Z : F[X], (∀ k : ℕ, B.natDegree < k + G.natDegree → Z.coeff k = 0) ∧
      ∀ k : ℕ, (Z.coeff k)′ + (k : F) * η * Z.coeff k + (G * Z).coeff k = B.coeff k := by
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
    exact ⟨0, fun k _ ↦ by simp, fun k ↦ by simp [hB0]⟩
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
  -- the lowest term: no negative exponent
  have hNo : N ≤ Y.natTrailingDegree := by
    by_contra hlt
    have h1 := hWo
    rw [hW, coeff_mul_X_pow', if_neg hlt] at h1
    exact hg _ (by omega) _ hYo h1.symm
  obtain ⟨Z, hZ⟩ : X ^ N ∣ Y := X_pow_dvd_iff.mpr fun j hj ↦
    coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  have hYZ : ∀ k : ℕ, Y.coeff (k + N) = Z.coeff k := fun k ↦ by
    rw [hZ, mul_comm, coeff_mul_X_pow]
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
  have htop := le_natDegree_of_ne_zero hWg0
  refine ⟨Z, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · by_contra hz
    have h1 : k + N ≤ Y.natDegree := le_natDegree_of_ne_zero (by rw [hYZ]; exact hz)
    omega
  · have h1 := congrArg (fun P : F[X] ↦ P.coeff (k + N)) hW
    rw [coeff_mul_X_pow, coeff_add, coeff_sub, coeff_C_mul, hD, coeff_implicitDeriv_C_mul_X,
      hYZ, hZ, show G * (X ^ N * Z) = X ^ N * (G * Z) by ring, coeff_X_pow_mul] at h1
    rw [← h1]
    push_cast
    ring

end Poly

namespace XB

open XP

section Base

variable {E : Type*} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

variable (x : E)

lemma sum_range_ite_of_coeff {R : Type*} [CommRing R] (G Z : R[X]) (d k : ℕ)
    (hG : ∀ j, d < j → G.coeff j = 0) :
    (G * Z).coeff k = ∑ j ∈ Finset.range (d + 1),
      (if j ≤ k then G.coeff j * Z.coeff (k - j) else 0) := by
  classical
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e1 : ∑ j ∈ Finset.range (k + 1), G.coeff j * Z.coeff (k - j) =
      ∑ j ∈ Finset.range (k + 1), (if j ≤ k then G.coeff j * Z.coeff (k - j) else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have e2 : ∑ j ∈ Finset.range (k + 1), (if j ≤ k then G.coeff j * Z.coeff (k - j) else 0) =
      ∑ j ∈ Finset.range (k + d + 2), (if j ≤ k then G.coeff j * Z.coeff (k - j) else 0) :=
    Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ k + d + 2)) fun j _ hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      rw [if_neg (by omega)]
  have e3 : ∑ j ∈ Finset.range (d + 1), (if j ≤ k then G.coeff j * Z.coeff (k - j) else 0) =
      ∑ j ∈ Finset.range (k + d + 2), (if j ≤ k then G.coeff j * Z.coeff (k - j) else 0) :=
    Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ k + d + 2)) fun j _ hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      rw [hG j (by omega), zero_mul, ite_self]
  rw [e1, e2, e3]

set_option maxHeartbeats 3200000 in
-- the fraction field of `C(x)[X]` inside `E`
/-- **The solution over `C(x)(v)`, `v = exp p(x)`, is a polynomial in `v`.** `χ = ∑_{k ≤ d} qₖ vᵏ`
with `qₖ` polynomials in `x`, `q_d ≠ 0`, `d ≥ 1`, `q₀ + r lv ≠ 0` for the negative integers `r`;
`y′ + χ y = ∑ cₖ vᵏ` with `cₖ ∈ C(x)` and `y ∈ C(x)(v)`: there are `zₖ ∈ C(x)`, zero from
`k + d ≥ |cs|` on, with `zₖ′ + k lv zₖ + ∑_{j ≤ min(d, k)} q_j z_{k − j} = cₖ` for every `k`. -/
theorem rde_poly_expBase (hx : x′ = 1) (v lv : E) (hv0 : v ≠ 0) (hv : v′ = lv * v)
    (hl : lv ∈ PX x) (hl0 : lv ≠ 0) (qs : List E) (hqs : ∀ q ∈ qs, q ∈ PX x) (d : ℕ)
    (hqlen : qs.length ≤ d + 1) (hqd : qs.getD d 0 ≠ 0) (hd : d ≠ 0)
    (hg : ∀ r : ℤ, r < 0 → qs.getD 0 0 + (r : E) * lv ≠ 0)
    (y : E) (hy : y ∈ Fl x [v]) (cs : List E) (hcs : ∀ c ∈ cs, c ∈ Fl x [])
    (h : y′ + hsum v qs * y = hsum v cs) :
    ∃ zs : ℕ → E, (∀ k, zs k ∈ Fl x []) ∧ (∀ k, cs.length ≤ k + d → zs k = 0) ∧
      ∀ k, (zs k)′ + (k : E) * lv * zs k +
        ∑ j ∈ Finset.range (d + 1), (if j ≤ k then qs.getD j 0 * zs (k - j) else 0) =
          cs.getD k 0 := by
  classical
  have hcl : DerivClosed (Fl x []) := derivClosed_Fl' x [] (fun _ h ↦ by cases h) hx
  have htr0 := transcendental_expBase x hx v lv hv0 hv hl hl0
  have hq0 : qs.getD 0 0 ∈ PX x := by
    cases qs with
    | nil => exact zero_mem _
    | cons q l => exact hqs q (List.mem_cons_self ..)
  have hbase : ∀ (r : ℤ), r < 0 → ∀ e : E, e ∈ Fl x [] →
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
  have hBdeg : ∀ k, cs.length ≤ k → B.coeff k = 0 := fun k hk ↦ hcoe0 _ (by
    rw [hBk, List.getD_eq_default _ _ hk])
  obtain ⟨Z, hZt, hZe⟩ := rde_poly_exp v htr0 η
    (by
      change v′ = (η : E) * v
      rw [hηdef, hv])
    (fun z _ hz ↦ ⟨⟨z, hconstM z hz⟩, rfl⟩) G (by rw [hGd]; exact hd)
    (fun r hr e he h0 ↦ he (hcoe0 e (hbase r hr e e.2 (by
      have h1 := congrArg (algebraMap M E) h0
      simp only [map_add, map_mul, map_intCast, map_zero, ← deriv_algebraMap] at h1
      change (e : E)′ + (((G.coeff 0 : M) : E) + (r : E) * (η : E)) * (e : E) = 0 at h1
      rw [hGk, hηdef] at h1
      exact h1)))) y hy' B (by rw [hG, hB]; exact h)
  have hGj : ∀ j, d < j → G.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (by rw [hGd]; exact hj)
  refine ⟨fun k ↦ ((Z.coeff k : M) : E), fun k ↦ (Z.coeff k).2, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · have h1 : Z.coeff k = 0 := hZt k (by
      rw [hGd]
      by_contra hle
      have h2 : B.natDegree ≤ B.natDegree := le_rfl
      have h3 : B.coeff B.natDegree ≠ 0 ∨ B = 0 := by
        by_cases hB0 : B = 0
        · exact Or.inr hB0
        · exact Or.inl (leadingCoeff_ne_zero.mpr hB0)
      rcases h3 with h3 | h3
      · exact h3 (hBdeg _ (by omega))
      · rw [h3, natDegree_zero] at hle
        omega)
    simp [h1]
  · have h1 := congrArg (algebraMap M E) (hZe k)
    rw [sum_range_ite_of_coeff G Z d k hGj] at h1
    simp only [map_add, map_mul, map_natCast, map_sum, ← deriv_algebraMap] at h1
    have e1 : ∀ j ∈ Finset.range (d + 1), algebraMap M E
        (if j ≤ k then G.coeff j * Z.coeff (k - j) else 0) =
        (if j ≤ k then qs.getD j 0 * ((Z.coeff (k - j) : M) : E) else 0) := fun j _ ↦ by
      split_ifs
      · rw [map_mul]
        change ((G.coeff j : M) : E) * _ = _
        rw [hGk]
        rfl
      · exact map_zero _
    rw [Finset.sum_congr rfl e1] at h1
    change ((Z.coeff k : M) : E)′ + (k : E) * (η : E) * ((Z.coeff k : M) : E) + _ =
      ((B.coeff k : M) : E) at h1
    rw [hηdef, hBk] at h1
    exact h1

end Base

end XB

end Differential
