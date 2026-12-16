import RischTragerBronstein.Mixed.ExpGen
import RischTragerBronstein.Mixed.TanExt
import RischTragerBronstein.Mixed.ResAlg
import RischTragerBronstein.Elementary.QuadSplit

/-!
# Standalone nonlinear tangent step: `t′ = η (1 + t²)`

Let `K` be a differential field of characteristic zero, `η ∈ K` (`η ≠ 0`), and `t ∈ L` a
tangent generator over `K` satisfying `t′ = η (1 + t²)` (`1 + t² ≠ 0`, degree-`2` derivation
polynomial `w = [η, 0, η]`). Over `K(i)` (`i² = −1`, `i′ = 0`), the Möbius transformation
`τ = (1 + i t)/(1 − i t)` satisfies `τ′ = 2 i η τ` and `K(i)(t) = K(i)(τ)`.

This module formalizes the differential-algebraic theory and executable step reductions for a
standalone tangent level:

* `tan_monomial`: `Transcendental K t` when the homogeneous coupled `2 × 2` systems
  `u′ = −2 n η v`, `v′ = 2 n η u` (`n > 0`) have only the zero solution in `K`;
* `tan_normal`: every irreducible `p ∈ K[X]` not dividing `1 + X²` is normal
  (`¬ p ∣ implicitDeriv (C η * (1 + X²)) p`);
* `tan_hermite`: executable splitting of the special denominator `(1 + t²)ᵐ`, Hermite reduction
  of the normal part, and `(1 + t²)`-adic expansion of the special part;
* `tan_residue` and `hasElementaryIntegralIn_of_residueTest_tan`: necessity and constructive
  sufficiency of the Rothstein–Trager residue test at the normal part (with the nonlinear
  `deg w = 2` residue trace shift `((X * r * ∂s) %ₘ s).coeff (deg s − 1) * η`);
* `tan_special_deriv` and `tan_special`: exact reduction and necessity of the coupled `2 × 2`
  Risch system `β′ − 2 m η γ = b₁`, `γ′ + 2 m η β = b₂` at each special pole `(1 + t²)ᵐ` (`m ≥ 1`);
* `tanPolyRed` and `tan_poly`: polynomial reduction (`δ = 2`) to `a t + c`, and
  `HasElementaryIntegral (a t + c) ↔ (a / η)′ = 0 ∧ HasElementaryIntegral c`;
* `TanLift` and `tanGen_decides`: the full decision equivalence for a nonlinear tangent step
  over any base differential field with the lift property.
-/

open Polynomial Differential IntermediateField Finset

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Curves.MT

open CPoly

lemma implicitDeriv_apply_eq {R : Type*} [CommRing R] [Differential R] (w p : R[X]) :
    implicitDeriv w p = mapCoeffs p + w * derivative p := by
  simp [implicitDeriv]

lemma natDegree_mapCoeffs_le' {R : Type*} [CommRing R] [Differential R] (p : R[X]) :
    (mapCoeffs p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hn, map_zero]

/-! ### Adjoining `i` and homogeneous `2 × 2` coupled systems -/

section Homogeneous

universe u

variable {K : Type u} [Field K] [Differential K] [CharZero K]

/-- A root of `X² = −1` in a characteristic-zero differential field is a constant. -/
lemma deriv_eq_zero_of_sq_eq_neg_one {E : Type*} [Field E] [Differential E] [CharZero E]
    {i : E} (hi : i ^ 2 = -1) : i′ = 0 := by
  have hi0 : i ≠ 0 := fun h0 ↦ by rw [h0] at hi; norm_num at hi
  have h1 : (i ^ 2)′ = 0 := by rw [hi]; simp
  rw [Derivation.leibniz_pow] at h1
  simp only [smul_eq_mul, nsmul_eq_mul] at h1
  have h3 : ((2 : ℕ) : E) * i ^ (2 - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by norm_num)) (pow_ne_zero _ hi0)
  have h2 : ((2 : ℕ) : E) * i ^ (2 - 1) * i′ = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left h3

/-- Helper: derivative of the Möbius generator `τ = (1 + i t) / (1 - i t)` when `t′ = η (1 + t²)`. -/
lemma mobius_deriv_tau {E : Type*} [Field E] [Differential E] [CharZero E]
    (i t ηE : E) (hi : i ^ 2 = -1) (hq0 : 1 - i * t ≠ 0) (ht' : t′ = ηE * (1 + t ^ 2)) :
    ((1 + i * t) / (1 - i * t))′ = (2 * i * ηE) * ((1 + i * t) / (1 - i * t)) := by
  have hi' : i′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hi
  have hp' : (1 + i * t)′ = i * t′ := by
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, hi', smul_zero,
      add_zero, smul_eq_mul]
  have hq' : (1 - i * t)′ = -(i * t′) := by
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz, hi', smul_zero,
      add_zero, smul_eq_mul]
  rw [Derivation.leibniz_div, hp', hq', ht']
  simp only [smul_eq_mul]
  apply mul_left_cancel₀ (pow_ne_zero 2 hq0)
  have h1 : (1 - i * t) ^ 2 * ((1 - i * t)⁻¹ ^ 2 *
      ((1 - i * t) * (i * (ηE * (1 + t ^ 2))) - (1 + i * t) * -(i * (ηE * (1 + t ^ 2))))) =
      (1 - i * t) * (i * (ηE * (1 + t ^ 2))) - (1 + i * t) * -(i * (ηE * (1 + t ^ 2))) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_mul]
  have h2 : (1 - i * t) ^ 2 * (2 * i * ηE * ((1 + i * t) / (1 - i * t))) =
      (1 - i * t) * (2 * i * ηE * (1 + i * t)) := by
    field_simp [hq0]
  rw [h1, h2]
  linear_combination (2 * i * ηE * t ^ 2) * hi

/-- Helper: inverse Möbius formula `t = -i (τ - 1) / (τ + 1)`. -/
lemma mobius_inv_t {E : Type*} [Field E] [CharZero E]
    (i t τ : E) (hi : i ^ 2 = -1) (hq0 : 1 - i * t ≠ 0)
    (hτ : τ = (1 + i * t) / (1 - i * t)) :
    τ + 1 ≠ 0 ∧ t = -i * (τ - 1) / (τ + 1) := by
  have hτ1 : τ + 1 = 2 / (1 - i * t) := by rw [hτ, div_add_one hq0]; ring
  have hτ1_0 : τ + 1 ≠ 0 := by rw [hτ1]; exact div_ne_zero two_ne_zero hq0
  have hsub : τ - 1 = 2 * i * t / (1 - i * t) := by rw [hτ, div_sub_one hq0]; ring
  refine ⟨hτ1_0, ?_⟩
  rw [eq_div_iff hτ1_0, hsub, hτ1]
  apply mul_right_cancel₀ hq0
  have hL : t * (2 / (1 - i * t)) * (1 - i * t) = 2 * t := by
    rw [mul_assoc, div_mul_cancel₀ _ hq0]; ring
  have hR : -i * (2 * i * t / (1 - i * t)) * (1 - i * t) = -(2 * i ^ 2 * t) := by
    rw [mul_assoc, div_mul_cancel₀ _ hq0]; ring
  rw [hL, hR]
  linear_combination (2 * t) * hi

/-- In any extension `M = K(i)` generated by `i` with `i² = −1`, the absence of non-zero
solutions in `K` to the homogeneous coupled systems `u′ = −2 n η v`, `v′ = 2 n η u` excludes
non-zero solutions in `M` to `z′ = 2 n i η z`. -/
lemma no_exp_i_of_hsys {M : Type u} [Field M] [Differential M] [Algebra K M]
    [DifferentialAlgebra K M] [CharZero M] (iM : M) (hi2 : iM ^ 2 = -1)
    (hgenM : ∀ z : M, z ∈ Subfield.closure (Set.range (algebraMap K M) ∪ {iM}))
    (η : K)
    (hsys : ∀ n : ℕ, 0 < n → ∀ u v : K, u′ = -(2 * (n : K) * η * v) →
      v′ = 2 * (n : K) * η * u → u = 0 ∧ v = 0)
    (n : ℕ) (hn : 0 < n) (z : M)
    (hz : z′ = 2 * (n : M) * iM * algebraMap K M η * z) : z = 0 := by
  classical
  have hi' : iM′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hi2
  set φ := algebraMap K M
  have hφd : ∀ a : K, (φ a)′ = φ a′ := fun a ↦ deriv_algebraMap a
  by_cases hmem : iM ∈ Set.range φ
  · obtain ⟨j, hj⟩ := hmem
    have hj2 : j ^ 2 = -1 := φ.injective (by rw [map_pow, hj, map_neg, map_one, hi2])
    have hj' : j′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hj2
    have hcl : Subfield.closure (Set.range φ ∪ {iM}) ≤ φ.fieldRange := by
      rw [Subfield.closure_le]
      rintro w (⟨a, rfl⟩ | hw)
      · exact ⟨a, rfl⟩
      · rw [Set.mem_singleton_iff.mp hw]; exact ⟨j, hj⟩
    obtain ⟨w, rfl⟩ := hcl (hgenM z)
    have hw' : w′ = 2 * (n : K) * j * η * w := by
      apply φ.injective
      rw [← hφd, hz, ← hj]
      simp only [map_mul, map_ofNat, map_natCast]
    have hu : w′ = -(2 * (n : K) * η * (-(j * w))) := by rw [hw']; ring
    have hv : (-(j * w))′ = 2 * (n : K) * η * w := by
      rw [map_neg, Derivation.leibniz, hj', hw']
      simp only [smul_eq_mul]
      linear_combination -(2 * (n : K) * η * w) * hj2
    rw [(hsys n hn w (-(j * w)) hu hv).1, map_zero]
  · have hi2K : iM ^ 2 = φ (-1) := by rw [map_neg, map_one, hi2]
    obtain ⟨v, u, rfl⟩ := quad_decomp iM hi2K hmem hgenM z
    have h1 : (φ v + φ u * iM)′ = φ v′ + φ u′ * iM := by
      rw [map_add, Derivation.leibniz, hφd, hφd, hi']
      simp only [smul_eq_mul, mul_zero]
      ring
    have h2 : 2 * (n : M) * iM * φ η * (φ v + φ u * iM) =
        φ (-(2 * (n : K) * η * u)) + φ (2 * (n : K) * η * v) * iM := by
      simp only [map_neg, map_mul, map_ofNat, map_natCast]
      linear_combination (2 * (n : M) * φ η * φ u) * hi2
    rw [h1, h2] at hz
    obtain ⟨hv, hu⟩ := quad_unique iM hmem hz
    obtain ⟨hv0, hu0⟩ := hsys n hn v u hv hu
    rw [hv0, hu0, map_zero, zero_mul, add_zero]

/-- An element of `IntermediateField.adjoin F {a}` with `a` integral lies in
`Subfield.closure (range (algebraMap F E) ∪ {a})`. -/
lemma adjoin_simple_le_subfield_closure {F E : Type*} [Field F] [Field E] [Algebra F E]
    (a : E) (ha : IsIntegral F a) :
    ∀ z : IntermediateField.adjoin F ({a} : Set E),
      z ∈ Subfield.closure (Set.range (algebraMap F (IntermediateField.adjoin F ({a} : Set E))) ∪
        {⟨a, mem_adjoin_simple_self F a⟩}) := by
  rintro ⟨w, hw⟩
  have hw' : w ∈ (IntermediateField.adjoin F ({a} : Set E)).toSubalgebra := hw
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha.isAlgebraic] at hw'
  induction hw' using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact Subfield.subset_closure (Or.inr rfl)
  | algebraMap r =>
    exact Subfield.subset_closure (Or.inl ⟨r, rfl⟩)
  | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
    have h₁ : y₁ ∈ IntermediateField.adjoin F ({a} : Set E) := by
      rw [← IntermediateField.mem_toSubalgebra,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha.isAlgebraic]
      exact hy₁
    have h₂ : y₂ ∈ IntermediateField.adjoin F ({a} : Set E) := by
      rw [← IntermediateField.mem_toSubalgebra,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha.isAlgebraic]
      exact hy₂
    exact add_mem (ih₁ h₁) (ih₂ h₂)
  | mul y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
    have h₁ : y₁ ∈ IntermediateField.adjoin F ({a} : Set E) := by
      rw [← IntermediateField.mem_toSubalgebra,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha.isAlgebraic]
      exact hy₁
    have h₂ : y₂ ∈ IntermediateField.adjoin F ({a} : Set E) := by
      rw [← IntermediateField.mem_toSubalgebra,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha.isAlgebraic]
      exact hy₂
    exact mul_mem (ih₁ h₁) (ih₂ h₂)

/-- **Transcendence of a tangent monomial**: if the homogeneous coupled systems
`u′ = −2 n η v`, `v′ = 2 n η u` (`n > 0`) have only the zero solution in `K`, then any `t` with
`1 + t² ≠ 0` and `t′ = η (1 + t²)` is transcendental over `K`. -/
theorem tan_monomial {L : Type u} [Field L] [Algebra K L] [Differential L]
    [DifferentialAlgebra K L] [CharZero L]
    (η : K) (_hη : η ≠ 0) (t : L) (ht1 : 1 + t ^ 2 ≠ 0)
    (ht : t′ = algebraMap K L η * (1 + t ^ 2))
    (hsys : ∀ n : ℕ, 0 < n → ∀ u v : K, u′ = -(2 * (n : K) * η * v) →
      v′ = 2 * (n : K) * η * u → u = 0 ∧ v = 0) :
    Transcendental K t := by
  classical
  intro halg
  set Ē := AlgebraicClosure L
  have : CharZero Ē := charZero_of_injective_algebraMap (algebraMap L Ē).injective
  have : DifferentialAlgebra K Ē := ⟨fun k ↦ by
    rw [IsScalarTower.algebraMap_apply K L Ē, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply K L Ē]⟩
  obtain ⟨i, hi⟩ : ∃ i : Ē, i ^ 2 = -1 := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have hi' : i′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hi
  have hint_i : IsIntegral K i :=
    IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hi]; exact isIntegral_one.neg)
  have hMc : DerivClosed (IntermediateField.adjoin K ({i} : Set Ē)) := by
    have h := (derivClosed_bot (F := K) (K := Ē)).adjoin_set {i} (by
      intro w hw; rw [Set.mem_singleton_iff.mp hw, hi']; exact zero_mem _)
    rwa [bot_sup_eq] at h
  set M := IntermediateField.adjoin K ({i} : Set Ē)
  letI : Differential M := differentialOfDerivClosed hMc
  haveI : DifferentialAlgebra M Ē := differentialAlgebra_of_derivClosed hMc
  haveI : DifferentialAlgebra K M := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := Ē) k)⟩
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  set iM : M := ⟨i, mem_adjoin_simple_self K i⟩
  have hiM2 : iM ^ 2 = -1 := Subtype.ext (by change i ^ 2 = -1; exact hi)
  have hgenM := adjoin_simple_le_subfield_closure (F := K) (E := Ē) i hint_i
  set tE : Ē := algebraMap L Ē t
  have htE1 : 1 + tE ^ 2 ≠ 0 := by
    rw [← map_pow, ← map_one (algebraMap L Ē), ← map_add]
    exact (map_ne_zero (algebraMap L Ē)).mpr ht1
  have hpq : (1 + i * tE) * (1 - i * tE) = 1 + tE ^ 2 := by
    linear_combination (-tE ^ 2) * hi
  have hp0 : 1 + i * tE ≠ 0 := fun h0 ↦ htE1 (by rw [← hpq, h0, zero_mul])
  have hq0 : 1 - i * tE ≠ 0 := fun h0 ↦ htE1 (by rw [← hpq, h0, mul_zero])
  set τ : Ē := (1 + i * tE) / (1 - i * tE) with hτdef
  have hτ0 : τ ≠ 0 := div_ne_zero hp0 hq0
  have htE' : tE′ = algebraMap K Ē η * (1 + tE ^ 2) := by
    rw [show tE = algebraMap L Ē t from rfl, deriv_algebraMap, ht, map_mul, map_add, map_one,
      map_pow, ← IsScalarTower.algebraMap_apply K L Ē]
  have hτ' : τ′ = algebraMap M Ē (2 * iM * algebraMap K M η) * τ := by
    change ((1 + i * tE) / (1 - i * tE))′ = (2 * i * algebraMap K Ē η) * ((1 + i * tE) / (1 - i * tE))
    exact mobius_deriv_tau i tE (algebraMap K Ē η) hi hq0 htE'
  have htr_τ : Transcendental M τ := by
    refine transcendental_exponential (2 * iM * algebraMap K M η) hτ0 hτ' fun n hn z hz ↦ ?_
    refine no_exp_i_of_hsys iM hiM2 hgenM η hsys n (Nat.pos_of_ne_zero hn) z ?_
    rw [hz]; ring
  -- `tE` is algebraic over `K`, hence over `M`, making `τ ∈ M⟮tE⟯` algebraic over `M`
  have halg_tE : IsAlgebraic K tE := halg.algHom (IsScalarTower.toAlgHom K L Ē)
  have hint_tM : IsIntegral M tE := (halg_tE.tower_top M).isIntegral
  have halg_Mt : Algebra.IsAlgebraic M (IntermediateField.adjoin M ({tE} : Set Ē)) :=
    IntermediateField.isAlgebraic_adjoin_simple hint_tM
  have hτ_mem : τ ∈ IntermediateField.adjoin M ({tE} : Set Ē) := by
    have hi_mem : i ∈ IntermediateField.adjoin M ({tE} : Set Ē) :=
      (IntermediateField.adjoin M ({tE} : Set Ē)).algebraMap_mem iM
    have ht_mem : tE ∈ IntermediateField.adjoin M ({tE} : Set Ē) := mem_adjoin_simple_self M tE
    exact div_mem (add_mem (one_mem _) (mul_mem hi_mem ht_mem))
      (sub_mem (one_mem _) (mul_mem hi_mem ht_mem))
  have halg_τ : IsAlgebraic M (⟨τ, hτ_mem⟩ : IntermediateField.adjoin M ({tE} : Set Ē)) :=
    Algebra.IsAlgebraic.isAlgebraic _
  exact htr_τ (IntermediateField.isAlgebraic_iff.mp halg_τ)

/-- Evaluating a polynomial at a constant commutes with `mapCoeffs`. -/
lemma deriv_eval₂_const {M : Type*} [Field M] [Differential M] (φ : K →+* M)
    (hφ : ∀ a : K, (φ a)′ = φ a′) (c : M) (hc : c′ = 0) (P : K[X]) :
    (eval₂ φ c P)′ = eval₂ φ c (mapCoeffs P) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [eval₂_add, map_add, ihp, ihq, map_add, eval₂_add]
  | monomial n a =>
    rw [eval₂_monomial, mapCoeffs_monomial, eval₂_monomial]
    cases n with
    | zero => simp [hφ a]
    | succ n =>
      rw [Derivation.leibniz, hφ a, Derivation.leibniz_pow, hc]
      simp only [smul_eq_mul, mul_zero]
      ring

/-- **Normal polynomials of a tangent extension**: every irreducible `p ∈ K[X]` that does not
divide `1 + X²` is normal (`¬ p ∣ implicitDeriv (C η * (1 + X²)) p`). -/
theorem tan_normal (η : K) (_hη : η ≠ 0)
    (hsys : ∀ n : ℕ, 0 < n → ∀ u v : K, u′ = -(2 * (n : K) * η * v) →
      v′ = 2 * (n : K) * η * u → u = 0 ∧ v = 0)
    (p : K[X]) (hp : Irreducible p) (hnot : ¬ p ∣ (1 + X ^ 2)) :
    ¬ p ∣ implicitDeriv (C η * (1 + X ^ 2)) p := by
  classical
  rintro ⟨q, hq⟩
  set d := p.natDegree
  have hd : 0 < d := hp.natDegree_pos
  have hp0 : p ≠ 0 := hp.ne_zero
  -- degree bound on `implicitDeriv (C η * (1 + X²)) p`: at most `d + 1`
  have hdegW : (C η * (1 + X ^ 2 : K[X])).natDegree ≤ 2 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact (natDegree_add_le _ _).trans (by simp)
  have hdegD : (implicitDeriv (C η * (1 + X ^ 2)) p).natDegree ≤ d + 1 := by
    rw [implicitDeriv_apply_eq]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_mapCoeffs_le' p).trans (by omega)) ?_)
    by_cases hdp : derivative p = 0
    · rw [hdp, mul_zero, natDegree_zero]; omega
    · refine natDegree_mul_le.trans ?_
      have hlt := natDegree_derivative_lt hp.natDegree_pos.ne'
      omega
  have hdegq : q.natDegree ≤ 1 := by
    by_cases hq0 : q = 0
    · rw [hq0, natDegree_zero]; omega
    · rw [hq, natDegree_mul hp0 hq0] at hdegD; omega
  have hq_eq : q = C (q.coeff 1) * X + C (q.coeff 0) := by
    ext k
    rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
        mul_zero, add_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  -- leading coefficient comparison at degree `d + 1` gives `q.coeff 1 = d * η`
  have ha : q.coeff 1 = (d : K) * η := by
    have hc := congrArg (fun R : K[X] ↦ R.coeff (d + 1)) hq
    rw [implicitDeriv_apply_eq, coeff_add] at hc
    have hm0 : (mapCoeffs p).coeff (d + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mapCoeffs_le' p) (by omega))
    have hRHS : (p * q).coeff (d + 1) = p.coeff d * q.coeff 1 := by
      conv_lhs => rw [hq_eq]
      rw [mul_add, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C, coeff_mul_C,
        coeff_eq_zero_of_natDegree_lt (show p.natDegree < d + 1 by omega), zero_mul, add_zero]
    rw [hm0, zero_add, hRHS] at hc
    have hW2 : (C η * (1 + X ^ 2) * derivative p).coeff (d + 1) = p.coeff d * ((d : K) * η) := by
      have hexp : C η * (1 + X ^ 2) * derivative p =
          C η * derivative p + C η * (derivative p * X ^ 2) := by ring
      rw [hexp, coeff_add,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by
          rw [natDegree_C, zero_add]; have := natDegree_derivative_le p; omega)),
        zero_add, coeff_C_mul]
      have hidx : d + 1 = (d - 1) + 2 := by omega
      rw [hidx, coeff_mul_X_pow, coeff_derivative]
      have hd' : d - 1 + 1 = d := by omega
      have hcast : ((d - 1 : ℕ) : K) + 1 = (d : K) := by
        exact_mod_cast hd'
      rw [hd', hcast]; ring
    rw [hW2] at hc
    exact mul_left_cancel₀ (show p.coeff d ≠ 0 from hp.ne_zero |> leadingCoeff_ne_zero.mpr) hc.symm
  -- evaluate at `± i` in `M = K(i) ⊆ AlgebraicClosure K`
  set Ē := AlgebraicClosure K
  have : CharZero Ē := charZero_of_injective_algebraMap (algebraMap K Ē).injective
  obtain ⟨i, hi⟩ : ∃ i : Ē, i ^ 2 = -1 := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have hi' : i′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hi
  have hint_i : IsIntegral K i :=
    IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hi]; exact isIntegral_one.neg)
  have hMc : DerivClosed (IntermediateField.adjoin K ({i} : Set Ē)) := by
    have h := (derivClosed_bot (F := K) (K := Ē)).adjoin_set {i} (by
      intro w hw; rw [Set.mem_singleton_iff.mp hw, hi']; exact zero_mem _)
    rwa [bot_sup_eq] at h
  set M := IntermediateField.adjoin K ({i} : Set Ē)
  letI : Differential M := differentialOfDerivClosed hMc
  haveI : DifferentialAlgebra K M := ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := Ē) k)⟩
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  set iM : M := ⟨i, mem_adjoin_simple_self K i⟩
  have hiM2 : iM ^ 2 = -1 := Subtype.ext (by change i ^ 2 = -1; exact hi)
  have hiM' : iM′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hiM2
  have hgenM := adjoin_simple_le_subfield_closure (F := K) (E := Ē) i hint_i
  set φ := algebraMap K M
  have hφd : ∀ c : K, (φ c)′ = φ c′ := fun c ↦ deriv_algebraMap c
  have hroot_ne : ∀ r : M, r ^ 2 = -1 → eval₂ φ r p ≠ 0 := fun r hr2 hr0 ↦ by
    have hint_r : IsIntegral K r :=
      IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hr2]; exact isIntegral_one.neg)
    have hdvd1 : minpoly K r ∣ p := minpoly.dvd K r hr0
    have hdvd2 : minpoly K r ∣ (1 + X ^ 2 : K[X]) :=
      minpoly.dvd K r (by simp [aeval_def, hr2])
    have hassoc : Associated (minpoly K r) p :=
      (minpoly.irreducible hint_r).associated_of_dvd hp hdvd1
    exact hnot (hassoc.symm.dvd.trans hdvd2)
  set α := eval₂ φ iM p
  set β := eval₂ φ (-iM) p
  have hα0 : α ≠ 0 := hroot_ne iM hiM2
  have hβ0 : β ≠ 0 := hroot_ne (-iM) (by rw [neg_sq]; exact hiM2)
  have hα' : α′ = α * ((d : M) * φ η * iM + φ (q.coeff 0)) := by
    rw [deriv_eval₂_const φ hφd iM hiM' p]
    have hev := congrArg (eval₂ φ iM) hq
    rw [implicitDeriv_apply_eq, eval₂_add, eval₂_mul, eval₂_mul, eval₂_add, eval₂_one, eval₂_pow,
      eval₂_X, show (1 : M) + iM ^ 2 = 0 by linear_combination hiM2, mul_zero, zero_mul, add_zero,
      hq_eq, ha] at hev
    simpa [eval₂_mul, eval₂_add, eval₂_C, eval₂_X] using hev
  have hβ' : β′ = β * (-((d : M) * φ η * iM) + φ (q.coeff 0)) := by
    rw [deriv_eval₂_const φ hφd (-iM) (by rw [map_neg, hiM', neg_zero]) p]
    have hev := congrArg (eval₂ φ (-iM)) hq
    rw [implicitDeriv_apply_eq, eval₂_add, eval₂_mul, eval₂_mul, eval₂_add, eval₂_one, eval₂_pow,
      eval₂_X, show (1 : M) + (-iM) ^ 2 = 0 by rw [neg_sq]; linear_combination hiM2,
      mul_zero, zero_mul, add_zero, hq_eq, ha] at hev
    simpa [eval₂_mul, eval₂_add, eval₂_C, eval₂_X, mul_neg] using hev
  have hz' : (α / β)′ = 2 * (d : M) * iM * φ η * (α / β) := by
    rw [Derivation.leibniz_div, hα', hβ']
    simp only [smul_eq_mul]
    field_simp
    ring
  exact div_ne_zero hα0 hβ0 (no_exp_i_of_hsys iM hiM2 hgenM η hsys d hd (α / β) hz')

end Homogeneous

/-! ### Executable Hermite and special-part reduction at `1 + t²` -/

section Hermite

variable {α : Type*}

/-- The special polynomial `1 + X²` as a `GPoly`. -/
def onePlusX2 (O : COps α) : GPoly α := [O.one, O.zero, O.one]

/-- The tangent derivation polynomial `w = η (1 + X²) = [η, 0, η]`. -/
def tanW (O : COps α) (η : α) : GPoly α := [η, O.zero, η]

/-- Power of a `GPoly`. -/
def gpow (O : COps α) (P : GPoly α) : ℕ → GPoly α
  | 0 => [O.one]
  | k + 1 => GPoly.mul O P (gpow O P k)

/-- Divide out powers of `P = 1 + X²` from `D`: returns `(m, D₁)` with `D = P^m * D₁`. -/
def tanSplitLoop (O : COps α) : ℕ → ℕ → GPoly α → ℕ × GPoly α
  | 0, m, cur => (m, cur)
  | fuel + 1, m, cur =>
    let qr := GPoly.divMod O cur (onePlusX2 O)
    if !GPoly.isZero O cur && GPoly.isZero O qr.2 then
      tanSplitLoop O fuel (m + 1) qr.1
    else (m, cur)

/-- Factor `D = (1 + X²)^m * D₁` with `1 + X² ∤ D₁`. -/
def tanSplitP (O : COps α) (D : GPoly α) : ℕ × GPoly α :=
  tanSplitLoop O D.length 0 D

/-- Certificate that `1 + X²` and `D₁` are coprime. -/
def coprime1X2 (O : COps α) (D₁ : GPoly α) : Bool :=
  (GPoly.trim O (GPoly.egcd O (onePlusX2 O) D₁).1).length == 1

/-- Base-`(1 + X²)` expansion of `V` over `(1 + X²)^m`: returns `(P_poly, [(b₁_m, b₂_m), …, (b₁_1, b₂_1)])`
ordered from top pole order `m` down to `1`, so that at any prefix `(b₁, b₂) :: rest` the head term
has denominator `(1 + X²)^{rest.length + 1}`. -/
def tanAdic (O : COps α) : ℕ → GPoly α → GPoly α × List (α × α)
  | 0, V => (V, [])
  | k + 1, V =>
    let qr := GPoly.divMod O V (onePlusX2 O)
    let b₁ := GPoly.coeffAt O qr.2 1
    let b₂ := GPoly.coeffAt O qr.2 0
    let rest := tanAdic O k qr.1
    (rest.1, (b₁, b₂) :: rest.2)

/-- Output of full tangent Hermite + special decomposition. -/
structure TanHermiteOut (α : Type*) where
  gn : GPoly α
  gd : GPoly α
  rem : GPoly α
  sd : GPoly α
  poly : GPoly α
  spec : List (α × α)

/-- Make a non-zero `GPoly` monic, scaling `rem` and `sd` by `(lead (trim sd))⁻¹`. -/
def monicPair (O : COps α) (rem sd : GPoly α) : GPoly α × GPoly α :=
  let ts := GPoly.trim O sd
  let invLc := O.inv (GPoly.lead O ts)
  (GPoly.trim O (GPoly.smul O invLc rem), GPoly.trim O (GPoly.smul O invLc ts))

/-- Executable tangent reduction of `A / D`. -/
def tanReduce (O : COps α) (η : α) (A D : GPoly α) : Option (TanHermiteOut α) :=
  let sp := tanSplitP O D
  let m := sp.1
  let D₁ := sp.2
  if !coprime1X2 O D₁ then none
  else
    let Pm := gpow O (onePlusX2 O) m
    let uv := GPoly.solveBezout O Pm D₁ A
    let w := tanW O η
    let h := GPoly.hermite O w uv.1 D₁
    if !GPoly.hermiteCheck O w uv.1 D₁ h then none
    else
      let qr := GPoly.divMod O h.b h.s
      let mp := monicPair O qr.2 h.s
      let V := GPoly.add O uv.2 (GPoly.mul O qr.1 Pm)
      let ad := tanAdic O m V
      some ⟨h.gn, h.gd, mp.1, mp.2, ad.1, ad.2⟩

/-- Deterministic downward degree sweep reducing `P(t)` (`deg ≤ k + 1`) modulo derivatives in
`t′ = η (1 + t²)` to `a t + c`. -/
def tanPolySweep (O : COps α) (η : α) : ℕ → GPoly α → GPoly α × (α × α)
  | 0, P => ([], (GPoly.coeffAt O P 1, GPoly.coeffAt O P 0))
  | j + 1, P =>
    let p := GPoly.coeffAt O P (j + 2)
    let αc := O.mul p (O.inv (O.mul (O.natCast (j + 1)) η))
    let qStep := GPoly.monomial O (j + 1) αc
    let Pnext := GPoly.sub O
      (GPoly.sub O (GPoly.sub O P (GPoly.monomial O (j + 2) p))
        (GPoly.monomial O (j + 1) (O.deriv αc)))
      (GPoly.monomial O j p)
    let rest := tanPolySweep O η j Pnext
    (GPoly.add O qStep rest.1, rest.2)

/-- Executable polynomial reduction (`δ = 2`) of `P(t)` to `(Q, (a, c))` with `P(t) = Q(t)′ + a t + c`. -/
def tanPolyRed (O : COps α) (η : α) (P : GPoly α) : GPoly α × (α × α) :=
  tanPolySweep O η P.length P

/-- Executable computation of the nonlinear `deg w = 2` residue trace shift
`((X * r * ∂s) %ₘ s).coeff (deg s − 1)` for monic `s`. -/
def tanResShiftCode (O : COps α) (r s : GPoly α) : α :=
  let ts := GPoly.trim O s
  if ts.length ≤ 1 then O.zero
  else
    let num := GPoly.mul O (GPoly.mul O [O.zero, O.one] r) (GPoly.derivX O s)
    let rem := (GPoly.divMod O num s).2
    GPoly.coeffAt O rem (ts.length - 2)

section Model

variable {K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

lemma sem_coeffAt' (p : GPoly α) (k : ℕ) : M.sem (GPoly.coeffAt O p k) = (GPoly.toPoly M p).coeff k := by
  rw [GPoly.coeff_toPoly, GPoly.coeffAt]
  by_cases hk : k < p.length
  · rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simpa using hk),
      M.sem_zero]

lemma toPoly_onePlusX2 : GPoly.toPoly M (onePlusX2 O) = 1 + X ^ 2 := by
  simp only [onePlusX2, GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_one, M.sem_zero, C_1, C_0]
  ring

lemma toPoly_tanW (η : α) : GPoly.toPoly M (tanW O η) = C (M.sem η) * (1 + X ^ 2) := by
  simp only [tanW, GPoly.toPoly_cons, GPoly.toPoly_nil, M.sem_zero, C_0]
  ring

lemma toPoly_gpow (P : GPoly α) : ∀ k : ℕ, GPoly.toPoly M (gpow O P k) = GPoly.toPoly M P ^ k
  | 0 => by simp [gpow, GPoly.toPoly_cons, M.sem_one]
  | k + 1 => by rw [gpow, GPoly.toPoly_mul, toPoly_gpow P k, pow_succ']

lemma onePlusX2_ne_zero : (1 + X ^ 2 : K[X]) ≠ 0 := by
  intro h0
  have := congrArg (fun p : K[X] ↦ p.coeff 0) h0
  simp at this

lemma natDegree_onePlusX2 : (1 + X ^ 2 : K[X]).natDegree = 2 := by
  rw [add_comm, ← C_1, natDegree_add_C, natDegree_X_pow]

lemma degree_onePlusX2 : (1 + X ^ 2 : K[X]).degree = 2 := by
  rw [degree_eq_natDegree onePlusX2_ne_zero, natDegree_onePlusX2]; rfl

lemma tanSplitLoop_spec : ∀ (fuel m : ℕ) (cur : GPoly α),
    GPoly.toPoly M (gpow O (onePlusX2 O) m) * GPoly.toPoly M cur =
      GPoly.toPoly M (gpow O (onePlusX2 O) (tanSplitLoop O fuel m cur).1) *
        GPoly.toPoly M (tanSplitLoop O fuel m cur).2
  | 0, m, cur => rfl
  | fuel + 1, m, cur => by
    unfold tanSplitLoop
    dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', GPoly.isZero_iff M] at h
      have hdm := GPoly.divMod_spec M cur (onePlusX2 O)
      rw [h.2, add_zero] at hdm
      rw [← tanSplitLoop_spec fuel (m + 1) (GPoly.divMod O cur (onePlusX2 O)).1,
        toPoly_gpow M, toPoly_gpow M, pow_succ, hdm]
      ring
    · rfl

lemma tanSplitP_spec (D : GPoly α) :
    GPoly.toPoly M D =
      (1 + X ^ 2) ^ (tanSplitP O D).1 * GPoly.toPoly M (tanSplitP O D).2 := by
  have h := tanSplitLoop_spec M D.length 0 D
  rw [toPoly_gpow M, pow_zero, one_mul, toPoly_gpow M, toPoly_onePlusX2 M] at h
  exact h

/-- When `D ≠ 0`, `tanSplitP O D` stops only when `1 + X² ∤ D₁`. -/
lemma tanSplitLoop_not_dvd : ∀ (fuel m : ℕ) (cur : GPoly α),
    GPoly.toPoly M cur ≠ 0 → (GPoly.toPoly M cur).natDegree < fuel →
    ¬ (1 + X ^ 2 : K[X]) ∣ GPoly.toPoly M (tanSplitLoop O fuel m cur).2
  | 0, _, cur, _, hdeg => absurd hdeg (Nat.not_lt_zero _)
  | fuel + 1, m, cur, hcur0, hdeg => by
    unfold tanSplitLoop
    dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', GPoly.isZero_iff M] at h
      have hdm := GPoly.divMod_spec M cur (onePlusX2 O)
      rw [h.2, add_zero, toPoly_onePlusX2 M] at hdm
      have hq0 : GPoly.toPoly M (GPoly.divMod O cur (onePlusX2 O)).1 ≠ 0 :=
        fun h0 ↦ hcur0 (by rw [hdm, h0, zero_mul])
      have hqd : (GPoly.toPoly M (GPoly.divMod O cur (onePlusX2 O)).1).natDegree < fuel := by
        have hm := natDegree_mul hq0 onePlusX2_ne_zero
        rw [← hdm, natDegree_onePlusX2] at hm
        omega
      exact tanSplitLoop_not_dvd fuel (m + 1) _ hq0 hqd
    · intro hdvd
      have hcur_f : GPoly.isZero O cur = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hcur0 ((GPoly.isZero_iff M _).mp ht)
      have hrem0 : GPoly.toPoly M (GPoly.divMod O cur (onePlusX2 O)).2 = 0 := by
        refine GPoly.divMod_exact M cur (onePlusX2 O) ?_ ?_
        · rw [toPoly_onePlusX2 M]; exact onePlusX2_ne_zero
        · rwa [toPoly_onePlusX2 M]
      have hrem_t : GPoly.isZero O (GPoly.divMod O cur (onePlusX2 O)).2 = true :=
        (GPoly.isZero_iff M _).mpr hrem0
      exact h (by simp [hcur_f, hrem_t])

lemma tanSplitP_not_dvd (D : GPoly α) (hD0 : GPoly.toPoly M D ≠ 0) :
    ¬ (1 + X ^ 2 : K[X]) ∣ GPoly.toPoly M (tanSplitP O D).2 := by
  have hlt : (GPoly.toPoly M D).natDegree < D.length := by
    have ht : GPoly.trim O D ≠ [] := fun h0 ↦ hD0 ((GPoly.trim_eq_nil_iff M D).mp h0)
    obtain ⟨hd, -, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil M ht
    have hle := GPoly.length_trim_le (O := O) D
    have hpos := List.length_pos_of_ne_nil ht
    omega
  exact tanSplitLoop_not_dvd M D.length 0 D hD0 hlt

lemma coprime1X2_sound {D₁ : GPoly α} (h : coprime1X2 O D₁ = true) :
    IsCoprime (1 + X ^ 2 : K[X]) (GPoly.toPoly M D₁) := by
  rw [coprime1X2, beq_iff_eq] at h
  have hne : GPoly.trim O (GPoly.egcd O (onePlusX2 O) D₁).1 ≠ [] :=
    fun h0 ↦ by simp [h0] at h
  obtain ⟨hdeg, -, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil M hne
  have hdeg0 : (GPoly.toPoly M (GPoly.egcd O (onePlusX2 O) D₁).1).natDegree = 0 := by omega
  have hg0 : GPoly.toPoly M (GPoly.egcd O (onePlusX2 O) D₁).1 ≠ 0 :=
    fun h0 ↦ hne ((GPoly.trim_eq_nil_iff M _).mpr h0)
  obtain ⟨γ, hγ⟩ : ∃ γ : K, GPoly.toPoly M (GPoly.egcd O (onePlusX2 O) D₁).1 = C γ :=
    ⟨_, eq_C_of_natDegree_eq_zero hdeg0⟩
  have hγ0 : γ ≠ 0 := fun h0 ↦ hg0 (by rw [hγ, h0, C_0])
  have hbez := GPoly.egcd_spec M (onePlusX2 O) D₁
  rw [hγ, toPoly_onePlusX2 M] at hbez
  refine ⟨C γ⁻¹ * GPoly.toPoly M (GPoly.egcd O (onePlusX2 O) D₁).2.1,
    C γ⁻¹ * GPoly.toPoly M (GPoly.egcd O (onePlusX2 O) D₁).2.2, ?_⟩
  have h1 : C γ⁻¹ * C γ = (1 : K[X]) := by rw [← C_mul, inv_mul_cancel₀ hγ0, C_1]
  linear_combination C γ⁻¹ * hbez + h1

/-- If `-1` is not a square in `K`, then `1 + X²` is irreducible over `K`. -/
lemma irred_one_add_X_sq [CharZero K] (hno_i : ∀ a : K, a ^ 2 ≠ -1) :
    Irreducible (1 + X ^ 2 : K[X]) := by
  have hdeg : (1 + X ^ 2 : K[X]).natDegree = 2 := natDegree_onePlusX2
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun f g hfg ↦ ?_⟩
  have hf0 : f ≠ 0 := fun h0 ↦ onePlusX2_ne_zero (by rw [hfg, h0, zero_mul])
  have hg0 : g ≠ 0 := fun h0 ↦ onePlusX2_ne_zero (by rw [hfg, h0, mul_zero])
  have hsum : f.natDegree + g.natDegree = 2 := by rw [← natDegree_mul hf0 hg0, ← hfg, hdeg]
  rcases Nat.eq_zero_or_pos f.natDegree with hfz | hfp
  · exact Or.inl (by rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hf0, hfz]; rfl)
  · rcases Nat.eq_zero_or_pos g.natDegree with hgz | hgp
    · exact Or.inr (by rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hg0, hgz]; rfl)
    · exfalso
      have hf1 : f.natDegree = 1 := by omega
      have hflc : f.coeff 1 ≠ 0 := by rw [← hf1]; exact leadingCoeff_ne_zero.mpr hf0
      have hfeq : f = C (f.coeff 1) * X + C (f.coeff 0) := by
        ext k
        rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
        rcases k with _ | _ | k
        · simp
        · simp
        · rw [if_neg (by omega), if_neg (by omega), mul_zero, add_zero]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
      set r : K := -(f.coeff 0 / f.coeff 1)
      have hfr : f.eval r = 0 := by
        rw [hfeq, eval_add, eval_mul, eval_C, eval_X, eval_C]
        simp only [r]
        field_simp [hflc]
        ring
      have h1r : (1 + X ^ 2 : K[X]).eval r = 0 := by rw [hfg, eval_mul, hfr, zero_mul]
      simp only [eval_add, eval_one, eval_pow, eval_X] at h1r
      exact hno_i r (by linear_combination h1r)

/-- Completeness of `coprime1X2` when `1 + X²` is coprime to `D₁`. -/
lemma coprime1X2_complete (hcop : IsCoprime (1 + X ^ 2 : K[X]) (GPoly.toPoly M D₁)) :
    coprime1X2 O D₁ = true := by
  rw [← toPoly_onePlusX2 M] at hcop
  obtain ⟨hga, hgb⟩ := GPoly.egcd_dvd M (onePlusX2 O) D₁
  have hunit : IsUnit (GPoly.toPoly M (GPoly.egcd O (onePlusX2 O) D₁).1) := by
    obtain ⟨u, v, huv⟩ := hcop
    exact isUnit_of_dvd_one (huv ▸ dvd_add (Dvd.dvd.mul_left hga u) (Dvd.dvd.mul_left hgb v))
  have hne : GPoly.trim O (GPoly.egcd O (onePlusX2 O) D₁).1 ≠ [] := fun h' ↦
    hunit.ne_zero ((GPoly.trim_eq_nil_iff M _).mp h')
  obtain ⟨hdeg, -, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil M hne
  have hpos := List.length_pos_of_ne_nil hne
  rw [coprime1X2, beq_iff_eq]
  have h0 := natDegree_eq_zero_of_isUnit hunit
  omega

/-- Field-level value of a descending list `[(b₁_m, b₂_m), …, (b₁_1, b₂_1)]` of special pole
coefficients at `t : L`. -/
noncomputable def evalSpecF {F₀ L : Type*} [Field F₀] [Field L] [Algebra F₀ L] (t : L) :
    List (F₀ × F₀) → L
  | [] => 0
  | (b₁, b₂) :: rest =>
    (algebraMap F₀ L b₁ * t + algebraMap F₀ L b₂) / (1 + t ^ 2) ^ (rest.length + 1) +
      evalSpecF t rest

/-- Code-level value of a descending list of special pole coefficients at `t : L`. -/
noncomputable def evalSpec {L : Type*} [Field L] [Algebra K L] (M : CField α K O) (t : L)
    (spec : List (α × α)) : L :=
  evalSpecF t (spec.map fun p ↦ (M.sem p.1, M.sem p.2))

@[simp]
lemma evalSpec_nil {L : Type*} [Field L] [Algebra K L] (t : L) :
    evalSpec M t [] = 0 := rfl

@[simp]
lemma evalSpec_cons {L : Type*} [Field L] [Algebra K L] (t : L) (b₁ b₂ : α) (rest : List (α × α)) :
    evalSpec M t ((b₁, b₂) :: rest) =
      (algebraMap K L (M.sem b₁) * t + algebraMap K L (M.sem b₂)) /
        (1 + t ^ 2) ^ (rest.length + 1) + evalSpec M t rest := by
  simp [evalSpec, evalSpecF]

lemma tanAdic_length : ∀ (m : ℕ) (V : GPoly α), (tanAdic O m V).2.length = m
  | 0, _ => rfl
  | k + 1, V => by
    simp only [tanAdic, List.length_cons]
    rw [tanAdic_length k]

lemma tanAdic_spec {L : Type*} [Field L] [Algebra K L] (t : L) (ht1 : 1 + t ^ 2 ≠ 0) :
    ∀ (m : ℕ) (V : GPoly α),
      aeval t (GPoly.toPoly M V) / (1 + t ^ 2) ^ m =
        aeval t (GPoly.toPoly M (tanAdic O m V).1) + evalSpec M t (tanAdic O m V).2
  | 0, V => by simp [tanAdic]
  | k + 1, V => by
    unfold tanAdic
    dsimp only
    set qr := GPoly.divMod O V (onePlusX2 O)
    have hP0 : GPoly.toPoly M (onePlusX2 O) ≠ 0 := by
      rw [toPoly_onePlusX2 M]; exact onePlusX2_ne_zero
    have hdm := GPoly.divMod_spec M V (onePlusX2 O)
    have hdeg := GPoly.divMod_degree_lt M V (onePlusX2 O) hP0
    rw [toPoly_onePlusX2 M, degree_onePlusX2] at hdeg
    have hrem_eq : GPoly.toPoly M qr.2 =
        C (M.sem (GPoly.coeffAt O qr.2 1)) * X + C (M.sem (GPoly.coeffAt O qr.2 0)) := by
      rw [sem_coeffAt' M, sem_coeffAt' M]
      ext j
      rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
      rcases j with _ | _ | j
      · simp
      · simp
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
          mul_zero, add_zero]
        by_cases hr0 : GPoly.toPoly M qr.2 = 0
        · rw [hr0, coeff_zero]
        · rw [degree_eq_natDegree hr0] at hdeg
          have hlt : (GPoly.toPoly M qr.2).natDegree < 2 := by exact_mod_cast hdeg
          exact coeff_eq_zero_of_natDegree_lt (by omega)
    have ih := tanAdic_spec t ht1 k qr.1
    rw [evalSpec_cons, tanAdic_length k qr.1]
    have hV : aeval t (GPoly.toPoly M V) =
        aeval t (GPoly.toPoly M qr.1) * (1 + t ^ 2) +
          (algebraMap K L (M.sem (GPoly.coeffAt O qr.2 1)) * t +
            algebraMap K L (M.sem (GPoly.coeffAt O qr.2 0))) := by
      rw [hdm, toPoly_onePlusX2 M, hrem_eq]
      simp only [qr, map_add, map_mul, map_one, map_pow, aeval_C, aeval_X]
    have hpk : (1 + t ^ 2) ^ k ≠ 0 := pow_ne_zero k ht1
    have hdiv : aeval t (GPoly.toPoly M V) / (1 + t ^ 2) ^ (k + 1) =
        aeval t (GPoly.toPoly M qr.1) / (1 + t ^ 2) ^ k +
          (algebraMap K L (M.sem (GPoly.coeffAt O qr.2 1)) * t +
            algebraMap K L (M.sem (GPoly.coeffAt O qr.2 0))) / (1 + t ^ 2) ^ (k + 1) := by
      rw [hV, pow_succ]
      field_simp [ht1, hpk]
      ring
    rw [hdiv, ih]
    ring

lemma monicPair_spec (rem sd : GPoly α) (hs0 : GPoly.toPoly M sd ≠ 0) :
    (GPoly.toPoly M (monicPair O rem sd).2).Monic ∧
    (∃ c : K, c ≠ 0 ∧
      GPoly.toPoly M (monicPair O rem sd).1 = C c * GPoly.toPoly M rem ∧
      GPoly.toPoly M (monicPair O rem sd).2 = C c * GPoly.toPoly M sd) := by
  have hts : GPoly.trim O sd ≠ [] := fun h0 ↦ hs0 ((GPoly.trim_eq_nil_iff M sd).mp h0)
  obtain ⟨hd, hlc, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil M hts
  have hlead : M.sem (GPoly.lead O (GPoly.trim O sd)) = (GPoly.toPoly M sd).leadingCoeff := by
    rw [leadingCoeff, hd, hlc]
  have hlc0' : (GPoly.toPoly M sd).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hs0
  set c := (GPoly.toPoly M sd).leadingCoeff⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero hlc0'
  have hsem : M.sem (O.inv (GPoly.lead O (GPoly.trim O sd))) = c := by rw [M.sem_inv, hlead]
  have h1 : GPoly.toPoly M (monicPair O rem sd).1 = C c * GPoly.toPoly M rem := by
    simp only [monicPair, GPoly.toPoly_trim, GPoly.toPoly_smul]
    rw [hsem]
  have h2 : GPoly.toPoly M (monicPair O rem sd).2 = C c * GPoly.toPoly M sd := by
    simp only [monicPair, GPoly.toPoly_trim, GPoly.toPoly_smul]
    rw [hsem]
  refine ⟨?_, c, hc0, h1, h2⟩
  rw [Monic, h2, leadingCoeff_mul, leadingCoeff_C]
  exact inv_mul_cancel₀ hlc0'

/-- **`tan_hermite` (`tanReduce` soundness)**: executable Hermite and `(1 + t²)`-special reduction
of any rational function `A(t)/D(t)` in a transcendental tangent extension `t′ = η (1 + t²)`. -/
theorem tan_hermite {L : Type*} [Field L] [Algebra K L] [Differential L]
    [DifferentialAlgebra K L] [CharZero K] [CharZero L]
    (ηc : α) (t : L) (htr : Transcendental K t)
    (ht : t′ = algebraMap K L (M.sem ηc) * (1 + t ^ 2))
    (A D : GPoly α) (hD0 : GPoly.toPoly M D ≠ 0) (out : TanHermiteOut α)
    (hout : tanReduce O ηc A D = some out) :
    let Sd := GPoly.toPoly M out.sd
    let Rem := GPoly.toPoly M out.rem
    Sd.Monic ∧ Squarefree Sd ∧ IsCoprime (1 + X ^ 2) Sd ∧ Rem.degree < Sd.degree ∧
    aeval t Sd ≠ 0 ∧
    ∃ g : L, g ∈ K⟮t⟯ ∧
      aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
        g′ + aeval t Rem / aeval t Sd +
          evalSpec M t out.spec + aeval t (GPoly.toPoly M out.poly) := by
  classical
  unfold tanReduce at hout
  dsimp only at hout
  split_ifs at hout with hcop_f hchk_f
  set sp := tanSplitP O D
  set m := sp.1
  set D₁ := sp.2
  have hcop : IsCoprime (1 + X ^ 2 : K[X]) (GPoly.toPoly M D₁) :=
    coprime1X2_sound M (by simpa using hcop_f)
  have hchk : GPoly.hermiteCheck O (tanW O ηc)
      (GPoly.solveBezout O (gpow O (onePlusX2 O) m) D₁ A).1 D₁
      (GPoly.hermite O (tanW O ηc) (GPoly.solveBezout O (gpow O (onePlusX2 O) m) D₁ A).1 D₁) =
      true := by simpa using hchk_f
  obtain rfl := (Option.some.inj hout).symm
  dsimp only
  have hDsp := tanSplitP_spec M D
  have hD₁0 : GPoly.toPoly M D₁ ≠ 0 := fun h0 ↦ hD0 (by rw [hDsp, h0, mul_zero])
  have hw : t′ = aeval t (GPoly.toPoly M (tanW O ηc)) := by
    rw [toPoly_tanW M, map_mul, aeval_C, map_add, map_one, map_pow, aeval_X, ht]
  letI := algebraAdjoinSimple (F := K) t
  letI : Differential K[X] := polynomialOfDeriv (GPoly.toPoly M (tanW O ηc))
  letI : Differential K⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
  haveI : IsFractionRing K[X] K⟮t⟯ := isFractionRing_adjoin_simple t htr
  haveI : DifferentialAlgebra K[X] K⟮t⟯ := differentialAlgebra_adjoin_simple t _ hw
  have hinjt : ∀ P : K[X], aeval t P = 0 → P = 0 := fun P h ↦ transcendental_iff.mp htr P h
  have ht1 : 1 + t ^ 2 ≠ 0 := fun h0 ↦ onePlusX2_ne_zero (hinjt (1 + X ^ 2) (by
    simpa [map_add, map_one, map_pow, aeval_X] using h0))
  set Pm := gpow O (onePlusX2 O) m
  set uv := GPoly.solveBezout O Pm D₁ A
  set h := GPoly.hermite O (tanW O ηc) uv.1 D₁
  obtain ⟨hid, hsq0⟩ := GPoly.hermiteCheck_sound_in (L := K⟮t⟯) M (tanW O ηc) uv.1 D₁ h
    (fun _ ↦ rfl) hchk
  have hs0 : GPoly.toPoly M h.s ≠ 0 := hsq0.ne_zero
  have hsdvd := GPoly.hermite_s_dvd M (tanW O ηc) uv.1 D₁ hD₁0
  set qr := GPoly.divMod O h.b h.s
  obtain ⟨hmon, c, hc0, hrem_c, hsd_c⟩ := monicPair_spec M qr.2 h.s hs0
  have hu_c : IsUnit (C c : K[X]) := isUnit_C.mpr hc0.isUnit
  have hsq : Squarefree (GPoly.toPoly M (monicPair O qr.2 h.s).2) := by
    rw [hsd_c]
    exact (squarefree_mul_iff).mpr ⟨hu_c.isRelPrime_left, hu_c.squarefree, hsq0⟩
  have hcop_sd : IsCoprime (1 + X ^ 2) (GPoly.toPoly M (monicPair O qr.2 h.s).2) := by
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨q, hq⟩ := hsdvd
    rw [hsd_c]
    refine ⟨u, C c⁻¹ * (v * q), ?_⟩
    have hc1 : C c⁻¹ * C c = (1 : K[X]) := by rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    have hq' : GPoly.toPoly M D₁ = GPoly.toPoly M h.s * q := hq
    rw [hq'] at huv
    linear_combination huv + v * q * GPoly.toPoly M h.s * hc1
  have hdeg_rem : (GPoly.toPoly M (monicPair O qr.2 h.s).1).degree <
      (GPoly.toPoly M (monicPair O qr.2 h.s).2).degree := by
    rw [hrem_c, hsd_c, degree_C_mul hc0, degree_C_mul hc0]
    exact GPoly.divMod_degree_lt M h.b h.s hs0
  have hst : aeval t (GPoly.toPoly M (monicPair O qr.2 h.s).2) ≠ 0 :=
    fun h0 ↦ hsq.ne_zero (hinjt _ h0)
  refine ⟨hmon, hsq, hcop_sd, hdeg_rem, hst, ?_⟩
  set gK : K⟮t⟯ := algebraMap K[X] K⟮t⟯ (GPoly.toPoly M h.gn) /
    algebraMap K[X] K⟮t⟯ (GPoly.toPoly M h.gd)
  refine ⟨(gK : L), gK.2, ?_⟩
  have hφ : ∀ P : K[X], ((algebraMap K[X] K⟮t⟯ P : K⟮t⟯) : L) = aeval t P :=
    fun P ↦ algebraMap_adjoinSimple t P
  have hidL : aeval t (GPoly.toPoly M uv.1) / aeval t (GPoly.toPoly M D₁) =
      (gK : L)′ + aeval t (GPoly.toPoly M h.b) / aeval t (GPoly.toPoly M h.s) := by
    have := congrArg Subtype.val hid
    simp only [IntermediateField.coe_div, IntermediateField.coe_add, hφ] at this
    exact this
  have hbez := GPoly.solveBezout_spec M Pm D₁ A hD₁0 (by
    rw [toPoly_gpow M, toPoly_onePlusX2 M]; exact hcop.pow_left)
  have hPm : aeval t (GPoly.toPoly M Pm) = (1 + t ^ 2) ^ m := by
    rw [toPoly_gpow M, toPoly_onePlusX2 M]
    simp only [map_pow, map_add, map_one, aeval_X]
  have hD₁t : aeval t (GPoly.toPoly M D₁) ≠ 0 := fun h0 ↦ hD₁0 (hinjt _ h0)
  have hPmt : (1 + t ^ 2) ^ m ≠ 0 := pow_ne_zero m ht1
  have hsplit : aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
      aeval t (GPoly.toPoly M uv.1) / aeval t (GPoly.toPoly M D₁) +
        aeval t (GPoly.toPoly M uv.2) / (1 + t ^ 2) ^ m := by
    have hAe := congrArg (aeval t) hbez
    simp only [map_add, map_mul, hPm] at hAe
    have hDe : aeval t (GPoly.toPoly M D) = (1 + t ^ 2) ^ m * aeval t (GPoly.toPoly M D₁) := by
      rw [hDsp]; simp only [D₁, m, sp, map_mul, map_pow, map_add, map_one, aeval_X]
    rw [← hAe, hDe]
    dsimp only [uv]
    field_simp [hPmt, hD₁t]
  have hst0 : aeval t (GPoly.toPoly M h.s) ≠ 0 := fun h0 ↦ hs0 (hinjt _ h0)
  have hdm_b := GPoly.divMod_spec M h.b h.s
  have hb_split : aeval t (GPoly.toPoly M h.b) / aeval t (GPoly.toPoly M h.s) =
      aeval t (GPoly.toPoly M qr.1) +
        aeval t (GPoly.toPoly M (monicPair O qr.2 h.s).1) /
          aeval t (GPoly.toPoly M (monicPair O qr.2 h.s).2) := by
    have hbe := congrArg (aeval t) hdm_b
    simp only [map_add, map_mul] at hbe
    rw [hbe, hrem_c, hsd_c]
    simp only [qr, map_mul, aeval_C]
    have hct : algebraMap K L c ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hc0
    field_simp [hst0, hct]
  set V := GPoly.add O uv.2 (GPoly.mul O qr.1 Pm)
  have hV_eq : aeval t (GPoly.toPoly M V) / (1 + t ^ 2) ^ m =
      aeval t (GPoly.toPoly M uv.2) / (1 + t ^ 2) ^ m + aeval t (GPoly.toPoly M qr.1) := by
    simp only [V, GPoly.toPoly_add, GPoly.toPoly_mul, map_add, map_mul, hPm]
    field_simp
  have had := tanAdic_spec M t ht1 m V
  rw [hsplit, hidL, hb_split]
  linear_combination had - hV_eq

/-- **Completeness of `tanReduce`** whenever `-1` is not a square in `K` and all irreducibles
not dividing `1 + X²` are normal. -/
theorem tanReduce_complete [CharZero K] (ηc : α) (A D : GPoly α)
    (hD0 : GPoly.toPoly M D ≠ 0) (hno_i : ∀ a : K, a ^ 2 ≠ -1)
    (hnormal : ∀ p : K[X], Irreducible p → ¬ p ∣ (1 + X ^ 2) →
      ¬ p ∣ implicitDeriv (C (M.sem ηc) * (1 + X ^ 2)) p) :
    (tanReduce O ηc A D).isSome = true := by
  unfold tanReduce
  set sp := tanSplitP O D
  set m := sp.1
  set D₁ := sp.2
  have hD₁0 : GPoly.toPoly M D₁ ≠ 0 := fun h0 ↦ hD0 (by rw [tanSplitP_spec M D, h0, mul_zero])
  have hirr := irred_one_add_X_sq hno_i
  have hnot := tanSplitP_not_dvd M D hD0
  have hcop : IsCoprime (1 + X ^ 2 : K[X]) (GPoly.toPoly M D₁) :=
    hirr.coprime_iff_not_dvd.mpr hnot
  have hcop_t : coprime1X2 O D₁ = true := coprime1X2_complete M hcop
  have hnorm_D₁ : ∀ p : K[X], Irreducible p → p ∣ GPoly.toPoly M D₁ →
      ¬ p ∣ implicitDeriv (GPoly.toPoly M (tanW O ηc)) p := by
    intro p hp hpd
    rw [toPoly_tanW M]
    refine hnormal p hp fun hp1 ↦ hp.not_isUnit (hcop.isUnit_of_dvd' hp1 hpd)
  have hchk_t := GPoly.hermiteCheck_hermite M (tanW O ηc)
    (GPoly.solveBezout O (gpow O (onePlusX2 O) m) D₁ A).1 D₁ hnorm_D₁ hD₁0
  simp [D₁, m, sp, hcop_t, hchk_t]

lemma tanPolySweep_spec {L : Type*} [Field L] [Algebra K L] [Differential L]
    [DifferentialAlgebra K L] [CharZero K] [CharZero L]
    (ηc : α) (hη : M.sem ηc ≠ 0) (t : L)
    (ht : t′ = algebraMap K L (M.sem ηc) * (1 + t ^ 2)) :
    ∀ (k : ℕ) (P : GPoly α),
      (∀ m : ℕ, k + 1 < m → (GPoly.toPoly M P).coeff m = 0) →
      aeval t (GPoly.toPoly M P) =
        (aeval t (GPoly.toPoly M (tanPolySweep O ηc k P).1))′ +
          (algebraMap K L (M.sem (tanPolySweep O ηc k P).2.1) * t +
            algebraMap K L (M.sem (tanPolySweep O ηc k P).2.2))
  | 0, P, hdeg => by
    unfold tanPolySweep
    have hPeq : GPoly.toPoly M P =
        C (M.sem (GPoly.coeffAt O P 1)) * X + C (M.sem (GPoly.coeffAt O P 0)) := by
      rw [sem_coeffAt' M, sem_coeffAt' M]
      ext m
      rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
      rcases m with _ | _ | m
      · simp
      · simp
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
          mul_zero, add_zero]
        exact hdeg (m + 2) (by omega)
    rw [hPeq, GPoly.toPoly_nil]
    simp only [map_zero, zero_add, map_add, map_mul, aeval_C, aeval_X]
  | j + 1, P, hdeg => by
    unfold tanPolySweep
    dsimp only
    set p := GPoly.coeffAt O P (j + 2)
    set αc := O.mul p (O.inv (O.mul (O.natCast (j + 1)) ηc))
    set qStep := GPoly.monomial O (j + 1) αc
    set Pnext := GPoly.sub O
      (GPoly.sub O (GPoly.sub O P (GPoly.monomial O (j + 2) p))
        (GPoly.monomial O (j + 1) (O.deriv αc)))
      (GPoly.monomial O j p)
    have hdeg_next : ∀ m : ℕ, j + 1 < m → (GPoly.toPoly M Pnext).coeff m = 0 := by
      intro m hm
      simp only [Pnext, GPoly.toPoly_sub, GPoly.toPoly_monomial, coeff_sub, coeff_C_mul_X_pow]
      rcases eq_or_lt_of_le (show j + 2 ≤ m by omega) with rfl | hgt
      · simp [p, sem_coeffAt' M]
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_right_iff.mpr fun h ↦ by omega, hdeg m (by omega)]
        ring
    have ih := tanPolySweep_spec ηc hη t ht j Pnext hdeg_next
    have hj1 : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hα_mul : M.sem αc * (((j + 1 : ℕ) : K) * M.sem ηc) = M.sem p := by
      simp only [αc, M.sem_mul, M.sem_inv, M.sem_natCast]
      exact inv_mul_cancel_right₀ (mul_ne_zero hj1 hη) (M.sem p)
    have hq_deriv : (aeval t (GPoly.toPoly M qStep))′ =
        algebraMap K L (M.sem (O.deriv αc)) * t ^ (j + 1) +
          algebraMap K L (M.sem p) * t ^ (j + 2) +
          algebraMap K L (M.sem p) * t ^ j := by
      rw [GPoly.toPoly_monomial, map_mul, aeval_C, map_pow, aeval_X,
        Derivation.leibniz, deriv_algebraMap, Derivation.leibniz_pow, ht, M.sem_deriv]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      have hαL : algebraMap K L (M.sem αc) * (((j + 1 : ℕ) : L) * algebraMap K L (M.sem ηc)) =
          algebraMap K L (M.sem p) := by
        have := congrArg (algebraMap K L) hα_mul
        simpa only [map_mul, map_natCast] using this
      linear_combination (t ^ (j + 2) + t ^ j) * hαL
    have hP_rel : aeval t (GPoly.toPoly M P) =
        aeval t (GPoly.toPoly M Pnext) +
          (algebraMap K L (M.sem (O.deriv αc)) * t ^ (j + 1) +
            algebraMap K L (M.sem p) * t ^ (j + 2) +
            algebraMap K L (M.sem p) * t ^ j) := by
      simp only [Pnext, GPoly.toPoly_sub, GPoly.toPoly_monomial, map_sub, map_mul, aeval_C,
        map_pow, aeval_X]
      ring
    rw [hP_rel, ih, GPoly.toPoly_add, map_add, map_add, hq_deriv]
    ring

/-- **`tanPolyRed_spec`**: executable degree reduction of `P(t)` to `Q(t)′ + (a t + c)`. -/
theorem tanPolyRed_spec {L : Type*} [Field L] [Algebra K L] [Differential L]
    [DifferentialAlgebra K L] [CharZero K] [CharZero L]
    (ηc : α) (hη : M.sem ηc ≠ 0) (t : L)
    (ht : t′ = algebraMap K L (M.sem ηc) * (1 + t ^ 2)) (P : GPoly α) :
    aeval t (GPoly.toPoly M P) =
      (aeval t (GPoly.toPoly M (tanPolyRed O ηc P).1))′ +
        (algebraMap K L (M.sem (tanPolyRed O ηc P).2.1) * t +
          algebraMap K L (M.sem (tanPolyRed O ηc P).2.2)) := by
  refine tanPolySweep_spec M ηc hη t ht P.length P fun m hm ↦ ?_
  rw [← sem_coeffAt' M, GPoly.coeffAt, List.getD_eq_default P O.zero (by omega), M.sem_zero]

end Model

end Hermite

/-! ### The Rothstein–Trager residue test at the normal part of a tangent step -/

section Residue

/-- Nonlinear `deg w = 2` residue trace shift `∑_{s(α)=0} r(α) α`, computed rationally in `F[X]`
for monic separable `s` as `((X * r * ∂s) %ₘ s).coeff (deg s − 1)`. -/
noncomputable def tanResShift {F : Type*} [Field F] (r s : F[X]) : F :=
  if s.natDegree = 0 then 0 else ((X * r * derivative s) %ₘ s).coeff (s.natDegree - 1)

lemma sem_tanResShiftCode {α K : Type*} [Field K] [Differential K] {O : COps α}
    (M : CField α K O) (r s : GPoly α) (hmon : (GPoly.toPoly M s).Monic) :
    M.sem (tanResShiftCode O r s) = tanResShift (GPoly.toPoly M r) (GPoly.toPoly M s) := by
  unfold tanResShiftCode tanResShift
  dsimp only
  have hs0 : GPoly.toPoly M s ≠ 0 := hmon.ne_zero
  have hts : GPoly.trim O s ≠ [] := fun h0 ↦ hs0 ((GPoly.trim_eq_nil_iff M s).mp h0)
  obtain ⟨hd, -, -⟩ := GPoly.natDegree_toPoly_of_trim_ne_nil M hts
  have hpos := List.length_pos_of_ne_nil hts
  by_cases h0 : (GPoly.toPoly M s).natDegree = 0
  · have hlen : (GPoly.trim O s).length ≤ 1 := by omega
    rw [if_pos hlen, if_pos h0, M.sem_zero]
  · have hlen : ¬ (GPoly.trim O s).length ≤ 1 := by omega
    rw [if_neg hlen, if_neg h0, sem_coeffAt' M]
    have hidx : (GPoly.trim O s).length - 2 = (GPoly.toPoly M s).natDegree - 1 := by omega
    rw [hidx]
    set num := GPoly.mul O (GPoly.mul O [O.zero, O.one] r) (GPoly.derivX O s)
    have hnum : GPoly.toPoly M num =
        X * GPoly.toPoly M r * derivative (GPoly.toPoly M s) := by
      simp only [num, GPoly.toPoly_mul, GPoly.toPoly_derivX, GPoly.toPoly_cons, GPoly.toPoly_nil,
        M.sem_zero, M.sem_one, C_0, C_1]
      ring
    have hdm := GPoly.divMod_spec M num s
    have hdeg := GPoly.divMod_degree_lt M num s hs0
    have hmod : GPoly.toPoly M (GPoly.divMod O num s).2 =
        GPoly.toPoly M num %ₘ GPoly.toPoly M s := by
      have hu := div_modByMonic_unique (f := GPoly.toPoly M num)
        (GPoly.toPoly M (GPoly.divMod O num s).1)
        (GPoly.toPoly M (GPoly.divMod O num s).2) hmon
        ⟨by linear_combination -hdm, hdeg⟩
      exact hu.2.symm
    rw [hmod, hnum]

/-- Barycentric Lagrange trace identity: for a monic split separable polynomial `s` of degree
`d ≥ 1` and `Q` with `deg Q < deg s`, `Q.coeff (d - 1) = ∑_{s(α)=0} Q(α) / s′(α)`. -/
lemma coeff_top_eq_sum_roots_div_deriv {L : Type*} [Field L] [DecidableEq L]
    {s Q : L[X]} (hmon : s.Monic) (hsplit : s.Splits) (hsep : s.Separable)
    (hdeg : Q.degree < s.degree) :
    Q.coeff (s.natDegree - 1) =
      ∑ α ∈ s.roots.toFinset, eval α Q / eval α (derivative s) := by
  set Rts := s.roots.toFinset with hRts
  have hs0 : s ≠ 0 := hmon.ne_zero
  have hnodal : s = Lagrange.nodal Rts id := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    rw [hmon.leadingCoeff, C_1, one_mul, Lagrange.nodal_eq, Finset.prod_eq_multiset_prod,
      hRts, Multiset.toFinset_val, (nodup_roots hsep).dedup]
    rfl
  have hinj : Set.InjOn (id : L → L) Rts := Function.injective_id.injOn
  have hcard_deg : s.degree = (#Rts : ℕ) := by
    conv_lhs => rw [hnodal]
    exact Lagrange.degree_nodal
  have hcard_nat : s.natDegree = #Rts := by
    rw [degree_eq_natDegree hs0] at hcard_deg
    exact_mod_cast hcard_deg
  rw [hcard_nat, Lagrange.coeff_eq_sum hinj (hcard_deg ▸ hdeg)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  dsimp only [id]
  rw [hnodal]
  have hder_ev := Lagrange.eval_nodal_derivative_eval_node_eq (s := Rts) (v := id) hα
  rw [Lagrange.eval_nodal] at hder_ev
  dsimp only [id] at hder_ev ⊢
  rw [hder_ev]

set_option maxHeartbeats 1600000 in
/-- **Constructive sufficiency of the residue test for a tangent step**: when `s ∈ F[X]` is monic
and separable, `deg b < deg s`, `r (s^κ + η (1 + X²) ∂s) ≡ b (mod s)`, and `s ∣ residueTest r s`,
the normal fraction `b(t) / s(t)` plus the trace shift `η * tanResShift r s` is a sum of constant
multiples of logarithmic derivatives over the splitting field of `s`. -/
theorem hasElementaryIntegral_of_residueTest_tan {F : Type*} {E : Type*}
    [Field F] [Differential F] [Field E] [CharZero E] [Differential E]
    [Algebra F E] [DifferentialAlgebra F E]
    (t : E) (η : F) (ht1 : 1 + t ^ 2 ≠ 0) (ht : t′ = algebraMap F E η * (1 + t ^ 2))
    (s b r : F[X]) (hmon : s.Monic) (hsep : s.Separable) (hst : aeval t s ≠ 0)
    (hdeg : b.degree < s.degree)
    (hr : s ∣ r * (mapCoeffs s + C η * (1 + X ^ 2) * derivative s) - b)
    (hT : s ∣ residueTest r s) :
    HasElementaryIntegral (aeval t b / aeval t s + algebraMap F E (η * tanResShift r s)) := by
  classical
  let L := (s.map (algebraMap F E)).SplittingField
  letI : Differential L := differentialFiniteDimensional E L
  have hDAEL : DifferentialAlgebra E L := differentialAlgebraFiniteDimensional
  have hDAFL : DifferentialAlgebra F L := ⟨fun a ↦ by
    rw [IsScalarTower.algebraMap_apply F E L, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply]⟩
  have hcharL : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  have hEL : IsElementaryExtension E L := isElementaryExtension_of_finiteDimensional
  refine HasElementaryIntegral.of_extension hEL ?_
  set tL : L := algebraMap E L t with htL
  have haev : ∀ P : F[X], algebraMap E L (aeval t P) = aeval tL P := fun P ↦
    (aeval_algebraMap_apply L t P).symm
  have htL1 : 1 + tL ^ 2 ≠ 0 := by
    rw [htL, ← map_pow, ← map_one (algebraMap E L), ← map_add]
    exact (_root_.map_ne_zero _).mpr ht1
  have htL' : tL′ = algebraMap F L η * (1 + tL ^ 2) := by
    rw [htL, deriv_algebraMap, ht, map_mul, map_add, map_one, map_pow,
      ← IsScalarTower.algebraMap_apply]
  have hlogP : logDeriv (1 + tL ^ 2) = 2 * algebraMap F L η * tL := by
    rw [logDeriv, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_pow, htL']
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    rw [div_eq_iff htL1]
    ring
  set sL : L[X] := s.map (algebraMap F L) with hsL
  have hmonL : sL.Monic := hmon.map (algebraMap F L)
  have hsplit : sL.Splits := by
    have := SplittingField.splits (s.map (algebraMap F E))
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  have hsepL : sL.Separable := hsep.map
  have hstL : eval tL sL ≠ 0 := by
    rw [hsL, eval_map_algebraMap, ← haev]
    exact (_root_.map_ne_zero _).mpr hst
  have hpf := eval_div_eq_sum_roots (q := b.map (algebraMap F L)) hsplit hsepL
    (by rw [hsL, degree_map, degree_map]; exact hdeg) hstL
  simp only [hsL, eval_map_algebraMap, derivative_map] at hpf
  set Rts := sL.roots.toFinset with hRts
  have hroot : ∀ α ∈ Rts, aeval α s = 0 := fun α hα ↦ by
    rw [hRts, Multiset.mem_toFinset, mem_roots hsepL.ne_zero, IsRoot.def, hsL,
      eval_map_algebraMap] at hα
    exact hα
  -- Trace identity: `∑_{α ∈ Rts} r(α) * α = algebraMap F L (tanResShift r s)`
  have htrace : ∑ α ∈ Rts, aeval α r * α = algebraMap F L (tanResShift r s) := by
    unfold tanResShift
    by_cases hd0 : s.natDegree = 0
    · rw [if_pos hd0, map_zero]
      have hsL1 : sL = 1 :=
        eq_one_of_monic_natDegree_zero hmonL
          (by rw [hsL, hmon.natDegree_map (algebraMap F L)]; exact hd0)
      have hRts_empty : Rts = ∅ := by simp [hRts, hsL1]
      simp [hRts_empty]
    · rw [if_neg hd0]
      let Q : F[X] := (X * r * derivative s) %ₘ s
      let QL : L[X] := Q.map (algebraMap F L)
      have hQdeg : QL.degree < sL.degree := by
        rw [degree_map, hsL, degree_map]
        exact degree_modByMonic_lt _ hmon
      have hQdiv := modByMonic_add_div (X * r * derivative s) s
      have hQcoeff : algebraMap F L (Q.coeff (s.natDegree - 1)) =
          QL.coeff (sL.natDegree - 1) := by
        have hsdL : sL.natDegree = s.natDegree :=
          hmon.natDegree_map (algebraMap F L)
        rw [hsdL, coeff_map]
      rw [hQcoeff, coeff_top_eq_sum_roots_div_deriv hmonL hsplit hsepL hQdeg]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα0 := hroot α hα
      have hd : aeval α (derivative s) ≠ 0 := hsep.aeval_derivative_ne_zero hα0
      have hQα : eval α QL = aeval α r * α * aeval α (derivative s) := by
        rw [show eval α QL = aeval α Q from eval_map_algebraMap Q α]
        have hev := congrArg (aeval α) hQdiv
        rw [map_add] at hev
        change aeval α Q + aeval α (s * ((X * r * derivative s) /ₘ s)) =
          aeval α (X * r * derivative s) at hev
        simp only [map_mul, aeval_X, hα0, zero_mul, add_zero] at hev
        rw [hev]; ring
      rw [hQα, hsL, derivative_map, eval_map_algebraMap]
      exact (mul_div_cancel_right₀ _ hd).symm
  have hkey : ∀ α ∈ Rts, (aeval α r)′ = 0 ∧ tL - α ≠ 0 ∧
      aeval α b / aeval α (derivative s) * (tL - α)⁻¹ =
        aeval α r * logDeriv (tL - α) +
          (-(aeval α r / 2)) * logDeriv (1 + tL ^ 2) -
          algebraMap F L η * (aeval α r * α) := by
    intro α hα
    have hα0 := hroot α hα
    have hd : aeval α (derivative s) ≠ 0 := hsep.aeval_derivative_ne_zero hα0
    have hα' : aeval α (mapCoeffs s) + aeval α (derivative s) * α′ = 0 := by
      rw [← deriv_aeval_eq, hα0, map_zero]
    have hTα : aeval α (mapCoeffs r) * aeval α (derivative s) -
        aeval α (derivative r) * aeval α (mapCoeffs s) = 0 := by
      obtain ⟨q, hq⟩ := hT
      have := congrArg (aeval α) hq
      rw [residueTest, map_sub, map_mul, map_mul, map_mul, hα0, zero_mul] at this
      exact this
    have hN : (aeval α r)′ = 0 := by
      have h1 : (aeval α r)′ * aeval α (derivative s) = 0 := by
        rw [deriv_aeval_eq]
        linear_combination hTα + aeval α (derivative r) * hα'
      exact (mul_eq_zero.mp h1).resolve_right hd
    have hrα : aeval α r * (aeval α (mapCoeffs s) +
        algebraMap F L η * (1 + α ^ 2) * aeval α (derivative s)) = aeval α b := by
      obtain ⟨q, hq⟩ := hr
      have := congrArg (aeval α) hq
      simp only [map_sub, map_mul, map_add, map_one, map_pow, aeval_C, aeval_X, hα0,
        zero_mul] at this
      linear_combination this
    have hne : tL - α ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero] at h0
      rw [hsL, eval_map_algebraMap, h0] at hstL
      exact hstL hα0
    refine ⟨hN, hne, ?_⟩
    have hlog : logDeriv (tL - α) =
        (algebraMap F L η * (1 + α ^ 2) - α′) / (tL - α) +
          algebraMap F L η * (tL + α) := by
      rw [logDeriv, map_sub, htL', div_add' _ _ _ hne, div_left_inj' hne]
      ring
    rw [hlog, hlogP, ← hrα]
    have hα'' : aeval α (mapCoeffs s) = -(aeval α (derivative s) * α′) := by
      linear_combination hα'
    rw [hα'']
    have hcancel : aeval α (derivative s) / aeval α (derivative s) = 1 := div_self hd
    calc aeval α r * (-(aeval α (derivative s) * α′) +
            algebraMap F L η * (1 + α ^ 2) * aeval α (derivative s)) /
          aeval α (derivative s) * (tL - α)⁻¹
        = aeval α r * (algebraMap F L η * (1 + α ^ 2) - α′) * (tL - α)⁻¹ *
            (aeval α (derivative s) / aeval α (derivative s)) := by ring
      _ = _ := by rw [hcancel]; ring
  have h2' : ((2 : L)⁻¹)′ = 0 := by
    have h20 : (2 : L) ≠ 0 := two_ne_zero
    have h2d : (2 : L)′ = 0 := by
      rw [show (2 : L) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]
    have h1 : ((2 : L) * (2 : L)⁻¹)′ = 0 := by rw [mul_inv_cancel₀ h20]; simp
    rw [Derivation.leibniz, h2d, smul_zero, add_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left h20
  have hsum : algebraMap E L (aeval t b / aeval t s + algebraMap F E (η * tanResShift r s)) =
      (0 : L)′ + (((-((∑ α ∈ Rts, aeval α r) * (2 : L)⁻¹), 1 + tL ^ 2) ::
        Rts.toList.map fun α ↦ (aeval α r, tL - α)).map fun p ↦ p.1 * logDeriv p.2).sum := by
    rw [map_add, map_div₀, haev, haev, ← IsScalarTower.algebraMap_apply F E L, map_mul,
      ← htrace, hpf, map_zero, zero_add, List.map_cons, List.sum_cons, List.map_map,
      Finset.sum_map_toList]
    rw [Finset.sum_congr rfl fun α hα ↦ (hkey α hα).2.2]
    simp only [Function.comp, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, div_eq_mul_inv]
    ring
  rw [hsum]
  refine hasElementaryIntegral_of_liouville_form _ _ fun p hp ↦ ?_
  rw [List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨α, hα, rfl⟩
  · refine ⟨?_, htL1⟩
    simp only
    rw [map_neg, Derivation.leibniz, map_sum,
      Finset.sum_eq_zero fun α hα ↦ (hkey α hα).1, h2']
    simp
  · rw [Finset.mem_toList] at hα
    exact ⟨(hkey α hα).1, (hkey α hα).2.1⟩

/-- Extension-stable version (`HasElementaryIntegralIn`) of
`hasElementaryIntegral_of_residueTest_tan`. -/
theorem hasElementaryIntegralIn_of_residueTest_tan {F : Type*} {E : Type*}
    [Field F] [Differential F] [Field E] [CharZero E] [Differential E]
    [Algebra F E] [DifferentialAlgebra F E]
    (t : E) (η : F) (ht1 : 1 + t ^ 2 ≠ 0) (ht : t′ = algebraMap F E η * (1 + t ^ 2))
    (s b r : F[X]) (hmon : s.Monic) (hsep : s.Separable) (hst : aeval t s ≠ 0)
    (hdeg : b.degree < s.degree)
    (hr : s ∣ r * (mapCoeffs s + C η * (1 + X ^ 2) * derivative s) - b)
    (hT : s ∣ residueTest r s) :
    HasElementaryIntegralIn (aeval t b / aeval t s + algebraMap F E (η * tanResShift r s)) := by
  intro E' _ _ _ _ _
  let _ : Algebra F E' := ((algebraMap E E').comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : DifferentialAlgebra F E' :=
    ⟨fun a ↦ by
      change (algebraMap E E' (algebraMap F E a))′ = algebraMap E E' (algebraMap F E a′)
      rw [deriv_algebraMap, deriv_algebraMap]⟩
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  have haev : ∀ P : F[X], algebraMap E E' (aeval t P) = aeval (algebraMap E E' t) P := fun P ↦
    (aeval_algebraMap_apply E' t P).symm
  rw [map_add, map_div₀, haev, haev]
  refine hasElementaryIntegral_of_residueTest_tan (F := F) (algebraMap E E' t) η ?_ ?_
    s b r hmon hsep ?_ hdeg hr hT
  · rw [← map_pow, ← map_one (algebraMap E E'), ← map_add]
    exact (_root_.map_ne_zero _).mpr ht1
  · rw [deriv_algebraMap, ht, map_mul, map_add, map_one, map_pow]
    rfl
  · rw [← haev]
    exact (_root_.map_ne_zero _).mpr hst

/-- **`tan_residue` (necessity from a lift)**: an elementary integral of
`Bn(t) / (sd(t) (1 + t²)ᵐ)` (`sd` squarefree and coprime to `1 + X²`) forces `sd ∣ residueTest r sd`. -/
theorem tan_residue {F₀ K : Type*} [Field F₀] [Field K] [Algebra F₀ K]
    [Differential F₀] [Differential K] [DifferentialAlgebra F₀ K] [CharZero K]
    (t : K) (hgen : adjoin F₀ {t} = (⊤ : IntermediateField F₀ K)) (η : F₀) (hη : η ≠ 0)
    (ht1 : 1 + t ^ 2 ≠ 0) (ht : t′ = algebraMap F₀ K η * (1 + t ^ 2))
    (Bn b sd r : F₀[X]) (m : ℕ) (hsd : Squarefree sd) (hcop : IsCoprime (1 + X ^ 2) sd)
    (hBn : sd ∣ Bn - b * (1 + X ^ 2) ^ m)
    (hr : sd ∣ r * (mapCoeffs sd + C η * (1 + X ^ 2) * derivative sd) - b)
    (E : Type*) [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E]
    (hE : IsElementaryExtension K E) (g : E)
    (hg : g′ = algebraMap K E (aeval t Bn / (aeval t sd * (1 + t ^ 2) ^ m)))
    (F₁ : IntermediateField (constants E) E) (hcl : DerivClosed F₁)
    (hF₀ : ∀ f : F₀, algebraMap K E (algebraMap F₀ K f) ∈ F₁)
    (hsys₁ : ∀ n : ℕ, 0 < n → ∀ u v : E, u ∈ F₁ → v ∈ F₁ →
      u′ = -(2 * (n : E) * algebraMap K E (algebraMap F₀ K η) * v) →
      v′ = 2 * (n : E) * algebraMap K E (algebraMap F₀ K η) * u → u = 0 ∧ v = 0) :
    sd ∣ residueTest r sd := by
  classical
  set ψ := algebraMap K E
  have hcharE : CharZero E := charZero_of_injective_algebraMap ψ.injective
  have hcharF₀ : CharZero F₀ := ⟨fun a b h ↦ by
    have := congrArg (algebraMap F₀ K) h; simpa using this⟩
  let Cc := constants E
  let _ : Differential Cc := ⟨0⟩
  have : DifferentialAlgebra Cc E := ⟨fun c ↦ c.2⟩
  letI : Differential F₁ := differentialOfDerivClosed hcl
  have : DifferentialAlgebra F₁ E := differentialAlgebra_of_derivClosed hcl
  have hcharF₁ : CharZero F₁ := ⟨fun a b h ↦ by
    have := congrArg (fun z : F₁ ↦ (z : E)) h; simpa using this⟩
  let j₀ : F₀ →+* E := ψ.comp (algebraMap F₀ K)
  have hj₀' : ∀ f : F₀, (j₀ f)′ = j₀ f′ := fun f ↦ by
    change (ψ (algebraMap F₀ K f))′ = ψ (algebraMap F₀ K f′)
    rw [deriv_algebraMap, deriv_algebraMap]
  let j : F₀ →+* F₁ := j₀.codRestrict _ hF₀
  have hj : ∀ a : F₀, j a′ = (j a)′ := fun a ↦ Subtype.ext (hj₀' a).symm
  set η₁ : F₁ := j η
  have hη₁ : η₁ ≠ 0 := (map_ne_zero j).mpr hη
  set tE := ψ t
  have htE1 : 1 + tE ^ 2 ≠ 0 := by
    rw [show tE = ψ t from rfl, ← map_pow, ← map_one ψ, ← map_add]
    exact (map_ne_zero ψ).mpr ht1
  have htE' : tE′ = algebraMap F₁ E η₁ * (1 + tE ^ 2) := by
    rw [show tE = ψ t from rfl, deriv_algebraMap, ht, map_mul, map_add, map_one, map_pow]
    rfl
  have hsysF₁ : ∀ n : ℕ, 0 < n → ∀ u v : F₁, u′ = -(2 * (n : F₁) * η₁ * v) →
      v′ = 2 * (n : F₁) * η₁ * u → u = 0 ∧ v = 0 := by
    intro n hn u v hu hv
    have huE : (u : E)′ = -(2 * (n : E) * ψ (algebraMap F₀ K η) * (v : E)) := by
      have := congrArg (algebraMap F₁ E) hu
      rw [← deriv_algebraMap, map_neg, map_mul, map_mul, map_mul, map_ofNat, map_natCast] at this
      exact this
    have hvE : (v : E)′ = 2 * (n : E) * ψ (algebraMap F₀ K η) * (u : E) := by
      have := congrArg (algebraMap F₁ E) hv
      rw [← deriv_algebraMap, map_mul, map_mul, map_mul, map_ofNat, map_natCast] at this
      exact this
    obtain ⟨hu0, hv0⟩ := hsys₁ n hn u.1 v.1 u.2 v.2 huE hvE
    exact ⟨Subtype.ext hu0, Subtype.ext hv0⟩
  have htr : Transcendental F₁ tE := tan_monomial η₁ hη₁ tE htE1 htE' hsysF₁
  have hconstF : ∀ z : E, z′ = 0 → z ∈ F₁ := fun z hz ↦ F₁.algebraMap_mem (⟨z, hz⟩ : Cc)
  obtain ⟨κ, S, c, u, v, hdata, hv, heq⟩ := liouville_strong hE _ g hg
  set B : IntermediateField F₁ E := F₁⟮tE⟯
  have hBconst : ∀ z : E, z′ = 0 → z ∈ B := fun z hz ↦ B.algebraMap_mem ⟨z, hconstF z hz⟩
  have hBt : tE ∈ B := mem_adjoin_simple_self _ tE
  let T : IntermediateField F₀ K :=
    { carrier := {k | ψ k ∈ B}
      mul_mem' := fun {k l} hk hl ↦ by change ψ (k * l) ∈ B; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ B; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by change ψ (k + l) ∈ B; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ B; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun f ↦ B.algebraMap_mem (j f)
      inv_mem' := fun k hk ↦ by change ψ k⁻¹ ∈ B; rw [map_inv₀]; exact inv_mem hk }
  have hT' : T = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]; rintro k rfl; exact hBt
  have hKB : ∀ k : K, ψ k ∈ B := fun k ↦ show k ∈ T from hT' ▸ IntermediateField.mem_top
  have hcf : ∀ z ∈ constField K E, z ∈ B := by
    let N : IntermediateField K E := { B.toSubfield with algebraMap_mem' := hKB }
    have : constField K E ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBconst z hz
    exact fun z hz ↦ this hz
  have hw : tE′ = aeval tE (C η₁ * (1 + X ^ 2)) := by
    simp only [map_mul, aeval_C, map_add, map_one, map_pow, aeval_X, htE']
  let _ := algebraAdjoinSimple (F := F₁) tE
  let _ : Differential F₁[X] := polynomialOfDeriv (C η₁ * (1 + X ^ 2))
  let _ : Differential F₁⟮tE⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple tE _ hw)
  have : IsFractionRing F₁[X] F₁⟮tE⟯ := isFractionRing_adjoin_simple tE htr
  have : DifferentialAlgebra F₁[X] F₁⟮tE⟯ := differentialAlgebra_adjoin_simple tE _ hw
  let c' : κ → F₁ := fun l ↦ if hl : l ∈ S then ⟨c l, hconstF _ (hdata l hl).1⟩ else 0
  have hc' : ∀ l ∈ S, (c' l)′ = 0 := fun l hl ↦ by
    simp only [c', dif_pos hl]; exact Subtype.ext (hdata l hl).1
  let u' : κ → F₁⟮tE⟯ := fun l ↦ if hl : l ∈ S then ⟨u l, hcf _ (hdata l hl).2.1⟩ else 1
  let v' : F₁⟮tE⟯ := ⟨v, hcf _ hv⟩
  have hu' : ∀ l ∈ S, u' l ≠ 0 := fun l hl h0 ↦ by
    simp only [u', dif_pos hl] at h0; exact (hdata l hl).2.2 (congrArg Subtype.val h0)
  have haev : ∀ P : F₀[X], aeval tE (P.map j) = ψ (aeval t P) := fun P ↦ by
    rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]; rfl
  have hsd₁ : Squarefree (sd.map j) :=
    ((PerfectField.separable_iff_squarefree.mpr hsd).map).squarefree
  have hcop₁ : IsCoprime (1 + X ^ 2 : F₁[X]) (sd.map j) := by
    obtain ⟨u0, v0, huv⟩ := hcop
    refine ⟨u0.map j, v0.map j, ?_⟩
    have := congrArg (Polynomial.map j) huv
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_pow,
      Polynomial.map_X] using this
  have hnorm₁ : ∀ p : F₁[X], Irreducible p → p ∣ sd.map j → ¬ p ∣ p′ := by
    intro p hp hpd
    change ¬ p ∣ implicitDeriv (C η₁ * (1 + X ^ 2)) p
    exact tan_normal η₁ hη₁ hsysF₁ p hp fun hp1 ↦
      hp.not_isUnit (hcop₁.isUnit_of_dvd' hp1 hpd)
  have hm₁ : ∀ p : F₁[X], Irreducible p → p ∣ sd.map j → ¬ p ∣ (1 + X ^ 2 : F₁[X]) ^ m := by
    intro p hp hpd hpm
    exact hp.not_isUnit (hcop₁.pow_left.isUnit_of_dvd' hpm hpd)
  have hB₁ : sd.map j ∣ Bn.map j - b.map j * (1 + X ^ 2 : F₁[X]) ^ m := by
    have := Polynomial.map_dvd j hBn
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_X] using this
  have hr₁ : sd.map j ∣ r.map j * (sd.map j)′ - b.map j := by
    change sd.map j ∣ r.map j * implicitDeriv (C η₁ * (1 + X ^ 2)) (sd.map j) - b.map j
    rw [implicitDeriv_apply_eq]
    have := Polynomial.map_dvd j hr
    rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow,
      map_C, map_X, mapCoeffs_map j hj, ← derivative_map] at this
  have hcoeC : ∀ a : F₁, ((algebraMap F₁[X] F₁⟮tE⟯ (C a) : F₁⟮tE⟯) : E) = algebraMap F₁ E a :=
    fun a ↦ by rw [algebraMap_adjoinSimple, aeval_C]
  have hlog : ∀ l ∈ S, ((logDeriv (u' l) : F₁⟮tE⟯) : E) = logDeriv (u l) := fun l hl ↦ by
    simp only [u', dif_pos hl, logDeriv, IntermediateField.coe_div]; rfl
  have hliouv : algebraMap F₁[X] F₁⟮tE⟯ (Bn.map j) /
        algebraMap F₁[X] F₁⟮tE⟯ (sd.map j * (1 + X ^ 2) ^ m) =
      ∑ l ∈ S, algebraMap F₁[X] F₁⟮tE⟯ (C (c' l)) * logDeriv (u' l) + v'′ := by
    apply Subtype.ext
    rw [IntermediateField.coe_div, algebraMap_adjoinSimple, algebraMap_adjoinSimple,
      map_mul, map_pow, map_add, map_one, map_pow, aeval_X, haev, haev,
      show (1 + tE ^ 2) ^ m = ψ ((1 + t ^ 2) ^ m) by
        simp only [tE, map_pow, map_add, map_one],
      ← map_mul, ← map_div₀, heq, IntermediateField.coe_add, AddSubmonoidClass.coe_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [IntermediateField.coe_mul, hcoeC, hlog l hl]
    simp only [c', dif_pos hl]
    rfl
  have hdvd := dvd_residueTest_mul (K := F₁⟮tE⟯) hsd₁ hnorm₁ hm₁ hB₁ hr₁ S c' hc' u' hu' v' hliouv
  rwa [← residueTest_map j hj, Polynomial.map_dvd_map' j] at hdvd

end Residue

/-! ### Special-part `2 × 2` coupled Risch systems and polynomial reduction -/

section SpecialAndPoly

/-- **Special-part derivative identity**: differentiating `(β t + γ) / (1 + t²)^{k + 1}` in
`t′ = η (1 + t²)` yields the coupled `2 × 2` Risch operator at order `k + 1` plus the downward
shift `-(2 k + 1) η β / (1 + t²)^k`. -/
theorem tan_special_deriv {F₀ K : Type*} [Field F₀] [Field K] [Algebra F₀ K]
    [Differential F₀] [Differential K] [DifferentialAlgebra F₀ K]
    (t : K) (η : F₀) (ht1 : 1 + t ^ 2 ≠ 0) (ht : t′ = algebraMap F₀ K η * (1 + t ^ 2))
    (k : ℕ) (β γ : F₀) :
    ((algebraMap F₀ K β * t + algebraMap F₀ K γ) / (1 + t ^ 2) ^ (k + 1))′ =
      -(algebraMap F₀ K ((2 * (k : F₀) + 1) * η * β)) / (1 + t ^ 2) ^ k +
        (algebraMap F₀ K (β′ - 2 * ((k + 1 : ℕ) : F₀) * η * γ) * t +
          algebraMap F₀ K (γ′ + 2 * ((k + 1 : ℕ) : F₀) * η * β)) / (1 + t ^ 2) ^ (k + 1) := by
  have hpk : (1 + t ^ 2) ^ k ≠ 0 := pow_ne_zero k ht1
  have hpk1 : (1 + t ^ 2) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ht1
  have hP' : ((1 + t ^ 2) ^ (k + 1))′ =
      2 * ((k + 1 : ℕ) : K) * algebraMap F₀ K η * t * (1 + t ^ 2) ^ (k + 1) := by
    rw [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, zero_add,
      Derivation.leibniz_pow, ht]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    rw [pow_succ]
    ring
  rw [Derivation.leibniz_div, hP', map_add, Derivation.leibniz, deriv_algebraMap,
    deriv_algebraMap, ht]
  simp only [smul_eq_mul, map_sub, map_add, map_mul, map_ofNat, map_natCast, map_one]
  field_simp [hpk, hpk1]
  push_cast
  ring

/-- When `(a / η)′ = 0`, `a * t = (a / (2 η)) * logDeriv (1 + t²)` is elementarily integrable
in every extension (`HasElementaryIntegralIn`). -/
theorem hasElementaryIntegralIn_tan_linear {F₀ K : Type*} [Field F₀] [Field K] [Algebra F₀ K]
    [Differential F₀] [Differential K] [DifferentialAlgebra F₀ K] [CharZero K]
    (t : K) (η a : F₀) (hη : η ≠ 0) (ht1 : 1 + t ^ 2 ≠ 0)
    (ht : t′ = algebraMap F₀ K η * (1 + t ^ 2)) (ha : (a / η)′ = 0) :
    HasElementaryIntegralIn (algebraMap F₀ K a * t) := by
  intro E _ _ _ _ _
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  set ψ := algebraMap K E
  set φ := ψ.comp (algebraMap F₀ K)
  set tE := ψ t
  have htE1 : 1 + tE ^ 2 ≠ 0 := by
    rw [show tE = ψ t from rfl, ← map_pow, ← map_one ψ, ← map_add]
    exact (map_ne_zero ψ).mpr ht1
  have htE' : tE′ = φ η * (1 + tE ^ 2) := by
    change (ψ t)′ = _
    rw [deriv_algebraMap, ht, map_mul, map_add, map_one, map_pow]; rfl
  have hlog : logDeriv (1 + tE ^ 2) = 2 * φ η * tE := by
    rw [logDeriv, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_pow, htE']
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    rw [div_eq_iff htE1]
    ring
  have hc' : (φ (a / η) * (2 : E)⁻¹)′ = 0 := by
    have h20 : (2 : E) ≠ 0 := two_ne_zero
    have h2d : (2 : E)′ = 0 := by
      rw [show (2 : E) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]
    have h2inv : ((2 : E)⁻¹)′ = 0 := by
      have h1 : ((2 : E) * (2 : E)⁻¹)′ = 0 := by rw [mul_inv_cancel₀ h20]; simp
      rw [Derivation.leibniz, h2d, smul_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left h20
    have hφa : (φ (a / η))′ = 0 := by
      change (ψ (algebraMap F₀ K (a / η)))′ = 0
      rw [deriv_algebraMap, deriv_algebraMap, ha, map_zero, map_zero]
    rw [Derivation.leibniz, hφa, h2inv]
    simp
  have hform : ψ (algebraMap F₀ K a * t) =
      (0 : E)′ + ([(φ (a / η) * (2 : E)⁻¹, 1 + tE ^ 2)].map fun p ↦ p.1 * logDeriv p.2).sum := by
    rw [map_mul, show ψ (algebraMap F₀ K a) = φ a from rfl, show ψ t = tE from rfl,
      map_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlog]
    have hφdiv : φ (a / η) * φ η = φ a := by
      rw [← map_mul, div_mul_cancel₀ _ hη]
    have h20 : (2 : E) ≠ 0 := two_ne_zero
    calc φ a * tE = (φ (a / η) * φ η) * tE := by rw [hφdiv]
      _ = φ (a / η) * (2 : E)⁻¹ * (2 * φ η * tE) := by field_simp
  rw [hform]
  refine hasElementaryIntegral_of_liouville_form _ _ fun p hp ↦ ?_
  rw [List.mem_singleton.mp hp]
  exact ⟨hc', htE1⟩

/-- Polynomial numerator over `τ ^ spec.length` representing `evalSpecF t spec` after the Möbius
substitution `t = -i (τ - 1) / (τ + 1)`. -/
noncomputable def specNum {M₁ : Type*} [Field M₁] (iM : M₁) : List (M₁ × M₁) → M₁[X]
  | [] => 0
  | (b₁, b₂) :: rest =>
    let k := rest.length
    C ((4 : M₁)⁻¹ ^ (k + 1)) * (C (b₂ - iM * b₁) * X + C (b₂ + iM * b₁)) *
        (X + 1) ^ (2 * k + 1) +
      X * specNum iM rest

lemma specNum_eval_neg_one {M₁ : Type*} [Field M₁] (iM : M₁) :
    ∀ L : List (M₁ × M₁), (specNum iM L).eval (-1) = 0
  | [] => by simp [specNum]
  | (b₁, b₂) :: rest => by
    simp only [specNum, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one,
      neg_add_cancel, zero_pow (by omega : 2 * rest.length + 1 ≠ 0),
      specNum_eval_neg_one iM rest, mul_zero, add_zero]

lemma specNum_coeff_zero {M₁ : Type*} [Field M₁] (iM : M₁) (b₁ b₂ : M₁) (rest : List (M₁ × M₁)) :
    (specNum iM ((b₁, b₂) :: rest)).coeff 0 = (4 : M₁)⁻¹ ^ (rest.length + 1) * (b₂ + iM * b₁) := by
  simp only [specNum, coeff_zero_eq_eval_zero,
    eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one]
  ring

lemma specNum_natDegree_le {M₁ : Type*} [Field M₁] (iM : M₁) :
    ∀ L : List (M₁ × M₁), (specNum iM L).natDegree ≤ 2 * L.length
  | [] => by simp [specNum]
  | (b₁, b₂) :: rest => by
    simp only [specNum, List.length_cons]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have hlin : (C ((4 : M₁)⁻¹ ^ (rest.length + 1)) *
          (C (b₂ - iM * b₁) * X + C (b₂ + iM * b₁))).natDegree ≤ 1 := by
        refine natDegree_mul_le.trans ?_
        rw [natDegree_C, zero_add]
        refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
        exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
      have hpow : ((X + 1 : M₁[X]) ^ (2 * rest.length + 1)).natDegree ≤ 2 * rest.length + 1 := by
        have h1 : (X + 1 : M₁[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
        calc ((X + 1 : M₁[X]) ^ (2 * rest.length + 1)).natDegree
            ≤ (2 * rest.length + 1) * (X + 1 : M₁[X]).natDegree := natDegree_pow_le
          _ ≤ (2 * rest.length + 1) * 1 := Nat.mul_le_mul_left _ h1
          _ = 2 * rest.length + 1 := Nat.mul_one _
      exact natDegree_mul_le.trans (by omega)
    · rcases rest with _ | ⟨hd, tl⟩
      · simp [specNum]
      · refine natDegree_mul_le.trans ?_
        have ih := specNum_natDegree_le iM (hd :: tl)
        rw [natDegree_X]
        simp only [List.length_cons] at ih ⊢
        omega

lemma specNum_coeff_top {M₁ : Type*} [Field M₁] (iM : M₁) (b₁ b₂ : M₁) (rest : List (M₁ × M₁)) :
    (specNum iM ((b₁, b₂) :: rest)).coeff (2 * (rest.length + 1)) =
      (4 : M₁)⁻¹ ^ (rest.length + 1) * (b₂ - iM * b₁) := by
  set k := rest.length
  have htail0 : (X * specNum iM rest).coeff (2 * (k + 1)) = 0 := by
    rcases rest with _ | ⟨hd, tl⟩
    · simp [specNum]
    · refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le ?_)
      have ih := specNum_natDegree_le iM (hd :: tl)
      rw [natDegree_X]
      simp only [k, List.length_cons] at ih ⊢
      omega
  simp only [specNum, coeff_add]
  change _ + (X * specNum iM rest).coeff (2 * (k + 1)) = _
  rw [htail0, add_zero]
  have hexp : C ((4 : M₁)⁻¹ ^ (k + 1)) * (C (b₂ - iM * b₁) * X + C (b₂ + iM * b₁)) *
        (X + 1) ^ (2 * k + 1) =
      C ((4 : M₁)⁻¹ ^ (k + 1) * (b₂ - iM * b₁)) * (X * (X + 1) ^ (2 * k + 1)) +
        C ((4 : M₁)⁻¹ ^ (k + 1) * (b₂ + iM * b₁)) * (X + 1) ^ (2 * k + 1) := by
    simp only [C_mul]; ring
  rw [hexp, coeff_add]
  have hlow0 : (C ((4 : M₁)⁻¹ ^ (k + 1) * (b₂ + iM * b₁)) * (X + 1) ^ (2 * k + 1)).coeff
      (2 * (k + 1)) = 0 := by
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le ?_)
    rw [natDegree_C, zero_add]
    have h1 : ((X + 1 : M₁[X]) ^ (2 * k + 1)).natDegree ≤ (2 * k + 1) * 1 :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ ((natDegree_add_le _ _).trans (by simp)))
    omega
  rw [hlow0, add_zero, coeff_C_mul]
  have hX1 : (X + 1 : M₁[X]) = X + C 1 := by simp
  have hmon : (X * (X + 1) ^ (2 * k + 1) : M₁[X]).Monic := by
    rw [hX1]; exact monic_X.mul ((monic_X_add_C 1).pow (2 * k + 1))
  have hdeg : (X * (X + 1) ^ (2 * k + 1) : M₁[X]).natDegree = 2 * (k + 1) := by
    rw [hX1, monic_X.natDegree_mul ((monic_X_add_C 1).pow (2 * k + 1)), natDegree_X,
      ((monic_X_add_C 1).natDegree_pow (2 * k + 1)), natDegree_X_add_C]
    omega
  rw [← hdeg, show (X * (X + 1) ^ (2 * k + 1) : M₁[X]).coeff
      (X * (X + 1) ^ (2 * k + 1) : M₁[X]).natDegree = 1 from hmon.leadingCoeff, mul_one]

lemma specNum_aeval {M₁ Ē : Type*} [Field M₁] [Field Ē] [Algebra M₁ Ē] [CharZero Ē]
    (iM : M₁) (hiM2 : iM ^ 2 = -1) (tE τ : Ē)
    (hτ : τ = (1 + algebraMap M₁ Ē iM * tE) / (1 - algebraMap M₁ Ē iM * tE))
    (ht1 : 1 + tE ^ 2 ≠ 0) :
    ∀ L : List (M₁ × M₁),
      aeval τ (specNum iM L) / τ ^ L.length = evalSpecF tE L := by
  set i := algebraMap M₁ Ē iM
  have hi2 : i ^ 2 = -1 := by
    change (algebraMap M₁ Ē iM) ^ 2 = -1
    rw [← map_pow, hiM2, map_neg, map_one]
  have hpq : (1 + i * tE) * (1 - i * tE) = 1 + tE ^ 2 := by
    linear_combination (-tE ^ 2) * hi2
  have hp0 : 1 + i * tE ≠ 0 := fun h0 ↦ ht1 (by rw [← hpq, h0, zero_mul])
  have hq0 : 1 - i * tE ≠ 0 := fun h0 ↦ ht1 (by rw [← hpq, h0, mul_zero])
  have hτ0 : τ ≠ 0 := by rw [hτ]; exact div_ne_zero hp0 hq0
  have hτ1 : τ + 1 = 2 / (1 - i * tE) := by rw [hτ, div_add_one hq0]; ring
  have h4 : (4 : Ē) ≠ 0 := by norm_num
  have hP_τ : 1 + tE ^ 2 = 4 * τ / (τ + 1) ^ 2 := by
    rw [hτ1, hτ, ← hpq]
    field_simp [hq0]
    ring
  obtain ⟨hτ1_0, ht_τ⟩ := mobius_inv_t i tE τ hi2 hq0 hτ
  intro L
  induction L with
  | nil => simp [specNum, evalSpecF]
  | cons hd rest ih =>
    rcases hd with ⟨b₁, b₂⟩
    set k := rest.length
    rw [specNum, List.length_cons, evalSpecF, ← ih]
    simp only [map_add, map_mul, map_pow, map_sub, aeval_C, aeval_X, map_one, map_inv₀,
      map_ofNat]
    have hτk : τ ^ k ≠ 0 := pow_ne_zero k hτ0
    have hτk1 : τ ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hτ0
    have h1 : (algebraMap M₁ Ē b₁ * tE + algebraMap M₁ Ē b₂) / (1 + tE ^ 2) ^ (k + 1) =
        ((4 : Ē)⁻¹ ^ (k + 1) *
          ((algebraMap M₁ Ē b₂ - i * algebraMap M₁ Ē b₁) * τ +
            (algebraMap M₁ Ē b₂ + i * algebraMap M₁ Ē b₁)) *
          (τ + 1) ^ (2 * k + 1)) / τ ^ (k + 1) := by
      rw [hP_τ, ht_τ, div_pow, mul_pow]
      have h4inv : (4 : Ē)⁻¹ ^ (k + 1) = ((4 : Ē) ^ (k + 1))⁻¹ := inv_pow 4 (k + 1)
      rw [h4inv]
      have h4k1 : (4 : Ē) ^ (k + 1) ≠ 0 := pow_ne_zero _ h4
      have hτ1_p : (τ + 1) ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ hτ1_0
      have hexp2 : ((τ + 1) ^ 2) ^ (k + 1) = (τ + 1) ^ (2 * k + 1) * (τ + 1) := by
        rw [← pow_mul]; ring
      rw [hexp2]
      field_simp [hτ0, hτ1_0, h4, h4k1, hτk1]
      ring
    rw [h1, pow_succ]
    field_simp [hτ0, hτk]
    ring

/-- No new constants at the polynomial level in `M₁[X]` (`X′ = C η_τ * X`) whenever homogeneous
RDEs `z′ = n η_τ z` (`n > 0`) have only the zero solution in `M₁`. -/
lemma no_poly_const_of_no_exp {M₁ : Type*} [Field M₁] [Differential M₁] [CharZero M₁]
    (η_τ : M₁) (hhom : ∀ n : ℕ, 0 < n → ∀ z : M₁, z′ = (n : M₁) * η_τ * z → z = 0) :
    letI : Differential M₁[X] := polynomialOfDeriv (C η_τ * X)
    ∀ (P : M₁[X]) (n : ℕ), P′ * X ^ n = P * (X ^ n)′ → ∃ e : M₁, P = C e * X ^ n := by
  letI : Differential M₁[X] := polynomialOfDeriv (C η_τ * X)
  have hX' : (X : M₁[X])′ = C η_τ * X := by
    change implicitDeriv (C η_τ * X) X = _
    rw [implicitDeriv_apply_eq, mapCoeffs_X, zero_add, derivative_X, mul_one]
  have hXn' : ∀ m : ℕ, (X ^ m : M₁[X])′ = C ((m : M₁) * η_τ) * X ^ m := by
    intro m
    induction m with
    | zero => simp [Derivation.map_one_eq_zero]
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, ih, hX']
      simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul, C_add]
      ring
  intro P n hP
  rw [hXn' n, ← mul_assoc] at hP
  have hP' : P′ = P * C ((n : M₁) * η_τ) :=
    mul_right_cancel₀ (pow_ne_zero n X_ne_zero) hP
  have hcoeff0 : ∀ j : ℕ, j ≠ n → P.coeff j = 0 := by
    intro j hjn
    have hc := congrArg (fun Q : M₁[X] ↦ Q.coeff j) hP'
    change (implicitDeriv (C η_τ * X) P).coeff j = _ at hc
    have hL : (implicitDeriv (C η_τ * X) P).coeff j =
        (P.coeff j)′ + (j : M₁) * η_τ * P.coeff j := by
      rw [implicitDeriv_apply_eq, coeff_add, coeff_mapCoeffs]
      cases j with
      | zero =>
        rw [mul_assoc, mul_comm X, ← mul_assoc, coeff_mul_X_zero]
        simp
      | succ j =>
        rw [mul_assoc, mul_comm X, ← mul_assoc, coeff_mul_X, coeff_C_mul, coeff_derivative]
        push_cast
        ring
    rw [hL, coeff_mul_C] at hc
    rcases lt_trichotomy j n with hlt | rfl | hgt
    · set k := n - j
      have hk : 0 < k := by omega
      have hsub : (n : M₁) - (j : M₁) = (k : M₁) := by
        have h1 : (j : M₁) + (k : M₁) = (n : M₁) := by exact_mod_cast (by omega : j + k = n)
        linear_combination -h1
      refine hhom k hk (P.coeff j) ?_
      rw [← hsub]; linear_combination hc
    · exact absurd rfl hjn
    · by_contra hne
      set k := j - n
      have hk : 0 < k := by omega
      have hsub : (j : M₁) - (n : M₁) = (k : M₁) := by
        have h1 : (n : M₁) + (k : M₁) = (j : M₁) := by exact_mod_cast (by omega : n + k = j)
        linear_combination -h1
      have hinv' : ((P.coeff j)⁻¹)′ = (k : M₁) * η_τ * (P.coeff j)⁻¹ := by
        have h1 : (P.coeff j * (P.coeff j)⁻¹)′ = 0 := by rw [mul_inv_cancel₀ hne]; simp
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
        have hp' : (P.coeff j)′ = -((k : M₁) * η_τ * P.coeff j) := by
          rw [← hsub]; linear_combination hc
        rw [hp'] at h1
        field_simp [hne] at h1 ⊢
        linear_combination h1
      exact inv_ne_zero hne (hhom k hk (P.coeff j)⁻¹ hinv')
  refine ⟨P.coeff n, ?_⟩
  ext j
  rw [coeff_C_mul_X_pow]
  by_cases hjn : j = n
  · subst hjn; simp
  · rw [if_neg hjn, hcoeff0 j hjn]

set_option maxHeartbeats 1600000 in
/-- **Necessity of `(a / η)′ = 0` (`tan_poly` degree-1 obstruction)** in the presence of any
special part `evalSpecF t spec`: proved via the Möbius substitution `τ = (1 + i t)/(1 − i t)` and
`ResAlg.residue_exp_point` at the normal constant point `τ = −1`. -/
theorem tan_poly_lead_of_lift {F₀ K : Type u} [Field F₀] [Field K] [Algebra F₀ K]
    [Differential F₀] [Differential K] [DifferentialAlgebra F₀ K] [CharZero K]
    (t : K) (hgen : adjoin F₀ {t} = (⊤ : IntermediateField F₀ K)) (η : F₀) (hη : η ≠ 0)
    (ht1 : 1 + t ^ 2 ≠ 0) (ht : t′ = algebraMap F₀ K η * (1 + t ^ 2))
    (a c : F₀) (spec : List (F₀ × F₀))
    (E : Type u) [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E]
    (hE : IsElementaryExtension K E) (g : E)
    (hg : g′ = algebraMap K E ((algebraMap F₀ K a * t + algebraMap F₀ K c) + evalSpecF t spec))
    (F₁ : IntermediateField (constants E) E) (hcl : DerivClosed F₁)
    (hF₀ : ∀ f : F₀, algebraMap K E (algebraMap F₀ K f) ∈ F₁)
    (hsys₁ : ∀ n : ℕ, 0 < n → ∀ u v : E, u ∈ F₁ → v ∈ F₁ →
      u′ = -(2 * (n : E) * algebraMap K E (algebraMap F₀ K η) * v) →
      v′ = 2 * (n : E) * algebraMap K E (algebraMap F₀ K η) * u → u = 0 ∧ v = 0) :
    (a / η)′ = 0 := by
  classical
  set ψ := algebraMap K E
  have hcharE : CharZero E := charZero_of_injective_algebraMap ψ.injective
  have hcharF₀ : CharZero F₀ := ⟨fun x y h ↦ by
    have := congrArg (algebraMap F₀ K) h; simpa using this⟩
  let Cc := constants E
  let _ : Differential Cc := ⟨0⟩
  have : DifferentialAlgebra Cc E := ⟨fun z ↦ z.2⟩
  letI : Differential F₁ := differentialOfDerivClosed hcl
  have : DifferentialAlgebra F₁ E := differentialAlgebra_of_derivClosed hcl
  have hcharF₁ : CharZero F₁ := ⟨fun x y h ↦ by
    have := congrArg (fun z : F₁ ↦ (z : E)) h; simpa using this⟩
  let j₀ : F₀ →+* E := ψ.comp (algebraMap F₀ K)
  have hj₀' : ∀ f : F₀, (j₀ f)′ = j₀ f′ := fun f ↦ by
    change (ψ (algebraMap F₀ K f))′ = ψ (algebraMap F₀ K f′)
    rw [deriv_algebraMap, deriv_algebraMap]
  let j : F₀ →+* F₁ := j₀.codRestrict _ hF₀
  have hj : ∀ x : F₀, j x′ = (j x)′ := fun x ↦ Subtype.ext (hj₀' x).symm
  set η₁ : F₁ := j η
  have hη₁ : η₁ ≠ 0 := (_root_.map_ne_zero j).mpr hη
  set tE := ψ t
  have hconstF : ∀ z : E, z′ = 0 → z ∈ F₁ := fun z hz ↦ F₁.algebraMap_mem (⟨z, hz⟩ : Cc)
  obtain ⟨κ, S, cc, u, v, hdata, hv, heq⟩ := liouville_strong hE _ g hg
  set B : IntermediateField F₁ E := F₁⟮tE⟯
  have hBconst : ∀ z : E, z′ = 0 → z ∈ B := fun z hz ↦ B.algebraMap_mem ⟨z, hconstF z hz⟩
  have hBt : tE ∈ B := mem_adjoin_simple_self _ tE
  let T : IntermediateField F₀ K :=
    { carrier := {k | ψ k ∈ B}
      mul_mem' := fun {k l} hk hl ↦ by change ψ (k * l) ∈ B; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ B; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by change ψ (k + l) ∈ B; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ B; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun f ↦ B.algebraMap_mem (j f)
      inv_mem' := fun k hk ↦ by change ψ k⁻¹ ∈ B; rw [map_inv₀]; exact inv_mem hk }
  have hT' : T = ⊤ := by rw [eq_top_iff, ← hgen, adjoin_le_iff]; rintro k rfl; exact hBt
  have hKB : ∀ k : K, ψ k ∈ B := fun k ↦ show k ∈ T from hT' ▸ IntermediateField.mem_top
  have hcf : ∀ z ∈ constField K E, z ∈ B := by
    let N : IntermediateField K E := { B.toSubfield with algebraMap_mem' := hKB }
    have : constField K E ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBconst z hz
    exact fun z hz ↦ this hz
  have hsysF₁ : ∀ n : ℕ, 0 < n → ∀ u1 v1 : F₁, u1′ = -(2 * (n : F₁) * η₁ * v1) →
      v1′ = 2 * (n : F₁) * η₁ * u1 → u1 = 0 ∧ v1 = 0 := by
    intro n hn u1 v1 hu1 hv1
    have huE : (u1 : E)′ = -(2 * (n : E) * ψ (algebraMap F₀ K η) * (v1 : E)) := by
      have := congrArg (algebraMap F₁ E) hu1
      rw [← deriv_algebraMap, map_neg, map_mul, map_mul, map_mul, map_ofNat, map_natCast] at this
      exact this
    have hvE : (v1 : E)′ = 2 * (n : E) * ψ (algebraMap F₀ K η) * (u1 : E) := by
      have := congrArg (algebraMap F₁ E) hv1
      rw [← deriv_algebraMap, map_mul, map_mul, map_mul, map_ofNat, map_natCast] at this
      exact this
    obtain ⟨hu0, hv0⟩ := hsys₁ n hn u1.1 v1.1 u1.2 v1.2 huE hvE
    exact ⟨Subtype.ext hu0, Subtype.ext hv0⟩
  -- Embed `E` into `Ē = AlgebraicClosure E`, adjoin `i`, and pass to `M₁⟮τ⟯`
  set Ē := AlgebraicClosure E
  set ι : E →+* Ē := algebraMap E Ē
  have : CharZero Ē := charZero_of_injective_algebraMap ι.injective
  have : DifferentialAlgebra F₁ Ē := ⟨fun z ↦ by
    rw [IsScalarTower.algebraMap_apply F₁ E Ē, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply F₁ E Ē]⟩
  obtain ⟨i, hi⟩ : ∃ i : Ē, i ^ 2 = -1 := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have hi0 : i ≠ 0 := fun h0 ↦ by rw [h0] at hi; norm_num at hi
  have hi' : i′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hi
  have hint_i : IsIntegral F₁ i :=
    IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hi]; exact isIntegral_one.neg)
  have hMc : DerivClosed (IntermediateField.adjoin F₁ ({i} : Set Ē)) := by
    have h := (derivClosed_bot (F := F₁) (K := Ē)).adjoin_set {i} (by
      intro w hw; rw [Set.mem_singleton_iff.mp hw, hi']; exact zero_mem _)
    rwa [bot_sup_eq] at h
  set M₁ := IntermediateField.adjoin F₁ ({i} : Set Ē)
  letI : Differential M₁ := differentialOfDerivClosed hMc
  have : DifferentialAlgebra M₁ Ē := differentialAlgebra_of_derivClosed hMc
  have : DifferentialAlgebra F₁ M₁ := ⟨fun z ↦ Subtype.ext (deriv_algebraMap (B := Ē) z)⟩
  have : CharZero M₁ := charZero_of_injective_algebraMap (algebraMap F₁ M₁).injective
  set iM : M₁ := ⟨i, mem_adjoin_simple_self F₁ i⟩
  have hiM2 : iM ^ 2 = -1 := Subtype.ext (by change i ^ 2 = -1; exact hi)
  have hiM0 : iM ≠ 0 := fun h0 ↦ hi0 (congrArg Subtype.val h0)
  have hgenM₁ := adjoin_simple_le_subfield_closure (F := F₁) (E := Ē) i hint_i
  set tĒ : Ē := ι tE
  have htĒ1 : 1 + tĒ ^ 2 ≠ 0 := by
    rw [show tĒ = ι (ψ t) from rfl, ← map_pow, ← map_one ι, ← map_add,
      ← map_pow, ← map_one ψ, ← map_add]
    exact (_root_.map_ne_zero ι).mpr ((_root_.map_ne_zero ψ).mpr ht1)
  have hpq : (1 + i * tĒ) * (1 - i * tĒ) = 1 + tĒ ^ 2 := by
    linear_combination (-tĒ ^ 2) * hi
  have hp0 : 1 + i * tĒ ≠ 0 := fun h0 ↦ htĒ1 (by rw [← hpq, h0, zero_mul])
  have hq0 : 1 - i * tĒ ≠ 0 := fun h0 ↦ htĒ1 (by rw [← hpq, h0, mul_zero])
  set τ : Ē := (1 + i * tĒ) / (1 - i * tĒ) with hτdef
  have hτ0 : τ ≠ 0 := div_ne_zero hp0 hq0
  have htĒ' : tĒ′ = algebraMap F₁ Ē η₁ * (1 + tĒ ^ 2) := by
    change (ι (ψ t))′ = _
    rw [deriv_algebraMap, deriv_algebraMap, ht, map_mul, map_add, map_one, map_pow,
      map_mul, map_add, map_one, map_pow]
    rfl
  set η_τ : M₁ := 2 * iM * algebraMap F₁ M₁ η₁
  have hτ' : τ′ = algebraMap M₁ Ē η_τ * τ := by
    change ((1 + i * tĒ) / (1 - i * tĒ))′ = (2 * i * algebraMap F₁ Ē η₁) * ((1 + i * tĒ) / (1 - i * tĒ))
    exact mobius_deriv_tau i tĒ (algebraMap F₁ Ē η₁) hi hq0 htĒ'
  have htr_τ : Transcendental M₁ τ := by
    refine transcendental_exponential η_τ hτ0 hτ' fun n hn z hz ↦ ?_
    refine no_exp_i_of_hsys iM hiM2 hgenM₁ η₁ hsysF₁ n (Nat.pos_of_ne_zero hn) z ?_
    rw [hz]; simp only [η_τ]; ring
  -- `ι (F₁⟮tE⟯) ⊆ M₁⟮τ⟯`
  obtain ⟨hτ1_0, ht_τ⟩ := mobius_inv_t i tĒ τ hi hq0 hτdef
  have htĒ_mem : tĒ ∈ M₁⟮τ⟯ := by
    rw [ht_τ]
    have hi_mem : i ∈ M₁⟮τ⟯ := (M₁⟮τ⟯).algebraMap_mem iM
    have hτ_mem : τ ∈ M₁⟮τ⟯ := mem_adjoin_simple_self M₁ τ
    exact div_mem (mul_mem (neg_mem hi_mem) (sub_mem hτ_mem (one_mem _)))
      (add_mem hτ_mem (one_mem _))
  have hB_sub : ∀ z ∈ B, ι z ∈ M₁⟮τ⟯ := by
    let B' : IntermediateField F₁ E :=
      { carrier := {z | ι z ∈ M₁⟮τ⟯}
        mul_mem' := fun {x y} hx hy ↦ by show ι (x * y) ∈ M₁⟮τ⟯; rw [map_mul]; exact mul_mem hx hy
        one_mem' := by show ι 1 ∈ M₁⟮τ⟯; rw [map_one]; exact one_mem _
        add_mem' := fun {x y} hx hy ↦ by show ι (x + y) ∈ M₁⟮τ⟯; rw [map_add]; exact add_mem hx hy
        zero_mem' := by show ι 0 ∈ M₁⟮τ⟯; rw [map_zero]; exact zero_mem _
        algebraMap_mem' := fun x ↦ (M₁⟮τ⟯).algebraMap_mem (algebraMap F₁ M₁ x)
        inv_mem' := fun x hx ↦ by show ι x⁻¹ ∈ M₁⟮τ⟯; rw [map_inv₀]; exact inv_mem hx }
    have hle : B ≤ B' := adjoin_le_iff.mpr (by rintro w rfl; exact htĒ_mem)
    exact fun z hz ↦ hle hz
  set kM : F₀ →+* M₁ := (algebraMap F₁ M₁).comp j
  have hkM_E : ∀ x : F₀, algebraMap M₁ Ē (kM x) = ι (ψ (algebraMap F₀ K x)) := fun _ ↦ rfl
  set specM : List (M₁ × M₁) := spec.map fun p ↦ (kM p.1, kM p.2)
  have hspec_len : specM.length = spec.length := List.length_map _
  have hspec_ev : ι (ψ (evalSpecF t spec)) = evalSpecF tĒ specM := by
    clear hg heq
    induction spec with
    | nil => simp [specM, evalSpecF]
    | cons hd tl ih =>
      rcases hd with ⟨b₁, b₂⟩
      simp only [specM, List.map_cons, evalSpecF, List.length_map, map_add, map_div₀, map_mul,
        map_pow, map_one, ih, hkM_E]
      rfl
  set m := specM.length
  set S_poly := specNum iM specM
  set aM := kM a
  set cM := kM c
  set B_num : M₁[X] :=
    (C (cM - iM * aM) * (X + 1) + C (2 * iM * aM)) * X ^ m + (X + 1) * S_poly
  have hLHS : aeval τ B_num / aeval τ ((X - C (-1 : M₁)) * X ^ m) =
      ι (ψ ((algebraMap F₀ K a * t + algebraMap F₀ K c) + evalSpecF t spec)) := by
    have hspec_τ := specNum_aeval iM hiM2 tĒ τ hτdef htĒ1 specM
    simp only [map_add, map_mul]
    rw [hspec_ev, ← hspec_τ, ← hkM_E a, ← hkM_E c]
    change _ = (algebraMap M₁ Ē aM * tĒ + algebraMap M₁ Ē cM) + aeval τ S_poly / τ ^ m
    have hlin : algebraMap M₁ Ē aM * tĒ + algebraMap M₁ Ē cM =
        ((algebraMap M₁ Ē cM - i * algebraMap M₁ Ē aM) * (τ + 1) +
          2 * i * algebraMap M₁ Ē aM) / (τ + 1) := by
      rw [ht_τ, mul_div_assoc', div_add' _ _ _ hτ1_0]
      congr 1
      change algebraMap M₁ Ē aM * (-i * (τ - 1)) + algebraMap M₁ Ē cM * (τ + 1) =
        (algebraMap M₁ Ē cM - i * algebraMap M₁ Ē aM) * (τ + 1) + 2 * i * algebraMap M₁ Ē aM
      ring
    rw [hlin]
    have hτm : τ ^ m ≠ 0 := pow_ne_zero m hτ0
    rw [div_add_div _ _ hτ1_0 hτm]
    have hden1 : aeval τ (X - C (-1 : M₁)) = τ + 1 := by
      rw [map_sub, aeval_X, aeval_C, map_neg, map_one, sub_neg_eq_add]
    have hden2 : aeval τ (X ^ m : M₁[X]) = τ ^ m := by
      rw [map_pow, aeval_X]
    rw [hden1, hden2]
    congr 1
    simp only [B_num, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat, aeval_C, aeval_X]
    rfl
  let c' : κ → M₁ := fun l ↦
    if hl : l ∈ S then algebraMap F₁ M₁ ⟨cc l, hconstF _ (hdata l hl).1⟩ else 0
  have hc' : ∀ l ∈ S, (c' l)′ = 0 := fun l hl ↦ by
    simp only [c', dif_pos hl, deriv_algebraMap]
    have h0 : (⟨cc l, hconstF _ (hdata l hl).1⟩ : F₁)′ = 0 := Subtype.ext (hdata l hl).1
    rw [h0, map_zero]
  have hliouv : aeval τ B_num / aeval τ ((X - C (-1 : M₁)) * X ^ m) =
      ∑ l ∈ S, algebraMap M₁ Ē (c' l) * logDeriv (ι (u l)) + (ι v)′ := by
    rw [hLHS, heq, map_add, map_sum, deriv_algebraMap]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [map_mul, logDeriv_algebraMap]
    simp only [c', dif_pos hl]
    rfl
  have hηα : η_τ * (-1 : M₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hiM0) ((_root_.map_ne_zero _).mpr hη₁))
      (neg_ne_zero.mpr one_ne_zero)
  have hs₁ : (X ^ m : M₁[X]).eval (-1) ≠ 0 := by
    rw [eval_pow, eval_X]
    exact pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨N, hN', hres⟩ := residue_exp_point (F := M₁) τ htr_τ η_τ hτ' S c'
    (fun l ↦ ι (u l))
    (fun l hl ↦ ⟨hB_sub _ (hcf _ (hdata l hl).2.1), (_root_.map_ne_zero ι).mpr (hdata l hl).2.2⟩)
    hc' (ι v) (hB_sub _ (hcf _ hv)) (-1) (by simp) hηα B_num (X ^ m) hs₁ hliouv
  have hBeval : B_num.eval (-1) = 2 * iM * aM * (-1 : M₁) ^ m := by
    simp only [B_num, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one,
      neg_add_cancel, mul_zero, zero_mul, zero_add, add_zero]
  rw [hBeval, eval_pow, eval_X] at hres
  have hm1 : (-1 : M₁) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  have h2i : 2 * iM ≠ 0 := mul_ne_zero two_ne_zero hiM0
  have ha_eq : aM / algebraMap F₁ M₁ η₁ = -N := by
    have hηM0 : algebraMap F₁ M₁ η₁ ≠ 0 := (_root_.map_ne_zero _).mpr hη₁
    have h1 : 2 * iM * aM = 2 * iM * (-N * algebraMap F₁ M₁ η₁) := by
      refine mul_right_cancel₀ hm1 ?_
      calc 2 * iM * aM * (-1 : M₁) ^ m = N * (η_τ * -1 * (-1 : M₁) ^ m) := hres
        _ = 2 * iM * (-N * algebraMap F₁ M₁ η₁) * (-1 : M₁) ^ m := by simp only [η_τ]; ring
    have h2 : aM = -N * algebraMap F₁ M₁ η₁ := mul_left_cancel₀ h2i h1
    rw [h2, mul_div_cancel_right₀ _ hηM0]
  have hdiv_M : (kM (a / η))′ = 0 := by
    rw [map_div₀]
    change (aM / algebraMap F₁ M₁ η₁)′ = 0
    rw [ha_eq, map_neg, hN', neg_zero]
  have hdiv_j : kM ((a / η)′) = 0 := by
    change algebraMap F₁ M₁ (j (a / η)′) = 0
    rw [hj, ← deriv_algebraMap]
    exact hdiv_M
  exact kM.injective (hdiv_j.trans (map_zero kM).symm)

set_option maxHeartbeats 1600000 in
/-- **`tan_special` (necessity of the coupled `2 × 2` Risch system at top order `m = k₀ + 1`)**:
an elementary integral of `c + evalSpecF t ((b₁, b₂) :: rest)` forces the coupled `2 × 2` system
`β′ − 2 m η γ = b₁`, `γ′ + 2 m η β = b₂` to have a solution in `F₁`. -/
theorem tan_special {F₀ K : Type u} [Field F₀] [Field K] [Algebra F₀ K]
    [Differential F₀] [Differential K] [DifferentialAlgebra F₀ K] [CharZero K]
    (t : K) (hgen : adjoin F₀ {t} = (⊤ : IntermediateField F₀ K)) (η : F₀) (hη : η ≠ 0)
    (ht1 : 1 + t ^ 2 ≠ 0) (ht : t′ = algebraMap F₀ K η * (1 + t ^ 2))
    (c b₁ b₂ : F₀) (rest : List (F₀ × F₀))
    (E : Type u) [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E]
    (hE : IsElementaryExtension K E) (g : E)
    (hg : g′ = algebraMap K E (algebraMap F₀ K c + evalSpecF t ((b₁, b₂) :: rest)))
    (F₁ : IntermediateField (constants E) E) (hcl : DerivClosed F₁)
    (hF₀ : ∀ f : F₀, algebraMap K E (algebraMap F₀ K f) ∈ F₁)
    (hsys₁ : ∀ n : ℕ, 0 < n → ∀ u v : E, u ∈ F₁ → v ∈ F₁ →
      u′ = -(2 * (n : E) * algebraMap K E (algebraMap F₀ K η) * v) →
      v′ = 2 * (n : E) * algebraMap K E (algebraMap F₀ K η) * u → u = 0 ∧ v = 0) :
    let m := rest.length + 1
    ∃ β γ : E, β ∈ F₁ ∧ γ ∈ F₁ ∧
      β′ - 2 * (m : E) * algebraMap K E (algebraMap F₀ K η) * γ =
        algebraMap K E (algebraMap F₀ K b₁) ∧
      γ′ + 2 * (m : E) * algebraMap K E (algebraMap F₀ K η) * β =
        algebraMap K E (algebraMap F₀ K b₂) := by
  classical
  set m := rest.length + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  set ψ := algebraMap K E
  have hcharE : CharZero E := charZero_of_injective_algebraMap ψ.injective
  have hcharF₀ : CharZero F₀ := ⟨fun x y h ↦ by
    have := congrArg (algebraMap F₀ K) h; simpa using this⟩
  let Cc := constants E
  let _ : Differential Cc := ⟨0⟩
  have : DifferentialAlgebra Cc E := ⟨fun z ↦ z.2⟩
  letI : Differential F₁ := differentialOfDerivClosed hcl
  have : DifferentialAlgebra F₁ E := differentialAlgebra_of_derivClosed hcl
  have hcharF₁ : CharZero F₁ := ⟨fun x y h ↦ by
    have := congrArg (fun z : F₁ ↦ (z : E)) h; simpa using this⟩
  let j₀ : F₀ →+* E := ψ.comp (algebraMap F₀ K)
  let j : F₀ →+* F₁ := j₀.codRestrict _ hF₀
  set η₁ : F₁ := j η
  have hη₁ : η₁ ≠ 0 := (_root_.map_ne_zero j).mpr hη
  set tE := ψ t
  have hconstF : ∀ z : E, z′ = 0 → z ∈ F₁ := fun z hz ↦ F₁.algebraMap_mem (⟨z, hz⟩ : Cc)
  obtain ⟨κ, S, cc, u, v, hdata, hv, heq⟩ := liouville_strong hE _ g hg
  set B : IntermediateField F₁ E := F₁⟮tE⟯
  have hBconst : ∀ z : E, z′ = 0 → z ∈ B := fun z hz ↦ B.algebraMap_mem ⟨z, hconstF z hz⟩
  have hBt : tE ∈ B := mem_adjoin_simple_self _ tE
  let T : IntermediateField F₀ K :=
    { carrier := {k | ψ k ∈ B}
      mul_mem' := fun {k l} hk hl ↦ by change ψ (k * l) ∈ B; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ B; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by change ψ (k + l) ∈ B; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ B; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun f ↦ B.algebraMap_mem (j f)
      inv_mem' := fun k hk ↦ by change ψ k⁻¹ ∈ B; rw [map_inv₀]; exact inv_mem hk }
  have hT' : T = ⊤ := by rw [eq_top_iff, ← hgen, adjoin_le_iff]; rintro k rfl; exact hBt
  have hKB : ∀ k : K, ψ k ∈ B := fun k ↦ show k ∈ T from hT' ▸ IntermediateField.mem_top
  have hcf : ∀ z ∈ constField K E, z ∈ B := by
    let N : IntermediateField K E := { B.toSubfield with algebraMap_mem' := hKB }
    have : constField K E ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBconst z hz
    exact fun z hz ↦ this hz
  have hsysF₁ : ∀ n : ℕ, 0 < n → ∀ u1 v1 : F₁, u1′ = -(2 * (n : F₁) * η₁ * v1) →
      v1′ = 2 * (n : F₁) * η₁ * u1 → u1 = 0 ∧ v1 = 0 := by
    intro n hn u1 v1 hu1 hv1
    have huE : (u1 : E)′ = -(2 * (n : E) * ψ (algebraMap F₀ K η) * (v1 : E)) := by
      have := congrArg (algebraMap F₁ E) hu1
      rw [← deriv_algebraMap, map_neg, map_mul, map_mul, map_mul, map_ofNat, map_natCast] at this
      exact this
    have hvE : (v1 : E)′ = 2 * (n : E) * ψ (algebraMap F₀ K η) * (u1 : E) := by
      have := congrArg (algebraMap F₁ E) hv1
      rw [← deriv_algebraMap, map_mul, map_mul, map_mul, map_ofNat, map_natCast] at this
      exact this
    obtain ⟨hu0, hv0⟩ := hsys₁ n hn u1.1 v1.1 u1.2 v1.2 huE hvE
    exact ⟨Subtype.ext hu0, Subtype.ext hv0⟩
  -- Embed into `Ē = AlgebraicClosure E` and `M₁ = F₁(i)`
  set Ē := AlgebraicClosure E
  set ι : E →+* Ē := algebraMap E Ē
  have : CharZero Ē := charZero_of_injective_algebraMap ι.injective
  have : DifferentialAlgebra F₁ Ē := ⟨fun z ↦ by
    rw [IsScalarTower.algebraMap_apply F₁ E Ē, deriv_algebraMap, deriv_algebraMap,
      ← IsScalarTower.algebraMap_apply F₁ E Ē]⟩
  obtain ⟨i, hi⟩ : ∃ i : Ē, i ^ 2 = -1 := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have hi0 : i ≠ 0 := fun h0 ↦ by rw [h0] at hi; norm_num at hi
  have hi' : i′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hi
  have hint_i : IsIntegral F₁ i :=
    IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hi]; exact isIntegral_one.neg)
  have hMc : DerivClosed (IntermediateField.adjoin F₁ ({i} : Set Ē)) := by
    have h := (derivClosed_bot (F := F₁) (K := Ē)).adjoin_set {i} (by
      intro w hw; rw [Set.mem_singleton_iff.mp hw, hi']; exact zero_mem _)
    rwa [bot_sup_eq] at h
  set M₁ := IntermediateField.adjoin F₁ ({i} : Set Ē)
  letI : Differential M₁ := differentialOfDerivClosed hMc
  have : DifferentialAlgebra M₁ Ē := differentialAlgebra_of_derivClosed hMc
  have : DifferentialAlgebra F₁ M₁ := ⟨fun z ↦ Subtype.ext (deriv_algebraMap (B := Ē) z)⟩
  have : CharZero M₁ := charZero_of_injective_algebraMap (algebraMap F₁ M₁).injective
  set iM : M₁ := ⟨i, mem_adjoin_simple_self F₁ i⟩
  have hiM2 : iM ^ 2 = -1 := Subtype.ext (by change i ^ 2 = -1; exact hi)
  have hiM' : iM′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hiM2
  have hiM0 : iM ≠ 0 := fun h0 ↦ hi0 (congrArg Subtype.val h0)
  have hgenM₁ := adjoin_simple_le_subfield_closure (F := F₁) (E := Ē) i hint_i
  set tĒ : Ē := ι tE
  have htĒ1 : 1 + tĒ ^ 2 ≠ 0 := by
    rw [show tĒ = ι (ψ t) from rfl, ← map_pow, ← map_one ι, ← map_add,
      ← map_pow, ← map_one ψ, ← map_add]
    exact (_root_.map_ne_zero ι).mpr ((_root_.map_ne_zero ψ).mpr ht1)
  have hpq : (1 + i * tĒ) * (1 - i * tĒ) = 1 + tĒ ^ 2 := by
    linear_combination (-tĒ ^ 2) * hi
  have hp0 : 1 + i * tĒ ≠ 0 := fun h0 ↦ htĒ1 (by rw [← hpq, h0, zero_mul])
  have hq0 : 1 - i * tĒ ≠ 0 := fun h0 ↦ htĒ1 (by rw [← hpq, h0, mul_zero])
  set τ : Ē := (1 + i * tĒ) / (1 - i * tĒ) with hτdef
  have hτ0 : τ ≠ 0 := div_ne_zero hp0 hq0
  have htĒ' : tĒ′ = algebraMap F₁ Ē η₁ * (1 + tĒ ^ 2) := by
    change (ι (ψ t))′ = _
    rw [deriv_algebraMap, deriv_algebraMap, ht, map_mul, map_add, map_one, map_pow,
      map_mul, map_add, map_one, map_pow]
    rfl
  set η_τ : M₁ := 2 * iM * algebraMap F₁ M₁ η₁
  have hτ' : τ′ = algebraMap M₁ Ē η_τ * τ := by
    change ((1 + i * tĒ) / (1 - i * tĒ))′ = (2 * i * algebraMap F₁ Ē η₁) * ((1 + i * tĒ) / (1 - i * tĒ))
    exact mobius_deriv_tau i tĒ (algebraMap F₁ Ē η₁) hi hq0 htĒ'
  have hhom_M₁ : ∀ n : ℕ, 0 < n → ∀ z : M₁, z′ = (n : M₁) * η_τ * z → z = 0 := by
    intro n hn z hz
    refine no_exp_i_of_hsys iM hiM2 hgenM₁ η₁ hsysF₁ n hn z ?_
    rw [hz]; simp only [η_τ]; ring
  have htr_τ : Transcendental M₁ τ :=
    transcendental_exponential η_τ hτ0 hτ' fun n hn z hz ↦
      hhom_M₁ n (Nat.pos_of_ne_zero hn) z hz
  obtain ⟨hτ1_0, ht_τ⟩ := mobius_inv_t i tĒ τ hi hq0 hτdef
  have htĒ_mem : tĒ ∈ M₁⟮τ⟯ := by
    rw [ht_τ]
    have hi_mem : i ∈ M₁⟮τ⟯ := (M₁⟮τ⟯).algebraMap_mem iM
    have hτ_mem : τ ∈ M₁⟮τ⟯ := mem_adjoin_simple_self M₁ τ
    exact div_mem (mul_mem (neg_mem hi_mem) (sub_mem hτ_mem (one_mem _)))
      (add_mem hτ_mem (one_mem _))
  have hB_sub : ∀ z ∈ B, ι z ∈ M₁⟮τ⟯ := by
    let B' : IntermediateField F₁ E :=
      { carrier := {z | ι z ∈ M₁⟮τ⟯}
        mul_mem' := fun {x y} hx hy ↦ by show ι (x * y) ∈ M₁⟮τ⟯; rw [map_mul]; exact mul_mem hx hy
        one_mem' := by show ι 1 ∈ M₁⟮τ⟯; rw [map_one]; exact one_mem _
        add_mem' := fun {x y} hx hy ↦ by show ι (x + y) ∈ M₁⟮τ⟯; rw [map_add]; exact add_mem hx hy
        zero_mem' := by show ι 0 ∈ M₁⟮τ⟯; rw [map_zero]; exact zero_mem _
        algebraMap_mem' := fun x ↦ (M₁⟮τ⟯).algebraMap_mem (algebraMap F₁ M₁ x)
        inv_mem' := fun x hx ↦ by show ι x⁻¹ ∈ M₁⟮τ⟯; rw [map_inv₀]; exact inv_mem hx }
    have hle : B ≤ B' := adjoin_le_iff.mpr (by rintro w rfl; exact htĒ_mem)
    exact fun z hz ↦ hle hz
  set kM : F₀ →+* M₁ := (algebraMap F₁ M₁).comp j
  have hkM_E : ∀ x : F₀, algebraMap M₁ Ē (kM x) = ι (ψ (algebraMap F₀ K x)) := fun _ ↦ rfl
  set restM : List (M₁ × M₁) := rest.map fun p ↦ (kM p.1, kM p.2)
  have hrest_len : restM.length = rest.length := List.length_map _
  set specM : List (M₁ × M₁) := (kM b₁, kM b₂) :: restM
  have hspec_len : specM.length = m := by simp [specM, hrest_len, m]
  have hspec_ev : ι (ψ (evalSpecF t ((b₁, b₂) :: rest))) = evalSpecF tĒ specM := by
    clear hg heq
    have htl : ∀ L : List (F₀ × F₀),
        ι (ψ (evalSpecF t L)) = evalSpecF tĒ (L.map fun p ↦ (kM p.1, kM p.2)) := by
      intro L
      induction L with
      | nil => simp [evalSpecF]
      | cons hd tl ih =>
        rcases hd with ⟨p₁, p₂⟩
        simp only [List.map_cons, evalSpecF, List.length_map, map_add, map_div₀, map_mul,
          map_pow, map_one, ih, hkM_E]
        rfl
    exact htl ((b₁, b₂) :: rest)
  set Λ : M₁[X] := C (kM c) * X ^ m + specNum iM specM
  have hLHS : aeval τ Λ / τ ^ m =
      ι (ψ (algebraMap F₀ K c + evalSpecF t ((b₁, b₂) :: rest))) := by
    have hspec_τ := specNum_aeval iM hiM2 tĒ τ hτdef htĒ1 specM
    rw [hspec_len] at hspec_τ
    simp only [map_add]
    rw [hspec_ev, ← hspec_τ, ← hkM_E c]
    simp only [Λ, map_add, map_mul, map_pow, aeval_C, aeval_X]
    have hτm : τ ^ m ≠ 0 := pow_ne_zero m hτ0
    rw [add_div, mul_div_assoc, div_self hτm, mul_one]
  -- Lift into `M₁⟮τ⟯` and apply `exists_rde_solutions_of_liouville_laurent` at `j = 0` and `j = 2 m`
  have hwτ : τ′ = aeval τ (C η_τ * X) := by rw [map_mul, aeval_C, aeval_X, hτ']
  let _ := algebraAdjoinSimple (F := M₁) τ
  let _ : Differential M₁[X] := polynomialOfDeriv (C η_τ * X)
  let _ : Differential M₁⟮τ⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple τ _ hwτ)
  have : IsFractionRing M₁[X] M₁⟮τ⟯ := isFractionRing_adjoin_simple τ htr_τ
  have : DifferentialAlgebra M₁[X] M₁⟮τ⟯ := differentialAlgebra_adjoin_simple τ _ hwτ
  have hconstE := no_poly_const_of_no_exp η_τ hhom_M₁
  let c' : κ → M₁ := fun l ↦
    if hl : l ∈ S then algebraMap F₁ M₁ ⟨cc l, hconstF _ (hdata l hl).1⟩ else 0
  let u' : κ → M₁⟮τ⟯ := fun l ↦
    if hl : l ∈ S then ⟨ι (u l), hB_sub _ (hcf _ (hdata l hl).2.1)⟩ else 1
  let v' : M₁⟮τ⟯ := ⟨ι v, hB_sub _ (hcf _ hv)⟩
  have hu' : ∀ l ∈ S, u' l ≠ 0 := fun l hl h0 ↦ by
    simp only [u', dif_pos hl] at h0
    exact ((_root_.map_ne_zero ι).mpr (hdata l hl).2.2) (congrArg Subtype.val h0)
  have hcoeC : ∀ x : M₁, ((algebraMap M₁[X] M₁⟮τ⟯ (C x) : M₁⟮τ⟯) : Ē) = algebraMap M₁ Ē x :=
    fun x ↦ by rw [algebraMap_adjoinSimple, aeval_C]
  have hlog : ∀ l ∈ S, ((logDeriv (u' l) : M₁⟮τ⟯) : Ē) = logDeriv (ι (u l)) := fun l hl ↦ by
    simp only [u', dif_pos hl, logDeriv, IntermediateField.coe_div]; rfl
  have h' : algebraMap M₁[X] M₁⟮τ⟯ Λ / algebraMap M₁[X] M₁⟮τ⟯ X ^ m =
      ∑ l ∈ S, algebraMap M₁[X] M₁⟮τ⟯ (C (c' l)) * logDeriv (u' l) + v'′ := by
    apply Subtype.ext
    have hv_der : ι v′ = (ι v)′ := (deriv_algebraMap v).symm
    rw [IntermediateField.coe_div, IntermediateField.coe_pow, algebraMap_adjoinSimple,
      algebraMap_adjoinSimple, aeval_X, hLHS, heq, map_add, map_sum, hv_der,
      IntermediateField.coe_add, AddSubmonoidClass.coe_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [IntermediateField.coe_mul, hcoeC, hlog l hl, map_mul, logDeriv_algebraMap]
    simp only [c', dif_pos hl]
    rfl
  obtain ⟨y₀, hy₀⟩ := exists_rde_solutions_of_liouville_laurent (K := M₁⟮τ⟯) η_τ (fun _ ↦ rfl)
    hconstE S c' u' hu' v' Λ m h' 0 (by omega)
  obtain ⟨y₂, hy₂⟩ := exists_rde_solutions_of_liouville_laurent (K := M₁⟮τ⟯) η_τ (fun _ ↦ rfl)
    hconstE S c' u' hu' v' Λ m h' (2 * m) (by omega)
  have hΛ0 : Λ.coeff 0 = (4 : M₁)⁻¹ ^ m * (kM b₂ + iM * kM b₁) := by
    rw [show Λ = C (kM c) * X ^ m + specNum iM specM from rfl, coeff_add, coeff_C_mul_X_pow,
      if_neg (by omega : 0 ≠ m), zero_add]
    simp only [specM, specNum_coeff_zero, hrest_len, m]
  have hΛ2 : Λ.coeff (2 * m) = (4 : M₁)⁻¹ ^ m * (kM b₂ - iM * kM b₁) := by
    rw [show Λ = C (kM c) * X ^ m + specNum iM specM from rfl, coeff_add, coeff_C_mul_X_pow,
      if_neg (by omega : 2 * m ≠ m), zero_add]
    have hidx : 2 * m = 2 * (restM.length + 1) := by rw [hrest_len]
    rw [hidx, specNum_coeff_top, hrest_len]
  have h4m' : (((4 : M₁) ^ m))′ = 0 := by
    have h4n : ((4 : M₁) ^ m) = ((4 ^ m : ℕ) : M₁) := by push_cast; rfl
    rw [h4n]
    exact Derivation.map_natCast (Differential.deriv : Derivation ℤ M₁ M₁) (4 ^ m)
  set z : M₁ := (4 : M₁) ^ m * y₀
  set w : M₁ := (4 : M₁) ^ m * y₂
  have h4_cancel : (4 : M₁) ^ m * (4 : M₁)⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hz : z′ - 2 * (m : M₁) * iM * algebraMap F₁ M₁ η₁ * z = kM b₂ + iM * kM b₁ := by
    have hd : z′ = (4 : M₁) ^ m * y₀′ := by
      simp only [z]
      rw [Derivation.leibniz, h4m']
      simp only [smul_eq_mul, mul_zero, add_zero]
    have heq0 := congrArg (fun x : M₁ ↦ (4 : M₁) ^ m * x) hy₀
    rw [hΛ0] at heq0
    have hR0 : (4 : M₁) ^ m * ((4 : M₁)⁻¹ ^ m * (kM b₂ + iM * kM b₁)) = kM b₂ + iM * kM b₁ := by
      rw [← mul_assoc, h4_cancel, one_mul]
    rw [hR0] at heq0
    rw [hd]
    simp only [z, η_τ, Nat.cast_zero, zero_sub] at heq0 ⊢
    linear_combination heq0
  have hw : w′ + 2 * (m : M₁) * iM * algebraMap F₁ M₁ η₁ * w = kM b₂ - iM * kM b₁ := by
    have hd : w′ = (4 : M₁) ^ m * y₂′ := by
      simp only [w]
      rw [Derivation.leibniz, h4m']
      simp only [smul_eq_mul, mul_zero, add_zero]
    have heq2 := congrArg (fun x : M₁ ↦ (4 : M₁) ^ m * x) hy₂
    rw [hΛ2] at heq2
    have hR2 : (4 : M₁) ^ m * ((4 : M₁)⁻¹ ^ m * (kM b₂ - iM * kM b₁)) = kM b₂ - iM * kM b₁ := by
      rw [← mul_assoc, h4_cancel, one_mul]
    rw [hR2] at heq2
    rw [hd]
    simp only [w, η_τ, Nat.cast_mul, Nat.cast_ofNat] at heq2 ⊢
    linear_combination heq2
  -- Extract `(β₁, γ₁) ∈ F₁ × F₁` in both cases (`iM ∈ F₁` and `iM ∉ F₁`)
  set φ₁ := algebraMap F₁ M₁
  have hφ₁d : ∀ x : F₁, (φ₁ x)′ = φ₁ x′ := fun x ↦ deriv_algebraMap x
  obtain ⟨β₁, γ₁, hβ₁, hγ₁⟩ : ∃ β₁ γ₁ : F₁,
      β₁′ - 2 * (m : F₁) * η₁ * γ₁ = j b₁ ∧ γ₁′ + 2 * (m : F₁) * η₁ * β₁ = j b₂ := by
    by_cases hmem : iM ∈ Set.range φ₁
    · obtain ⟨i₁, hi₁⟩ := hmem
      have hi₁2 : i₁ ^ 2 = -1 := φ₁.injective (by rw [map_pow, hi₁, map_neg, map_one, hiM2])
      have hi₁' : i₁′ = 0 := deriv_eq_zero_of_sq_eq_neg_one hi₁2
      have hcl₁ : Subfield.closure (Set.range φ₁ ∪ {iM}) ≤ φ₁.fieldRange := by
        rw [Subfield.closure_le]
        rintro x (⟨y, rfl⟩ | hx)
        · exact ⟨y, rfl⟩
        · rw [Set.mem_singleton_iff.mp hx]; exact ⟨i₁, hi₁⟩
      obtain ⟨z₁, hz₁⟩ := hcl₁ (hgenM₁ z)
      obtain ⟨w₁, hw₁⟩ := hcl₁ (hgenM₁ w)
      have hz₁' : z₁′ - 2 * (m : F₁) * i₁ * η₁ * z₁ = j b₂ + i₁ * j b₁ := by
        apply φ₁.injective
        simp only [map_sub, map_add, map_mul, map_ofNat, map_natCast, ← hφ₁d, hi₁, hz₁]
        exact hz
      have hw₁' : w₁′ + 2 * (m : F₁) * i₁ * η₁ * w₁ = j b₂ - i₁ * j b₁ := by
        apply φ₁.injective
        simp only [map_sub, map_add, map_mul, map_ofNat, map_natCast, ← hφ₁d, hi₁, hw₁]
        exact hw
      have h2' : ((2 : F₁)⁻¹)′ = 0 := by
        have h2d : (2 : F₁)′ = 0 := by
          rw [show (2 : F₁) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]
        have h1 : ((2 : F₁) * (2 : F₁)⁻¹)′ = 0 := by rw [mul_inv_cancel₀ two_ne_zero]; simp
        rw [Derivation.leibniz, h2d, smul_zero, add_zero, smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left two_ne_zero
      set β₁ : F₁ := -(2 : F₁)⁻¹ * i₁ * (z₁ - w₁)
      set γ₁ : F₁ := (2 : F₁)⁻¹ * (z₁ + w₁)
      have hβ₁' : β₁′ = -(2 : F₁)⁻¹ * i₁ * (z₁′ - w₁′) := by
        simp only [β₁]
        rw [Derivation.leibniz, Derivation.leibniz, map_neg, map_sub, h2', hi₁']
        simp [smul_eq_mul]
      have hγ₁' : γ₁′ = (2 : F₁)⁻¹ * (z₁′ + w₁′) := by
        simp only [γ₁]
        rw [Derivation.leibniz, map_add, h2']
        simp [smul_eq_mul]
      refine ⟨β₁, γ₁, ?_, ?_⟩
      · rw [hβ₁']
        simp only [γ₁]
        have h20 : (2 : F₁) ≠ 0 := two_ne_zero
        field_simp [h20]
        linear_combination -i₁ * hz₁' + i₁ * hw₁' -
          (2 * j b₁ + 2 * (m : F₁) * η₁ * (z₁ + w₁)) * hi₁2
      · rw [hγ₁']
        simp only [β₁]
        have h20 : (2 : F₁) ≠ 0 := two_ne_zero
        field_simp [h20]
        linear_combination hz₁' + hw₁'
    · have hi2F : iM ^ 2 = φ₁ (-1) := by rw [map_neg, map_one, hiM2]
      obtain ⟨γ₁, β₁, hdecomp⟩ := quad_decomp iM hi2F hmem hgenM₁ z
      rw [hdecomp] at hz
      have hL : (φ₁ γ₁ + φ₁ β₁ * iM)′ -
            2 * (m : M₁) * iM * φ₁ η₁ * (φ₁ γ₁ + φ₁ β₁ * iM) =
          φ₁ (γ₁′ + 2 * (m : F₁) * η₁ * β₁) +
            φ₁ (β₁′ - 2 * (m : F₁) * η₁ * γ₁) * iM := by
        rw [map_add, Derivation.leibniz, hφ₁d, hφ₁d, hiM']
        simp only [smul_eq_mul, mul_zero, map_add, map_sub, map_mul, map_ofNat, map_natCast]
        linear_combination -(2 * (m : M₁) * φ₁ η₁ * φ₁ β₁) * hiM2
      have hR : kM b₂ + iM * kM b₁ = φ₁ (j b₂) + φ₁ (j b₁) * iM := by
        simp only [kM, RingHom.comp_apply]; ring
      rw [hL, hR] at hz
      obtain ⟨hγ, hβ⟩ := quad_unique iM hmem hz
      exact ⟨β₁, γ₁, hβ, hγ⟩
  refine ⟨β₁.1, γ₁.1, β₁.2, γ₁.2, ?_, ?_⟩
  · have := congrArg (algebraMap F₁ E) hβ₁
    rw [map_sub, map_mul, map_mul, map_mul, map_ofNat, map_natCast, ← deriv_algebraMap] at this
    exact this
  · have := congrArg (algebraMap F₁ E) hγ₁
    rw [map_add, map_mul, map_mul, map_mul, map_ofNat, map_natCast, ← deriv_algebraMap] at this
    exact this

/-- **`tan_poly`**: for a reduced linear polynomial `a t + c` in an elementary tangent extension
`K = F₀(t)` (`t′ = b′ (1 + t²)` with `b ∈ F₀`, `η = b′ ≠ 0`), `a t + c` has an elementary integral
iff `(a / η)′ = 0` and `c` has an elementary integral over `F₀`. -/
theorem tan_poly {F₀ K : Type u} [Field F₀] [Field K] [Algebra F₀ K]
    [Differential F₀] [Differential K] [DifferentialAlgebra F₀ K] [CharZero K]
    (t : K) (hgen : adjoin F₀ {t} = (⊤ : IntermediateField F₀ K)) (b : F₀)
    (hη : b′ ≠ 0) (ht1 : 1 + t ^ 2 ≠ 0) (ht : t′ = algebraMap F₀ K b′ * (1 + t ^ 2))
    (hlift_hom : ∀ (E : Type u) [Field E] [Differential E] [Algebra K E] [DifferentialAlgebra K E],
      IsElementaryExtension K E →
      ∃ (F₁ : IntermediateField (constants E) E) (_ : DerivClosed F₁),
        (∀ f : F₀, algebraMap K E (algebraMap F₀ K f) ∈ F₁) ∧
        ∀ n : ℕ, 0 < n → ∀ u v : E, u ∈ F₁ → v ∈ F₁ →
          u′ = -(2 * (n : E) * algebraMap K E (algebraMap F₀ K b′) * v) →
          v′ = 2 * (n : E) * algebraMap K E (algebraMap F₀ K b′) * u → u = 0 ∧ v = 0)
    (a c : F₀) :
    HasElementaryIntegral (algebraMap F₀ K a * t + algebraMap F₀ K c) ↔
      (a / b′)′ = 0 ∧ HasElementaryIntegral c := by
  have hcharF₀ : CharZero F₀ := ⟨fun x y h ↦ by
    have := congrArg (algebraMap F₀ K) h; simpa using this⟩
  -- `TanExt.hei_iff_of_tan` gives `HasElementaryIntegral (algebraMap F₀ K c) ↔ HasElementaryIntegral c`
  have hconst_iff : HasElementaryIntegral (algebraMap F₀ K c) ↔ HasElementaryIntegral c := by
    let N : IntermediateField F₀ K := ⊥
    have hNc : DerivClosed N := derivClosed_bot
    letI : Differential N := differentialOfDerivClosed hNc
    have htop : ∀ z : K, z ∈ IntermediateField.adjoin N ({t} : Set K) := by
      intro z
      have hz : z ∈ adjoin F₀ ({t} : Set K) := hgen ▸ IntermediateField.mem_top
      have hle : adjoin F₀ ({t} : Set K) ≤
          (IntermediateField.adjoin N ({t} : Set K)).restrictScalars F₀ :=
        adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self N t))
      exact hle hz
    set bN : N := algebraMap F₀ N b
    set cN : N := algebraMap F₀ N c
    have hbN' : (bN : K)′ = algebraMap F₀ K b′ := by
      change (algebraMap F₀ K b)′ = _
      exact deriv_algebraMap b
    have h1 := hei_iff_of_tan (Kc := F₀) (E := K) N hNc t (bN : K) bN.2
      (by rw [hbN']; exact ht) htop cN
    have hc_equiv : HasElementaryIntegral cN ↔ HasElementaryIntegral c := by
      let e : F₀ →+* N := algebraMap F₀ N
      have he_surj : Function.Surjective e := fun ⟨w, hw⟩ ↦ by
        obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp hw
        exact ⟨f, Subtype.ext hf⟩
      have he' : ∀ f : F₀, (e f)′ = e f′ := fun f ↦ Subtype.ext (deriv_algebraMap f)
      exact (hasElementaryIntegral_map_iff e he'
        (fun z ↦ Subfield.subset_closure (Or.inl (he_surj z))) c)
    exact h1.trans hc_equiv
  constructor
  · intro hf
    have ha0 : (a / b′)′ = 0 := by
      obtain ⟨E, _, _, _, _, hE, g, hg⟩ := hf
      obtain ⟨F₁, hcl, hF₀, hsys₁⟩ := hlift_hom E hE
      refine tan_poly_lead_of_lift t hgen b′ hη ht1 ht a c [] E hE g ?_ F₁ hcl hF₀ hsys₁
      simpa [evalSpecF] using hg
    refine ⟨ha0, hconst_iff.mp ?_⟩
    have := hf.sub_in (hasElementaryIntegralIn_tan_linear t b′ a hη ht1 ht ha0)
    rwa [add_sub_cancel_left] at this
  · rintro ⟨ha0, hc⟩
    have hcK := hconst_iff.mpr hc
    have := hcK.add_in (hasElementaryIntegralIn_tan_linear t b′ a hη ht1 ht ha0)
    rwa [add_comm] at this

end SpecialAndPoly

/-! ### Lift property and full decision equivalence for a standalone tangent step -/

section Decide

universe u

variable {F₀ : Type u} {K : Type u} [Field F₀] [Field K] [Algebra F₀ K]
variable [Differential F₀] [Differential K] [DifferentialAlgebra F₀ K] [CharZero K]

/-- **The lift property of the base for a tangent generator `t′ = η (1 + t²)`**: in every
elementary extension `E` of `K`, an intermediate field `F₁ ⊇ F₀` over `constants E`, closed under
the derivation, in which the homogeneous coupled systems `u′ = −2 n η v`, `v′ = 2 n η u` (`n > 0`)
have only the zero solution, and from which solutions of the inhomogeneous coupled `2 × 2` Risch
systems `β′ − 2 m η γ = b₁`, `γ′ + 2 m η β = b₂` (`m > 0`, `P (b₁, b₂)`) descend to `F₀`. -/
def TanLift (F₀ : Type u) [Field F₀] [Algebra F₀ K] [Differential F₀] (_t : K) (η : F₀)
    (P : F₀ × F₀ → Prop) : Prop :=
  ∀ (E : Type u) (_ : Field E) (_ : Differential E) (_ : Algebra K E) (_ : DifferentialAlgebra K E),
    IsElementaryExtension K E →
    ∃ (F₁ : IntermediateField (constants E) E) (_ : DerivClosed F₁),
      (∀ f : F₀, algebraMap K E (algebraMap F₀ K f) ∈ F₁) ∧
      (∀ n : ℕ, 0 < n → ∀ u v : E, u ∈ F₁ → v ∈ F₁ →
        u′ = -(2 * (n : E) * algebraMap K E (algebraMap F₀ K η) * v) →
        v′ = 2 * (n : E) * algebraMap K E (algebraMap F₀ K η) * u → u = 0 ∧ v = 0) ∧
      ∀ (m : ℕ), 0 < m → ∀ b₁ b₂ : F₀, P (b₁, b₂) →
        (∃ β γ : E, β ∈ F₁ ∧ γ ∈ F₁ ∧
          β′ - 2 * (m : E) * algebraMap K E (algebraMap F₀ K η) * γ =
            algebraMap K E (algebraMap F₀ K b₁) ∧
          γ′ + 2 * (m : E) * algebraMap K E (algebraMap F₀ K η) * β =
            algebraMap K E (algebraMap F₀ K b₂)) →
        ∃ β γ : F₀, β′ - 2 * (m : F₀) * η * γ = b₁ ∧ γ′ + 2 * (m : F₀) * η * β = b₂

/-- Shift the lower-order tail after solving `(β, γ)` at top order `rest.length + 1`. -/
def tanShiftRest {α : Type*} (O : COps α) (ηc β c : α) : List (α × α) → α × List (α × α)
  | [] => (O.add c (O.mul ηc β), [])
  | (b₁', b₂') :: rest' =>
    let shift := O.mul (O.mul (O.natCast (2 * (rest'.length + 1) + 1)) ηc) β
    (c, (b₁', O.add b₂' shift) :: rest')

@[simp]
lemma tanShiftRest_snd_length {α : Type*} (O : COps α) (ηc β c : α) (rest : List (α × α)) :
    (tanShiftRest O ηc β c rest).2.length = rest.length := by
  cases rest <;> simp [tanShiftRest]

/-- Executable top-down elimination of all special poles `(1 + t²)^m` (`m ≥ 1`) using a coupled
`2 × 2` Risch system solver `sys m b₁ b₂`, returning the accumulated constant term `c_final : α`
on success or `none` if any coupled Risch system is unsolvable. -/
def tanSpecLoop {α : Type*} (O : COps α) (sys : ℕ → α → α → Option (α × α)) (ηc : α) :
    α → List (α × α) → Option α
  | c, [] => some c
  | c, (b₁, b₂) :: rest =>
    match sys (rest.length + 1) b₁ b₂ with
    | none => none
    | some (β, _) =>
      let nxt := tanShiftRest O ηc β c rest
      tanSpecLoop O sys ηc nxt.1 nxt.2
termination_by _ spec => spec.length
decreasing_by
  simp [tanShiftRest_snd_length]

lemma tanShiftRest_spec {α K₀ : Type*} [Field K₀] [Differential K₀] {O : COps α}
    (M : CField α K₀ O) {L : Type*} [Field L] [Algebra K₀ L]
    [Differential L] [DifferentialAlgebra K₀ L]
    (t : L) (ht1 : 1 + t ^ 2 ≠ 0) (ηc : α)
    (ht : t′ = algebraMap K₀ L (M.sem ηc) * (1 + t ^ 2))
    (b₁ b₂ β γ c : α) (rest : List (α × α))
    (hβ : (M.sem β)′ - 2 * ((rest.length + 1 : ℕ) : K₀) * M.sem ηc * M.sem γ = M.sem b₁)
    (hγ : (M.sem γ)′ + 2 * ((rest.length + 1 : ℕ) : K₀) * M.sem ηc * M.sem β = M.sem b₂) :
    algebraMap K₀ L (M.sem c) + evalSpec M t ((b₁, b₂) :: rest) =
      ((algebraMap K₀ L (M.sem β) * t + algebraMap K₀ L (M.sem γ)) /
          (1 + t ^ 2) ^ (rest.length + 1))′ +
        (algebraMap K₀ L (M.sem (tanShiftRest O ηc β c rest).1) +
          evalSpec M t (tanShiftRest O ηc β c rest).2) := by
  have hsd := tan_special_deriv t (M.sem ηc) ht1 ht rest.length (M.sem β) (M.sem γ)
  rw [hβ, hγ] at hsd
  rw [evalSpec_cons, hsd]
  cases rest with
  | nil =>
    simp only [tanShiftRest, List.length_nil, Nat.cast_zero, mul_zero, zero_add, one_mul,
      pow_zero, div_one, M.sem_add, M.sem_mul, map_add, map_mul, evalSpec_nil, add_zero]
    ring
  | cons hd rest' =>
    rcases hd with ⟨b₁', b₂'⟩
    simp only [tanShiftRest, List.length_cons, evalSpec_cons, M.sem_add, M.sem_mul, M.sem_natCast,
      map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hpk : (1 + t ^ 2) ^ (rest'.length + 1) ≠ 0 := pow_ne_zero _ ht1
    field_simp [hpk]
    ring

/-- **Soundness and completeness of `tanSpecLoop`**: under `TanLift`, `c + evalSpec M t spec` has
an elementary integral iff `tanSpecLoop` succeeds with `some cf` and `algebraMap F₀ K (M.sem cf)`
has an elementary integral; moreover, when `algebraMap F₀ K (M.sem cf)` has `HasElementaryIntegralIn`,
so does `c + evalSpec M t spec`. -/
theorem tanSpecLoop_decides {α : Type*} {O : COps α} (M : CField α F₀ O)
    (t : K) (hgen : adjoin F₀ {t} = (⊤ : IntermediateField F₀ K))
    (ηc : α) (hη : M.sem ηc ≠ 0) (ht1 : 1 + t ^ 2 ≠ 0)
    (ht : t′ = algebraMap F₀ K (M.sem ηc) * (1 + t ^ 2))
    (hlift : TanLift F₀ t (M.sem ηc) (fun p ↦ ∃ bc : α × α, p = (M.sem bc.1, M.sem bc.2)))
    (sys : ℕ → α → α → Option (α × α))
    (hsys_sound : ∀ (m : ℕ), 0 < m → ∀ b₁ b₂ β γ, sys m b₁ b₂ = some (β, γ) →
      (M.sem β)′ - 2 * (m : F₀) * M.sem ηc * M.sem γ = M.sem b₁ ∧
      (M.sem γ)′ + 2 * (m : F₀) * M.sem ηc * M.sem β = M.sem b₂)
    (hsys_comp : ∀ (m : ℕ), 0 < m → ∀ b₁ b₂,
      (∃ β γ : F₀, β′ - 2 * (m : F₀) * M.sem ηc * γ = M.sem b₁ ∧
        γ′ + 2 * (m : F₀) * M.sem ηc * β = M.sem b₂) →
      (sys m b₁ b₂).isSome = true) :
    ∀ (n : ℕ) (c : α) (spec : List (α × α)), spec.length = n →
      (∀ cf, tanSpecLoop O sys ηc c spec = some cf →
        (HasElementaryIntegral (algebraMap F₀ K (M.sem c) + evalSpec M t spec) ↔
          HasElementaryIntegral (algebraMap F₀ K (M.sem cf))) ∧
        (HasElementaryIntegralIn (algebraMap F₀ K (M.sem cf)) →
          HasElementaryIntegralIn (algebraMap F₀ K (M.sem c) + evalSpec M t spec))) ∧
      (tanSpecLoop O sys ηc c spec = none →
        ¬ HasElementaryIntegral (algebraMap F₀ K (M.sem c) + evalSpec M t spec)) := by
  intro n
  induction n with
  | zero =>
    intro c spec hlen
    cases spec with
    | nil =>
      refine ⟨fun cf hcf ↦ ?_, fun hnone ↦ by simp [tanSpecLoop] at hnone⟩
      rw [tanSpecLoop] at hcf
      obtain rfl := (Option.some.inj hcf).symm
      simp [evalSpec_nil]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro c spec hlen
    cases spec with
    | nil => simp at hlen
    | cons hd rest =>
      rcases hd with ⟨b₁, b₂⟩
      have hrest_len : rest.length = k := by simpa using hlen
      have hm_pos : 0 < rest.length + 1 := Nat.succ_pos _
      rw [tanSpecLoop]
      rcases hsol : sys (rest.length + 1) b₁ b₂ with _ | ⟨β, γ⟩
      · refine ⟨fun cf hcf ↦ by simp at hcf, fun _ hf ↦ ?_⟩
        obtain ⟨E, _, _, _, _, hE, gE, hgE⟩ := hf
        obtain ⟨F₁, hcl, hF₀, hsys₁, hdesc⟩ := hlift E inferInstance inferInstance inferInstance
          inferInstance hE
        have hF₁_sol := tan_special t hgen (M.sem ηc) hη ht1 ht (M.sem c) (M.sem b₁) (M.sem b₂)
          (rest.map fun p ↦ (M.sem p.1, M.sem p.2)) E hE gE
          (by simpa [evalSpec, evalSpecF] using hgE) F₁ hcl hF₀ hsys₁
        simp only [List.length_map] at hF₁_sol
        have hF₀_sol := hdesc (rest.length + 1) hm_pos (M.sem b₁) (M.sem b₂) ⟨(b₁, b₂), rfl⟩
          hF₁_sol
        have hsome := hsys_comp (rest.length + 1) hm_pos b₁ b₂ hF₀_sol
        rw [hsol] at hsome
        simp at hsome
      · obtain ⟨hβ, hγ⟩ := hsys_sound (rest.length + 1) hm_pos b₁ b₂ β γ hsol
        set nxt := tanShiftRest O ηc β c rest
        have hnxt_len : nxt.2.length = k := by simp [nxt, hrest_len]
        obtain ⟨ih_some, ih_none⟩ := ih nxt.1 nxt.2 hnxt_len
        have hstep := tanShiftRest_spec M t ht1 ηc ht b₁ b₂ β γ c rest hβ hγ
        set g_step : K := (algebraMap F₀ K (M.sem β) * t + algebraMap F₀ K (M.sem γ)) /
          (1 + t ^ 2) ^ (rest.length + 1)
        refine ⟨fun cf hcf ↦ ?_, fun hnone hf ↦ ?_⟩
        · obtain ⟨hiff, hIn⟩ := ih_some cf hcf
          refine ⟨?_, fun hcfIn ↦ ?_⟩
          · rw [hstep]
            constructor
            · intro h1
              have := h1.sub_in (hasElementaryIntegralIn_deriv g_step)
              rw [add_sub_cancel_left] at this
              exact hiff.mp this
            · intro h2
              have := (hiff.mpr h2).add_in (hasElementaryIntegralIn_deriv g_step)
              rwa [add_comm] at this
          · rw [hstep]
            exact (hasElementaryIntegralIn_deriv g_step).add (hIn hcfIn)
        · apply ih_none hnone
          rw [hstep] at hf
          have := hf.sub_in (hasElementaryIntegralIn_deriv g_step)
          rwa [add_sub_cancel_left] at this

/-- Executable standalone tangent step reduction from `A(t) / D(t)` to `Option (Bool ⊕ α)`:
* `some (Sum.inl false)`: certified **not** elementarily integrable at this tangent level
  (either the residue test fails, a coupled `2 × 2` Risch system has no solution, or `(a / η)′ ≠ 0`);
* `some (Sum.inr cf)`: integrable iff the base-level constant term `cf : α` has an elementary
  integral;
* `none`: certificate guard failure (never happens when `-1` is not a square in `F₀` and
  `tan_normal` holds). -/
def tanStepExec {α : Type*} (O : COps α) (sys : ℕ → α → α → Option (α × α))
    (ηc : α) (A D : GPoly α) : Option (Bool ⊕ α) :=
  match tanReduce O ηc A D with
  | none => none
  | some out =>
    let w := tanW O ηc
    if !GPoly.coprimeDerivCheck O w out.sd then none
    else if !GPoly.residueCheck O w out.rem out.sd then some (Sum.inl false)
    else
      let r := GPoly.residuePoly O w out.rem out.sd
      let rshift := O.mul ηc (tanResShiftCode O r out.sd)
      let pr := tanPolyRed O ηc out.poly
      let a := pr.2.1
      let c₀ := O.add pr.2.2 (O.neg rshift)
      if !O.isZero (O.deriv (O.mul a (O.inv ηc))) then some (Sum.inl false)
      else
        match tanSpecLoop O sys ηc c₀ out.spec with
        | none => some (Sum.inl false)
        | some cf => some (Sum.inr cf)

set_option maxHeartbeats 1600000 in
/-- **`tanGen_decides`**: complete decision theorem for a standalone nonlinear tangent step
`K = F₀(t)`, `t′ = η (1 + t²)`, over any base `F₀` with computable model `M`, `-1` not a square in
`F₀`, coupled `2 × 2` Risch solver `sys`, and `TanLift`. -/
theorem tanGen_decides {α : Type*} {O : COps α} (M : CField α F₀ O)
    (t : K) (hgen : adjoin F₀ {t} = (⊤ : IntermediateField F₀ K))
    (ηc : α) (hη : M.sem ηc ≠ 0) (ht1 : 1 + t ^ 2 ≠ 0)
    (ht : t′ = algebraMap F₀ K (M.sem ηc) * (1 + t ^ 2))
    (hno_i : ∀ x : F₀, x ^ 2 ≠ -1)
    (hsys₀ : ∀ n : ℕ, 0 < n → ∀ u v : F₀,
      u′ = -(2 * (n : F₀) * M.sem ηc * v) →
      v′ = 2 * (n : F₀) * M.sem ηc * u → u = 0 ∧ v = 0)
    (hlift : TanLift F₀ t (M.sem ηc) (fun p ↦ ∃ bc : α × α, p = (M.sem bc.1, M.sem bc.2)))
    (sys : ℕ → α → α → Option (α × α))
    (hsys_sound : ∀ (m : ℕ), 0 < m → ∀ b₁ b₂ β γ, sys m b₁ b₂ = some (β, γ) →
      (M.sem β)′ - 2 * (m : F₀) * M.sem ηc * M.sem γ = M.sem b₁ ∧
      (M.sem γ)′ + 2 * (m : F₀) * M.sem ηc * M.sem β = M.sem b₂)
    (hsys_comp : ∀ (m : ℕ), 0 < m → ∀ b₁ b₂,
      (∃ β γ : F₀, β′ - 2 * (m : F₀) * M.sem ηc * γ = M.sem b₁ ∧
        γ′ + 2 * (m : F₀) * M.sem ηc * β = M.sem b₂) →
      (sys m b₁ b₂).isSome = true)
    (A D : GPoly α) (hD0 : GPoly.toPoly M D ≠ 0) :
    (∃ cf : α, tanStepExec O sys ηc A D = some (Sum.inr cf) ∧
      (HasElementaryIntegral (aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D)) ↔
        HasElementaryIntegral (algebraMap F₀ K (M.sem cf))) ∧
      (HasElementaryIntegralIn (algebraMap F₀ K (M.sem cf)) →
        HasElementaryIntegralIn (aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D)))) ∨
    (tanStepExec O sys ηc A D = some (Sum.inl false) ∧
      ¬ HasElementaryIntegral (aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D))) := by
  classical
  have hcharF₀ : CharZero F₀ := ⟨fun x y h ↦ by
    have := congrArg (algebraMap F₀ K) h; simpa using this⟩
  have htr : Transcendental F₀ t := tan_monomial (M.sem ηc) hη t ht1 ht hsys₀
  have hnorm₀ : ∀ p : F₀[X], Irreducible p → ¬ p ∣ (1 + X ^ 2) →
      ¬ p ∣ implicitDeriv (C (M.sem ηc) * (1 + X ^ 2)) p :=
    tan_normal (M.sem ηc) hη hsys₀
  have hred_some := tanReduce_complete M ηc A D hD0 hno_i hnorm₀
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hred_some
  obtain ⟨hmon, hsq, hcop_sd, hdeg_rem, hst, g_h, -, hdecomp⟩ :=
    tan_hermite M ηc t htr ht A D hD0 out hout
  set Sd := GPoly.toPoly M out.sd
  set Rem := GPoly.toPoly M out.rem
  set w := tanW O ηc
  have hSd0 : Sd ≠ 0 := hmon.ne_zero
  -- `coprimeDerivCheck` always passes on `out.sd`
  have hcop_der : IsCoprime (implicitDeriv (GPoly.toPoly M w) Sd) Sd := by
    letI : Differential F₀[X] := polynomialOfDeriv (GPoly.toPoly M w)
    refine isCoprime_deriv_of_squarefree hsq fun p hp hpd ↦ ?_
    change ¬ p ∣ implicitDeriv (GPoly.toPoly M w) p
    rw [toPoly_tanW M]
    exact hnorm₀ p hp fun hp1 ↦ hp.not_isUnit (hcop_sd.isUnit_of_dvd' hp1 hpd)
  have hcop_chk : GPoly.coprimeDerivCheck O w out.sd = true :=
    GPoly.coprimeDerivCheck_complete M hcop_der
  set rCode := GPoly.residuePoly O w out.rem out.sd
  set rPoly := GPoly.toPoly M rCode
  have hr_dvd : Sd ∣ rPoly * (mapCoeffs Sd + C (M.sem ηc) * (1 + X ^ 2) * derivative Sd) - Rem := by
    have h := GPoly.residuePoly_spec M w out.rem out.sd hSd0 hcop_der
    rw [toPoly_tanW M, implicitDeriv_apply_eq] at h
    exact h
  unfold tanStepExec
  rw [hout]
  dsimp only
  have hnot_cop : (!GPoly.coprimeDerivCheck O w out.sd) = false := by simp [hcop_chk]
  rw [hnot_cop]
  -- Check `residueCheck`
  by_cases hres_b : GPoly.residueCheck O w out.rem out.sd = true
  · have hnot_res : (!GPoly.residueCheck O w out.rem out.sd) = false := by simp [hres_b]
    rw [hnot_res]
    have hT : Sd ∣ residueTest rPoly Sd := (GPoly.residueCheck_iff M w out.rem out.sd hSd0).mp hres_b
    have hsep : Sd.Separable := PerfectField.separable_iff_squarefree.mpr hsq
    have hresIn : HasElementaryIntegralIn
        (aeval t Rem / aeval t Sd + algebraMap F₀ K (M.sem ηc * tanResShift rPoly Sd)) :=
      hasElementaryIntegralIn_of_residueTest_tan t (M.sem ηc) ht1 ht Sd Rem rPoly hmon hsep hst
        hdeg_rem hr_dvd hT
    set rshift := O.mul ηc (tanResShiftCode O rCode out.sd)
    have hrshift_sem : M.sem rshift = M.sem ηc * tanResShift rPoly Sd := by
      simp only [rshift, M.sem_mul, sem_tanResShiftCode M rCode out.sd hmon]; rfl
    set pr := tanPolyRed O ηc out.poly
    have hpr := tanPolyRed_spec M ηc hη t ht out.poly
    set a := pr.2.1
    set c₀ := O.add pr.2.2 (O.neg rshift)
    have hc₀_sem : M.sem c₀ = M.sem pr.2.2 - M.sem ηc * tanResShift rPoly Sd := by
      rw [M.sem_add, M.sem_neg, hrshift_sem, ← sub_eq_add_neg]
    -- Rewrite `A(t)/D(t)` as `(deriv) + (res + shift) + ((a t + c₀) + evalSpec)`
    set g_tot : K := g_h + aeval t (GPoly.toPoly M pr.1)
    set res_term : K := aeval t Rem / aeval t Sd +
      algebraMap F₀ K (M.sem ηc * tanResShift rPoly Sd)
    have hfull_eq : aeval t (GPoly.toPoly M A) / aeval t (GPoly.toPoly M D) =
        g_tot′ + res_term +
          ((algebraMap F₀ K (M.sem a) * t + algebraMap F₀ K (M.sem c₀)) +
            evalSpec M t out.spec) := by
      rw [hdecomp, hpr]
      simp only [g_tot, res_term, map_add, hc₀_sem, map_sub]
      ring
    -- Check `(a / η)′ = 0`
    by_cases ha_b : O.isZero (O.deriv (O.mul a (O.inv ηc))) = true
    · have hnot_a : (!O.isZero (O.deriv (O.mul a (O.inv ηc)))) = false := by simp [ha_b]
      rw [hnot_a]
      have ha0 : (M.sem a / M.sem ηc)′ = 0 := by
        have h := (M.isZero_iff _).mp ha_b
        rw [M.sem_deriv, M.sem_mul, M.sem_inv, ← div_eq_mul_inv] at h
        exact h
      have hlinIn : HasElementaryIntegralIn (algebraMap F₀ K (M.sem a) * t) :=
        hasElementaryIntegralIn_tan_linear t (M.sem ηc) (M.sem a) hη ht1 ht ha0
      obtain ⟨hloop_some, hloop_none⟩ := tanSpecLoop_decides M t hgen ηc hη ht1 ht hlift sys
        hsys_sound hsys_comp out.spec.length c₀ out.spec rfl
      rcases hloop : tanSpecLoop O sys ηc c₀ out.spec with _ | cf
      · right
        refine ⟨rfl, fun hf ↦ ?_⟩
        rw [hfull_eq] at hf
        have h1 := ((hf.sub_in (hasElementaryIntegralIn_deriv g_tot)).sub_in hresIn).sub_in hlinIn
        have hsimp : g_tot′ + res_term +
              ((algebraMap F₀ K (M.sem a) * t + algebraMap F₀ K (M.sem c₀)) +
                evalSpec M t out.spec) - g_tot′ - res_term -
              algebraMap F₀ K (M.sem a) * t =
            algebraMap F₀ K (M.sem c₀) + evalSpec M t out.spec := by ring
        rw [hsimp] at h1
        exact hloop_none hloop h1
      · left
        obtain ⟨hiff, hIn⟩ := hloop_some cf hloop
        refine ⟨cf, rfl, ?_, fun hcfIn ↦ ?_⟩
        · rw [hfull_eq]
          constructor
          · intro hf
            have h1 := ((hf.sub_in (hasElementaryIntegralIn_deriv g_tot)).sub_in hresIn).sub_in hlinIn
            have hsimp : g_tot′ + res_term +
                  ((algebraMap F₀ K (M.sem a) * t + algebraMap F₀ K (M.sem c₀)) +
                    evalSpec M t out.spec) - g_tot′ - res_term -
                  algebraMap F₀ K (M.sem a) * t =
                algebraMap F₀ K (M.sem c₀) + evalSpec M t out.spec := by ring
            rw [hsimp] at h1
            exact hiff.mp h1
          · intro hcf
            have h1 := (((hiff.mpr hcf).add_in hlinIn).add_in hresIn).add_in
              (hasElementaryIntegralIn_deriv g_tot)
            have hsimp : algebraMap F₀ K (M.sem c₀) + evalSpec M t out.spec +
                  algebraMap F₀ K (M.sem a) * t + res_term + g_tot′ =
                g_tot′ + res_term +
                  ((algebraMap F₀ K (M.sem a) * t + algebraMap F₀ K (M.sem c₀)) +
                    evalSpec M t out.spec) := by ring
            rwa [hsimp] at h1
        · rw [hfull_eq]
          have h1 := (((hasElementaryIntegralIn_deriv g_tot).add hresIn).add hlinIn).add (hIn hcfIn)
          refine h1.congr ?_
          ring
    · have hnot_a : (!O.isZero (O.deriv (O.mul a (O.inv ηc)))) = true := by simp [ha_b]
      rw [hnot_a]
      right
      refine ⟨rfl, fun hf ↦ ?_⟩
      have ha_ne : (M.sem a / M.sem ηc)′ ≠ 0 := by
        intro h0
        apply ha_b
        rw [M.isZero_iff, M.sem_deriv, M.sem_mul, M.sem_inv, ← div_eq_mul_inv]
        exact h0
      rw [hfull_eq] at hf
      have h1 := (hf.sub_in (hasElementaryIntegralIn_deriv g_tot)).sub_in hresIn
      have hsimp : g_tot′ + res_term +
            ((algebraMap F₀ K (M.sem a) * t + algebraMap F₀ K (M.sem c₀)) +
              evalSpec M t out.spec) - g_tot′ - res_term =
          (algebraMap F₀ K (M.sem a) * t + algebraMap F₀ K (M.sem c₀)) +
            evalSpec M t out.spec := by ring
      rw [hsimp] at h1
      obtain ⟨E, _, _, _, _, hE, gE, hgE⟩ := h1
      obtain ⟨F₁, hcl, hF₀, hsys₁, -⟩ := hlift E inferInstance inferInstance inferInstance
        inferInstance hE
      exact ha_ne (tan_poly_lead_of_lift t hgen (M.sem ηc) hη ht1 ht (M.sem a) (M.sem c₀)
        (out.spec.map fun p ↦ (M.sem p.1, M.sem p.2)) E hE gE
        (by simpa [evalSpec] using hgE) F₁ hcl hF₀ hsys₁)
  · have hnot_res : (!GPoly.residueCheck O w out.rem out.sd) = true := by simp [hres_b]
    rw [hnot_res]
    right
    refine ⟨rfl, fun hf ↦ ?_⟩
    have hnot_T : ¬ Sd ∣ residueTest rPoly Sd :=
      fun hT ↦ by simp [(GPoly.residueCheck_iff M w out.rem out.sd hSd0).mpr hT] at hres_b
    -- Put `Rem / Sd + evalSpec + out.poly` over `Sd * (1 + X²)^m`
    set sp := tanSplitP O D
    set m := sp.1
    set D₁ := sp.2
    have h1 : HasElementaryIntegral
        (aeval t Rem / aeval t Sd + evalSpec M t out.spec +
          aeval t (GPoly.toPoly M out.poly)) := by
      rw [hdecomp] at hf
      have := hf.sub_in (hasElementaryIntegralIn_deriv g_h)
      have hsimp : g_h′ + aeval t Rem / aeval t Sd + evalSpec M t out.spec +
            aeval t (GPoly.toPoly M out.poly) - g_h′ =
          aeval t Rem / aeval t Sd + evalSpec M t out.spec +
            aeval t (GPoly.toPoly M out.poly) := by ring
      rwa [hsimp] at this
    -- Notice `evalSpec M t out.spec + aeval t (toPoly M out.poly) = aeval t V_poly / (1 + t²)^m`!
    have hout' := hout
    unfold tanReduce at hout'
    dsimp only at hout'
    split_ifs at hout' with h1' h2'
    obtain h_eq := Option.some.inj hout'
    set Pm := gpow O (onePlusX2 O) m
    set uv := GPoly.solveBezout O Pm D₁ A
    set hh := GPoly.hermite O (tanW O ηc) uv.1 D₁
    set qr := GPoly.divMod O hh.b hh.s
    set V := GPoly.add O uv.2 (GPoly.mul O qr.1 Pm)
    have hpoly_eq : out.poly = (tanAdic O m V).1 := by rw [← h_eq]
    have hspec_eq : out.spec = (tanAdic O m V).2 := by rw [← h_eq]
    have had := tanAdic_spec M t ht1 m V
    rw [← hpoly_eq, ← hspec_eq] at had
    have hsum_eq : aeval t Rem / aeval t Sd + evalSpec M t out.spec +
          aeval t (GPoly.toPoly M out.poly) =
        aeval t (Rem * (1 + X ^ 2) ^ m + GPoly.toPoly M V * Sd) /
          (aeval t Sd * (1 + t ^ 2) ^ m) := by
      have h1a : aeval t Rem / aeval t Sd + evalSpec M t out.spec +
            aeval t (GPoly.toPoly M out.poly) =
          aeval t Rem / aeval t Sd +
            (aeval t (GPoly.toPoly M out.poly) + evalSpec M t out.spec) := by ring
      rw [h1a, ← had]
      simp only [map_add, map_mul, map_pow, map_one, aeval_X]
      have hPmt : (1 + t ^ 2) ^ m ≠ 0 := pow_ne_zero m ht1
      field_simp [hst, hPmt]
    rw [hsum_eq] at h1
    obtain ⟨E, _, _, _, _, hE, gE, hgE⟩ := h1
    obtain ⟨F₁, hcl, hF₀, hsys₁, -⟩ := hlift E inferInstance inferInstance inferInstance
      inferInstance hE
    exact hnot_T (tan_residue t hgen (M.sem ηc) hη ht1 ht
      (Rem * (1 + X ^ 2) ^ m + GPoly.toPoly M V * Sd) Rem Sd rPoly m hsq hcop_sd
      ⟨GPoly.toPoly M V, by ring⟩ hr_dvd E hE gE hgE F₁ hcl hF₀ hsys₁)

end Decide

end Curves.MT
