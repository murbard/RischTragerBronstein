import RischTragerBronstein.Elementary.CommonExt
import RischTragerBronstein.Elementary.Closed
import RischTragerBronstein.Elementary.AlgDeriv
import RischTragerBronstein.Mixed.AtanExt

/-!
# A tangent generator does not change the elementary integrals

`E = N(θ)` with `θ′ = a′ (1 + θ²)`, `a ∈ N` (`θ = tan a`), `N` closed under the derivation:
over `N(i)` the element `(1 + iθ)/(1 − iθ)` is the exponential of `2ia`. So `E(i)` is an
elementary extension of `N`, and an element of `N` has an elementary integral over `E` iff it
has one over `N` (`hei_iff_of_tan`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

universe u

set_option maxHeartbeats 3200000 in
-- the field `E(i)` and its tower over `N`
/-- **A tangent extension preserves the elementary integrals.** -/
theorem hei_iff_of_tan {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero E] (N : IntermediateField Kc E) (hNc : DerivClosed N) (θ a : E) (ha : a ∈ N)
    (hθ : θ′ = a′ * (1 + θ ^ 2))
    (htop : ∀ z : E, z ∈ IntermediateField.adjoin N ({θ} : Set E)) (f : N) :
    letI := differentialOfDerivClosed hNc
    HasElementaryIntegral (f : E) ↔ HasElementaryIntegral f := by
  classical
  letI : Differential N := differentialOfDerivClosed hNc
  haveI hDNE : DifferentialAlgebra N E := differentialAlgebra_of_derivClosed hNc
  constructor
  swap
  · intro hN
    exact hN.over_ext E
  intro hE
  -- `i` in the algebraic closure, and `M = E(i)`
  obtain ⟨i, hi⟩ : ∃ i : AlgebraicClosure E, i ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0] at hi
    norm_num at hi
  have hi' : i′ = 0 := by
    have h1 : (i ^ 2)′ = 0 := by rw [hi]; simp
    rw [Derivation.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have h3 : ((2 : ℕ) : AlgebraicClosure E) * i ^ (2 - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by norm_num)) (pow_ne_zero _ hi0)
    have h2 : ((2 : ℕ) : AlgebraicClosure E) * i ^ (2 - 1) * i′ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left h3
  have hMc : DerivClosed (IntermediateField.adjoin E ({i} : Set (AlgebraicClosure E))) := by
    have h := (derivClosed_bot (F := E) (K := AlgebraicClosure E)).adjoin_set {i} (by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw, hi']
      exact zero_mem _)
    rwa [bot_sup_eq] at h
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField E (AlgebraicClosure E),
      M = IntermediateField.adjoin E ({i} : Set (AlgebraicClosure E)) := ⟨_, rfl⟩
  have hiM : i ∈ M := by rw [hMdef]; exact mem_adjoin_simple_self E i
  rw [← hMdef] at hMc
  letI : Differential M := differentialOfDerivClosed hMc
  haveI : DifferentialAlgebra M (AlgebraicClosure E) := differentialAlgebra_of_derivClosed hMc
  haveI hDEM : DifferentialAlgebra E M :=
    ⟨fun k ↦ Subtype.ext (deriv_algebraMap (B := AlgebraicClosure E) k)⟩
  obtain ⟨iM, hiMdef⟩ : ∃ iM : M, iM = ⟨i, hiM⟩ := ⟨_, rfl⟩
  have hiM2 : iM ^ 2 = -1 := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [hiMdef, map_pow, map_neg, map_one]
    exact hi
  have hiM' : iM′ = 0 := by
    apply (algebraMap M (AlgebraicClosure E)).injective
    rw [map_zero, ← deriv_algebraMap, hiMdef]
    exact hi'
  -- `M` as an `N`-algebra
  have hNEM : ∀ z : N, algebraMap N M z = algebraMap E M (algebraMap N E z) := fun z ↦
    IsScalarTower.algebraMap_apply N E M z
  haveI : DifferentialAlgebra N M := ⟨fun z ↦ by
    rw [hNEM, hNEM, deriv_algebraMap, deriv_algebraMap]⟩
  have hM : HasElementaryIntegral (algebraMap N M f) := by
    rw [hNEM]
    exact hE.over_ext M
  obtain ⟨φ, hφ⟩ : ∃ φ : E →+* M, φ = algebraMap E M := ⟨_, rfl⟩
  have hφd : ∀ z : E, (φ z)′ = φ (z′) := fun z ↦ by rw [hφ, deriv_algebraMap]
  obtain ⟨aM, haM⟩ : ∃ aM : M, aM = φ a := ⟨_, rfl⟩
  obtain ⟨θM, hθM⟩ : ∃ θM : M, θM = φ θ := ⟨_, rfl⟩
  have hθM' : θM′ = aM′ * (1 + θM ^ 2) := by
    rw [hθM, haM, hφd, hθ, map_mul, map_add, map_one, map_pow, hφd]
  have hpq : (1 + iM * θM) * (1 - iM * θM) = 1 + θM ^ 2 := by
    linear_combination (-θM ^ 2) * hiM2
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : IntermediateField N M, T₁ = ⊥ ⊔ IntermediateField.adjoin N {iM} :=
    ⟨_, rfl⟩
  have hiT₁ : iM ∈ T₁ := by
    rw [hT₁]
    exact (le_sup_right : IntermediateField.adjoin N {iM} ≤ _) (mem_adjoin_simple_self N iM)
  have haT₁ : aM ∈ T₁ := by
    rw [hT₁]
    refine (le_sup_left : (⊥ : IntermediateField N M) ≤ _) ?_
    have : aM = algebraMap N M ⟨a, ha⟩ := by rw [haM, hφ, hNEM]; rfl
    rw [this]
    exact IntermediateField.algebraMap_mem _ _
  have htow₁ : IsElementaryTower T₁ := by
    rw [hT₁]
    refine IsElementaryTower.adjoin ⊥ iM IsElementaryTower.base (Or.inl ?_)
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun p : (↥(⊥ : IntermediateField N M))[X] ↦ p.natDegree) h0
      simp only [natDegree_zero] at this
      rw [natDegree_add_eq_left_of_degree_lt (by simp), natDegree_X_pow] at this
      exact absurd this (by norm_num)
    · simp only [map_add, map_pow, aeval_X, map_one]
      rw [hiM2]
      ring
  have h2' : (2 : M)′ = 0 := by
    rw [show (2 : M) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]
  obtain ⟨T₂, htow₂, hiT₂, hθT₂⟩ : ∃ T₂ : IntermediateField N M,
      IsElementaryTower T₂ ∧ iM ∈ T₂ ∧ θM ∈ T₂ := by
    by_cases h1θ : 1 + θM ^ 2 = 0
    · refine ⟨T₁, htow₁, hiT₁, ?_⟩
      have hsq : (θM - iM) * (θM + iM) = 0 := by linear_combination h1θ - hiM2
      rcases mul_eq_zero.mp hsq with h0 | h0
      · rw [show θM = iM by linear_combination h0]
        exact hiT₁
      · rw [show θM = -iM by linear_combination h0]
        exact neg_mem hiT₁
    have hq : 1 - iM * θM ≠ 0 := fun h0 ↦ h1θ (by rw [← hpq, h0, mul_zero])
    have hp : 1 + iM * θM ≠ 0 := fun h0 ↦ h1θ (by rw [← hpq, h0, zero_mul])
    obtain ⟨s, hs⟩ : ∃ s : M, s = (1 + iM * θM) / (1 - iM * θM) := ⟨_, rfl⟩
    have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero hp hq
    have hexp : IsExponentialOver T₁ s := by
      refine ⟨hs0, 2 * iM * aM, mul_mem (mul_mem (by
        rw [show (2 : M) = algebraMap N M 2 from (map_ofNat (algebraMap N M) 2).symm]
        exact T₁.algebraMap_mem 2) hiT₁) haT₁, ?_⟩
      have hp' : (1 + iM * θM)′ = iM * θM′ := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, hiM', smul_zero,
          add_zero, smul_eq_mul]
      have hq' : (1 - iM * θM)′ = -(iM * θM′) := by
        rw [map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz, hiM', smul_zero,
          add_zero, smul_eq_mul]
      have hsq : s * (1 - iM * θM) = 1 + iM * θM := by rw [hs, div_mul_cancel₀ _ hq]
      have hd := congrArg (fun z : M ↦ z′) hsq
      simp only [Derivation.leibniz, smul_eq_mul, hp', hq'] at hd
      have hs' : s′ = (iM * θM′ + s * (iM * θM′)) / (1 - iM * θM) := by
        rw [eq_div_iff hq]
        linear_combination hd
      have h2ia : (2 * iM * aM)′ = 2 * iM * aM′ := by
        rw [Derivation.leibniz, Derivation.leibniz, hiM', h2']
        simp only [smul_eq_mul, mul_zero, add_zero]
      rw [logDeriv, hs', h2ia, hθM', hs]
      field_simp
      linear_combination (2 * iM * aM′ * θM ^ 2) * hiM2
    refine ⟨T₁ ⊔ IntermediateField.adjoin N {s},
      IsElementaryTower.adjoin T₁ s htow₁ (Or.inr (Or.inr hexp)),
      (le_sup_left : T₁ ≤ _) hiT₁, ?_⟩
    have hsT : s ∈ T₁ ⊔ IntermediateField.adjoin N {s} :=
      (le_sup_right : IntermediateField.adjoin N {s} ≤ _) (mem_adjoin_simple_self N s)
    have hiT : iM ∈ T₁ ⊔ IntermediateField.adjoin N {s} := (le_sup_left : T₁ ≤ _) hiT₁
    have hs1 : s + 1 ≠ 0 := by
      rw [hs]
      intro h0
      have h3 : (1 + iM * θM) / (1 - iM * θM) * (1 - iM * θM) + (1 - iM * θM) = 0 := by
        rw [← add_one_mul, h0, zero_mul]
      rw [div_mul_cancel₀ _ hq] at h3
      norm_num at h3
    have hi0' : iM ≠ 0 := fun h0 ↦ by rw [h0] at hiM2; norm_num at hiM2
    have e1 : s - 1 = 2 * iM * θM / (1 - iM * θM) := by
      rw [hs, div_sub_one hq]
      ring_nf
    have e2 : s + 1 = 2 / (1 - iM * θM) := by
      rw [hs, div_add_one hq]
      ring_nf
    have hθs : θM = (s - 1) / (iM * (s + 1)) := by
      rw [e1, e2]
      have hq2 : 1 - θM * iM ≠ 0 := by rw [mul_comm]; exact hq
      field_simp
    rw [hθs]
    exact div_mem (sub_mem hsT (one_mem _)) (mul_mem hiT (add_mem hsT (one_mem _)))
  have hET₂ : ∀ z : E, φ z ∈ T₂ := by
    intro z
    have hz := htop z
    have hmap := IntermediateField.adjoin_map N ({θ} : Set E) (IsScalarTower.toAlgHom N E M)
    have hz' : (IsScalarTower.toAlgHom N E M) z ∈
        (IntermediateField.adjoin N ({θ} : Set E)).map (IsScalarTower.toAlgHom N E M) :=
      ⟨z, hz, rfl⟩
    rw [hmap, Set.image_singleton] at hz'
    have hle : IntermediateField.adjoin N
        ({(IsScalarTower.toAlgHom N E M) θ} : Set M) ≤ T₂ := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have : (IsScalarTower.toAlgHom N E M) θ = θM := by rw [hθM, hφ]; rfl
      rw [this]
      exact hθT₂
    have := hle hz'
    rw [hφ]
    exact this
  have htopM : T₂ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ -
    have hw' : w ∈ (IntermediateField.adjoin E ({i} : Set (AlgebraicClosure E))).toSubalgebra := by
      rw [← hMdef]
      exact hw
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hi]; exact isIntegral_one.neg)).isAlgebraic] at hw'
    induction hw' using Algebra.adjoin_induction with
    | mem y hy =>
      obtain rfl := Set.mem_singleton_iff.mp hy
      convert hiT₂ using 1
      rw [hiMdef]
    | algebraMap r =>
      have : (⟨algebraMap E (AlgebraicClosure E) r, hw⟩ : M) = φ r := by
        rw [hφ]
        rfl
      rw [this]
      exact hET₂ r
    | add y z hy hz ihy ihz =>
      have hyM : y ∈ M := by
        rw [hMdef]
        exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (F := E)
          (IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hi]; exact isIntegral_one.neg)).isAlgebraic ▸
            hy : y ∈ (IntermediateField.adjoin E {i}).toSubalgebra)
      have hzM : z ∈ M := by
        rw [hMdef]
        exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (F := E)
          (IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hi]; exact isIntegral_one.neg)).isAlgebraic ▸
            hz : z ∈ (IntermediateField.adjoin E {i}).toSubalgebra)
      have : (⟨y + z, hw⟩ : M) = ⟨y, hyM⟩ + ⟨z, hzM⟩ := rfl
      rw [this]
      exact add_mem (ihy hyM) (ihz hzM)
    | mul y z hy hz ihy ihz =>
      have hyM : y ∈ M := by
        rw [hMdef]
        exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (F := E)
          (IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hi]; exact isIntegral_one.neg)).isAlgebraic ▸
            hy : y ∈ (IntermediateField.adjoin E {i}).toSubalgebra)
      have hzM : z ∈ M := by
        rw [hMdef]
        exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (F := E)
          (IsIntegral.of_pow (by norm_num : 0 < 2) (by rw [hi]; exact isIntegral_one.neg)).isAlgebraic ▸
            hz : z ∈ (IntermediateField.adjoin E {i}).toSubalgebra)
      have : (⟨y * z, hw⟩ : M) = ⟨y, hyM⟩ * ⟨z, hzM⟩ := rfl
      rw [this]
      exact mul_mem (ihy hyM) (ihz hzM)
  have hel : IsElementaryExtension N M := by
    unfold IsElementaryExtension
    rw [← htopM]
    exact htow₂
  exact (hasElementaryIntegral_elementary_iff hel f).mp hM

end Differential
