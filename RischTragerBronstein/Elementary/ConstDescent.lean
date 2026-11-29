import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.FinitePresentation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import RischTragerBronstein.Elementary.CommonExt
import RischTragerBronstein.Elementary.LiouvilleForm
import RischTragerBronstein.Elementary.Algebraic
import RischTragerBronstein.Elementary.AlgDeriv
import RischTragerBronstein.Liouville.Strong
import RischTragerBronstein.Differential.Constants

/-!
# Descent of constants

If `E = K(constants of E)` and `f ∈ K` has an elementary integral over `E`, it has one over `K`.

The pieces:

* `linearIndependent_constants`: constants of `E` that are linearly independent over the
  constants `k` of `K` are linearly independent over `K` (differentiate a shortest relation);
* `pm_injective`: hence `K ⊗[k] B → E` is injective for a `k`-algebra `B` of constants
  (linear disjointness), and `pm` commutes with the derivation `d ⊗ 1` (`pm_dT`);
* `exists_algHom_ne_zero` (Zariski's lemma): a finitely generated `k`-domain has a point in an
  algebraically closed field at which a given element does not vanish; `exists_pm_ne_zero`: the
  same for an element of `K ⊗[k] B`, with constant values;
* `liouville_clear`: a Liouville form `f = (n/d)′ + ∑ cⱼ wⱼ′/wⱼ` is a polynomial identity in
  `n, d, wⱼ` and their derivatives;
* `hasElementaryIntegral_of_liouville_constGen`: a Liouville form over `K(γ₁, …, γ_m)`, `γⱼ`
  constants, is pulled back to `K ⊗[k] k[γ]` (by injectivity), specialized into the algebraic
  closure of `K`, and read there as a Liouville form in a finite extension of `K`;
* **`HasElementaryIntegral.of_const_ext`**, `hasElementaryIntegral_const_ext_iff`: the theorem.
-/

open Polynomial Differential TensorProduct

set_option linter.unusedSectionVars false

namespace Differential

universe u v

variable {k : Type*} {K : Type u} {E : Type v} [Field k] [Field K] [Field E]
variable [Differential K] [Differential E] [Algebra k K] [Algebra k E] [Algebra K E]
variable [IsScalarTower k K E] [DifferentialAlgebra K E]

/-- **Constants that are linearly independent over the constants of `K` are linearly independent
over `K`.** -/
theorem linearIndependent_constants (hk : ∀ c : k, (algebraMap k K c)′ = 0)
    (hkall : ∀ a : K, a′ = 0 → a ∈ Set.range (algebraMap k K))
    {ι : Type*} (b : ι → E) (hb : ∀ i, (b i)′ = 0) (hli : LinearIndependent k b) :
    LinearIndependent K b := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg
    by_contra hne
    push_neg at hne
    obtain ⟨i₀, hi₀, hgi₀⟩ := hne
    -- normalise the coefficient of `i₀` to `1`
    set c : ι → K := fun i ↦ g i / g i₀ with hc
    have hc0 : c i₀ = 1 := div_self hgi₀
    have hsum : ∑ i ∈ s, c i • b i = 0 := by
      have : ∑ i ∈ s, c i • b i = (g i₀)⁻¹ • ∑ i ∈ s, g i • b i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
        congr 1
        simp only [hc]
        rw [div_eq_inv_mul]
      rw [this, hg, smul_zero]
    have h1K : ((1 : K))′ = 0 := Derivation.map_one_eq_zero _
    -- differentiate
    have hd : ∑ i ∈ s.erase i₀, (c i)′ • b i = 0 := by
      have h1 : (∑ i ∈ s, c i • b i)′ = ∑ i ∈ s, (c i)′ • b i := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hb i, smul_zero, zero_add,
          smul_eq_mul, deriv_algebraMap, mul_comm]
      rw [hsum, map_zero] at h1
      rw [← Finset.add_sum_erase s _ hi₀, hc0, h1K, zero_smul, zero_add] at h1
      exact h1.symm
    have hcst : ∀ i ∈ s, (c i)′ = 0 := by
      intro i hi
      by_cases h : i = i₀
      · rw [h, hc0, h1K]
      · exact ih (s.erase i₀) (Finset.erase_ssubset hi₀) (fun i ↦ (c i)′) hd i
          (Finset.mem_erase.mpr ⟨h, hi⟩)
    -- a relation over `k`
    choose! d hd' using fun i (hi : i ∈ s) ↦ hkall (c i) (hcst i hi)
    have hrel : ∑ i ∈ s, d i • b i = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hd' i hi, algebraMap_smul]
    have := linearIndependent_iff'.mp hli s d hrel i₀ hi₀
    have h1 : c i₀ = 0 := by rw [← hd' i₀ hi₀, this, map_zero]
    rw [hc0] at h1
    exact one_ne_zero h1

/-! ### `K ⊗[k] B → E` for a `k`-algebra `B` mapped to constants -/

section Prod

variable {B : Type*} [CommRing B] [Algebra k B] (g : B →ₐ[k] E)

/-- `a ⊗ b ↦ a · g b`. -/
noncomputable def pm : K ⊗[k] B →ₐ[k] E :=
  Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k K E) g

lemma pm_tmul (a : K) (b : B) : pm (K := K) g (a ⊗ₜ b) = algebraMap K E a * g b := rfl

/-- **Linear disjointness**: `K ⊗[k] B → E` is injective when `B` is mapped injectively to
constants. -/
theorem pm_injective [Module.Free k B] (hk : ∀ c : k, (algebraMap k K c)′ = 0)
    (hkall : ∀ a : K, a′ = 0 → a ∈ Set.range (algebraMap k K))
    (hg : ∀ b : B, (g b)′ = 0) (hinj : Function.Injective g) :
    Function.Injective (pm (K := K) g) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  let ℬ := Module.Free.chooseBasis k B
  obtain ⟨m, rfl⟩ := TensorProduct.eq_repr_basis_right ℬ t
  have hli : LinearIndependent K (fun i ↦ g (ℬ i)) :=
    linearIndependent_constants hk hkall _ (fun i ↦ hg _)
      (ℬ.linearIndependent.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr hinj))
  have hm : m = 0 := by
    apply linearIndependent_iff.mp hli
    rw [Finsupp.linearCombination_apply]
    rw [map_finsuppSum] at ht
    simpa only [pm_tmul, Algebra.smul_def] using ht
  rw [hm]
  simp

/-- The derivation of `K` as a `k`-linear map. -/
noncomputable def dLin (hk : ∀ c : k, (algebraMap k K c)′ = 0) : K →ₗ[k] K where
  toFun a := a′
  map_add' a b := map_add _ a b
  map_smul' c a := by
    simp only [Algebra.smul_def, Derivation.leibniz, hk c, smul_zero, add_zero, smul_eq_mul,
      RingHom.id_apply, Algebra.algebraMap_self, mul_zero]

/-- The derivation `d ⊗ 1` of `K ⊗[k] B`. -/
noncomputable def dT (hk : ∀ c : k, (algebraMap k K c)′ = 0) (B : Type*) [CommRing B]
    [Algebra k B] : K ⊗[k] B →ₗ[k] K ⊗[k] B :=
  (dLin hk).rTensor B

lemma dT_tmul (hk : ∀ c : k, (algebraMap k K c)′ = 0) (a : K) (b : B) :
    dT hk B (a ⊗ₜ b) = a′ ⊗ₜ b := rfl

/-- `pm` commutes with the derivations. -/
lemma pm_dT (hk : ∀ c : k, (algebraMap k K c)′ = 0) (hg : ∀ b : B, (g b)′ = 0)
    (t : K ⊗[k] B) : pm (K := K) g (dT hk B t) = (pm (K := K) g t)′ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [dT_tmul, pm_tmul, pm_tmul, Derivation.leibniz, hg b, smul_zero, zero_add, smul_eq_mul,
      deriv_algebraMap, mul_comm]
  | add x y hx hy =>
    have h1 : pm (K := K) g (dT hk B x + dT hk B y) =
        pm (K := K) g (dT hk B x) + pm (K := K) g (dT hk B y) := map_add _ _ _
    have h2 : pm (K := K) g (x + y) = pm (K := K) g x + pm (K := K) g y := map_add _ _ _
    rw [(dT hk B).map_add, h1, h2, hx, hy]
    exact (map_add _ _ _).symm

end Prod

/-! ### Specialization of constants -/

/-- An element algebraic over constants is a constant. -/
lemma deriv_eq_zero_of_isAlgebraic_const {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [Differential Ω] [Algebra k Ω] (hk : ∀ c : k, (algebraMap k Ω c)′ = 0) (z : Ω)
    (hz : IsAlgebraic k z) : z′ = 0 := by
  have hint : IsIntegral k z := hz.isIntegral
  have hsep : (minpoly k z).Separable := (minpoly.irreducible hint).separable
  refine deriv_eq_zero_of_aeval_eq_zero (A := Ω) ((minpoly k z).map (algebraMap k Ω))
    (fun i ↦ ?_) z ?_ ?_
  · rw [coeff_map]; exact hk _
  · rw [aeval_map_algebraMap]; exact minpoly.aeval k z
  · rw [derivative_map, aeval_map_algebraMap]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval k z)

/-- **A point of a finitely generated domain** over a field, with values in an algebraically
closed field, at which a given non-zero element does not vanish (Zariski's lemma). -/
theorem exists_algHom_ne_zero {k : Type*} [Field k] {B : Type*} [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (b₀ : B) (hb₀ : b₀ ≠ 0) (Ω : Type*) [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] :
    ∃ σ : B →ₐ[k] Ω, σ b₀ ≠ 0 ∧ ∀ b, IsAlgebraic k (σ b) := by
  have hinj : Function.Injective (algebraMap B (Localization.Away b₀)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hb₀)
  haveI : Nontrivial (Localization.Away b₀) := hinj.nontrivial
  haveI : Algebra.FinitePresentation B (Localization.Away b₀) :=
    IsLocalization.Away.finitePresentation b₀
  haveI : Algebra.FiniteType k (Localization.Away b₀) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Localization.Away b₀)
  haveI := hm
  letI : Field (Localization.Away b₀ ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k (Localization.Away b₀ ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  haveI : Module.Finite k (Localization.Away b₀ ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing k _
  haveI : Algebra.IsAlgebraic k (Localization.Away b₀ ⧸ m) := Algebra.IsAlgebraic.of_finite k _
  let φ : (Localization.Away b₀ ⧸ m) →ₐ[k] Ω := IsAlgClosed.lift
  refine ⟨φ.comp ((Ideal.Quotient.mkₐ k m).comp
    (IsScalarTower.toAlgHom k B (Localization.Away b₀))), ?_, fun b ↦ ?_⟩
  · have hu : IsUnit (algebraMap B (Localization.Away b₀) b₀) :=
      IsLocalization.Away.algebraMap_isUnit b₀
    have h2 : IsUnit (φ ((Ideal.Quotient.mkₐ k m) (algebraMap B (Localization.Away b₀) b₀))) :=
      (hu.map (Ideal.Quotient.mkₐ k m)).map φ
    exact h2.ne_zero
  · exact (Algebra.IsAlgebraic.isAlgebraic (R := k)
      ((Ideal.Quotient.mkₐ k m) (algebraMap B (Localization.Away b₀) b))).algHom φ

section Nonvanishing

variable {k : Type*} {K : Type u} {Ω : Type v} [Field k] [CharZero k] [Field K] [Field Ω]
variable [Differential K] [Differential Ω] [Algebra k K] [Algebra k Ω] [Algebra K Ω]
variable [IsScalarTower k K Ω] [DifferentialAlgebra K Ω] [IsAlgClosed Ω]
variable {B : Type*} [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]

/-- **A specialization of the constants at which a given non-zero element of `K ⊗[k] B` does not
vanish**, with constant values. -/
theorem exists_pm_ne_zero (hk : ∀ c : k, (algebraMap k K c)′ = 0)
    (hkall : ∀ a : K, a′ = 0 → a ∈ Set.range (algebraMap k K))
    (t : K ⊗[k] B) (ht : t ≠ 0) :
    ∃ σ : B →ₐ[k] Ω, (∀ b, (σ b)′ = 0) ∧ pm (K := K) σ t ≠ 0 := by
  classical
  have hkΩ : ∀ c : k, (algebraMap k Ω c)′ = 0 := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k K Ω, deriv_algebraMap, hk, map_zero]
  let ℬ := Module.Free.chooseBasis k K
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left ℬ t
  have hc : c ≠ 0 := by
    rintro rfl
    exact ht (by simp)
  obtain ⟨j₀, hj₀⟩ := DFunLike.ne_iff.mp hc
  rw [Finsupp.zero_apply] at hj₀
  obtain ⟨σ, hσ, halg⟩ := exists_algHom_ne_zero (k := k) (c j₀) hj₀ Ω
  have hconst : ∀ b, (σ b)′ = 0 := fun b ↦ deriv_eq_zero_of_isAlgebraic_const hkΩ _ (halg b)
  refine ⟨σ, hconst, fun h0 ↦ hσ ?_⟩
  -- through the range of `σ`
  have hinj := pm_injective (K := K) (g := σ.range.val) hk hkall
    (fun a ↦ by obtain ⟨b, hb⟩ := a.2; rw [Subalgebra.coe_val, ← hb]; exact hconst b)
    Subtype.val_injective
  have hz : ((c.mapRange σ.rangeRestrict (map_zero _)).sum fun j a ↦ ℬ j ⊗ₜ[k] a) = 0 := by
    apply hinj
    rw [map_zero, ← h0, Finsupp.sum_mapRange_index (fun j ↦ by simp), map_finsuppSum,
      map_finsuppSum]
    refine Finsupp.sum_congr fun j _ ↦ ?_
    rw [pm_tmul, pm_tmul]
    rfl
  have h1 := DFunLike.congr_fun (TensorProduct.sum_tmul_basis_left_eq_zero ℬ _ hz) j₀
  rw [Finsupp.mapRange_apply, Finsupp.zero_apply] at h1
  exact congrArg Subtype.val h1

end Nonvanishing

/-! ### Clearing denominators in a Liouville form -/

section Clear

variable {R : Type*} [CommRing R]

/-- The product of the logarithm arguments. -/
def pL (L : List (R × R)) : R := (L.map Prod.snd).prod

/-- `∑ⱼ cⱼ δ(wⱼ) ∏_{k ≠ j} wₖ`. -/
def sL (δ : R → R) : List (R × R) → R
  | [] => 0
  | cw :: L => cw.1 * δ cw.2 * pL L + cw.2 * sL δ L

lemma pL_cons (cw : R × R) (L : List (R × R)) : pL (cw :: L) = cw.2 * pL L := by
  simp [pL]

lemma map_pL {S : Type*} [CommRing S] (φ : R →+* S) (L : List (R × R)) :
    φ (pL L) = pL (L.map (Prod.map φ φ)) := by
  induction L with
  | nil => simp [pL]
  | cons cw L ih => rw [List.map_cons, pL_cons, pL_cons, map_mul, ih]; rfl

lemma map_sL {S : Type*} [CommRing S] (φ : R →+* S) (δ : R → R) (δ' : S → S)
    (h : ∀ r, φ (δ r) = δ' (φ r)) (L : List (R × R)) :
    φ (sL δ L) = sL δ' (L.map (Prod.map φ φ)) := by
  induction L with
  | nil => simp [sL]
  | cons cw L ih =>
    rw [List.map_cons, sL, sL, map_add, map_mul, map_mul, map_mul, h, ih, map_pL]
    rfl

end Clear

section ClearField

variable {F : Type*} [Field F] [Differential F]

lemma sL_eq (L : List (F × F)) (hw : ∀ cw ∈ L, cw.2 ≠ 0) :
    sL (fun z : F ↦ z′) L = pL L * (L.map fun cw ↦ cw.1 * logDeriv cw.2).sum := by
  induction L with
  | nil => simp [sL, pL]
  | cons cw L ih =>
    have h0 : cw.2 ≠ 0 := hw cw List.mem_cons_self
    rw [sL, ih fun c hc ↦ hw c (List.mem_cons_of_mem _ hc), pL_cons, List.map_cons, List.sum_cons,
      logDeriv]
    field_simp

lemma pL_ne_zero (L : List (F × F)) (hw : ∀ cw ∈ L, cw.2 ≠ 0) : pL L ≠ 0 := by
  induction L with
  | nil => simp [pL]
  | cons cw L ih =>
    rw [pL_cons]
    exact mul_ne_zero (hw cw List.mem_cons_self) (ih fun c hc ↦ hw c (List.mem_cons_of_mem _ hc))

/-- **A Liouville form, cleared of its denominators.** -/
lemma liouville_clear (f n d : F) (L : List (F × F)) (hd : d ≠ 0) (hw : ∀ cw ∈ L, cw.2 ≠ 0) :
    f = (n / d)′ + (L.map fun cw ↦ cw.1 * logDeriv cw.2).sum ↔
      f * d ^ 2 * pL L = (n′ * d - n * d′) * pL L + d ^ 2 * sL (fun z : F ↦ z′) L := by
  have hp := pL_ne_zero L hw
  have hdp : d ^ 2 * pL L ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd) hp
  have key : ((n / d)′ + (L.map fun cw ↦ cw.1 * logDeriv cw.2).sum) * (d ^ 2 * pL L) =
      (n′ * d - n * d′) * pL L + d ^ 2 * (pL L * (L.map fun cw ↦ cw.1 * logDeriv cw.2).sum) := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [sL_eq L hw]
  constructor
  · intro h
    rw [mul_assoc, h, key]
  · intro h
    apply mul_right_cancel₀ hdp
    rw [key, ← h, mul_assoc]

end ClearField

/-! ### A Liouville form in an algebraic extension -/

section Algebraic

variable {K Ω : Type u} [Field K] [Differential K] [CharZero K] [Field Ω] [Differential Ω]
variable [Algebra K Ω] [DifferentialAlgebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **A Liouville form in an algebraic extension gives an elementary integral**: its finitely
many elements lie in a finite extension. -/
theorem hasElementaryIntegral_of_liouville_algebraic (f : K) (v : Ω) (L : List (Ω × Ω))
    (hL : ∀ cw ∈ L, cw.1′ = 0 ∧ cw.2 ≠ 0)
    (h : algebraMap K Ω f = v′ + (L.map fun cw ↦ cw.1 * logDeriv cw.2).sum) :
    HasElementaryIntegral f := by
  classical
  let S : Finset Ω := insert v (L.flatMap fun cw ↦ [cw.1, cw.2]).toFinset
  haveI : FiniteDimensional K (IntermediateField.adjoin K (S : Set Ω)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have hsub : (S : Set Ω) ⊆ IntermediateField.adjoin K (S : Set Ω) :=
    IntermediateField.subset_adjoin K _
  have hv : v ∈ IntermediateField.adjoin K (S : Set Ω) :=
    hsub (by simp [S])
  have hc : ∀ cw ∈ L, cw.1 ∈ IntermediateField.adjoin K (S : Set Ω) ∧
      cw.2 ∈ IntermediateField.adjoin K (S : Set Ω) := fun cw hcw ↦
    ⟨hsub (by
        simp only [S, Finset.coe_insert, List.coe_toFinset, Set.mem_insert_iff, Set.mem_setOf_eq,
          List.mem_flatMap]
        exact Or.inr ⟨cw, hcw, by simp⟩),
      hsub (by
        simp only [S, Finset.coe_insert, List.coe_toFinset, Set.mem_insert_iff, Set.mem_setOf_eq,
          List.mem_flatMap]
        exact Or.inr ⟨cw, hcw, by simp⟩)⟩
  -- the derivation of the finite extension is the restriction
  have hder : ∀ z : IntermediateField.adjoin K (S : Set Ω), ((z′ : _) : Ω) = (z : Ω)′ :=
    fun z ↦ (deriv_algebraMap (A := IntermediateField.adjoin K (S : Set Ω)) (B := Ω) z).symm
  have hform := hasElementaryIntegral_of_liouville_form
    (⟨v, hv⟩ : IntermediateField.adjoin K (S : Set Ω))
    (L.pmap (fun cw (hcw : cw.1 ∈ IntermediateField.adjoin K (S : Set Ω) ∧
        cw.2 ∈ IntermediateField.adjoin K (S : Set Ω)) ↦
      ((⟨cw.1, hcw.1⟩ : IntermediateField.adjoin K (S : Set Ω)),
        (⟨cw.2, hcw.2⟩ : IntermediateField.adjoin K (S : Set Ω)))) hc)
    (by
      intro p hp
      obtain ⟨cw, hcw, rfl⟩ := List.mem_pmap.mp hp
      refine ⟨Subtype.ext ?_, fun h0 ↦ (hL cw hcw).2 (congrArg Subtype.val h0)⟩
      rw [hder]
      exact (hL cw hcw).1)
  have hval : (⟨v, hv⟩ : IntermediateField.adjoin K (S : Set Ω))′ +
      ((L.pmap (fun cw (hcw : cw.1 ∈ IntermediateField.adjoin K (S : Set Ω) ∧
        cw.2 ∈ IntermediateField.adjoin K (S : Set Ω)) ↦
      ((⟨cw.1, hcw.1⟩ : IntermediateField.adjoin K (S : Set Ω)),
        (⟨cw.2, hcw.2⟩ : IntermediateField.adjoin K (S : Set Ω)))) hc).map
        fun p ↦ p.1 * logDeriv p.2).sum =
      algebraMap K (IntermediateField.adjoin K (S : Set Ω)) f := by
    apply Subtype.ext
    change _ = algebraMap K Ω f
    rw [h, IntermediateField.coe_add, hder]
    congr 1
    rw [List.map_pmap]
    have : ∀ l : List (IntermediateField.adjoin K (S : Set Ω)),
        ((l.sum : IntermediateField.adjoin K (S : Set Ω)) : Ω) = (l.map Subtype.val).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.sum_cons, IntermediateField.coe_add, ih, List.map_cons,
          List.sum_cons]
    rw [this, List.map_pmap]
    congr 1
    rw [← List.pmap_eq_map (f := fun cw : Ω × Ω ↦ cw.1 * logDeriv cw.2) (l := L) hc]
    refine List.pmap_congr_left _ fun cw _ h1 _ ↦ ?_
    simp only [logDeriv, IntermediateField.coe_mul, IntermediateField.coe_div, hder]
  rw [hval] at hform
  exact (hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional f).mp
    hform

end Algebraic

/-! ### The descent -/

section Descent

variable {k : Type*} [Field k] [CharZero k] {K : Type u} [Field K] [Differential K] [CharZero K]
variable {M : Type v} [Field M] [Differential M] [Algebra k K] [Algebra k M] [Algebra K M]
variable [IsScalarTower k K M] [DifferentialAlgebra K M]

/-- Elements of `K[S]` come from `K ⊗[k] k[S]`. -/
lemma exists_pm_eq (S : Set M) (r : M) (hr : r ∈ Algebra.adjoin K S) :
    ∃ t : K ⊗[k] (Algebra.adjoin k S), pm (K := K) (Algebra.adjoin k S).val t = r := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1 ⊗ₜ ⟨x, Algebra.subset_adjoin hx⟩, by rw [pm_tmul]; simp⟩
  | algebraMap a => exact ⟨a ⊗ₜ 1, by rw [pm_tmul]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨tx, rfl⟩ := hx
    obtain ⟨ty, rfl⟩ := hy
    exact ⟨tx + ty, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨tx, rfl⟩ := hx
    obtain ⟨ty, rfl⟩ := hy
    exact ⟨tx * ty, map_mul _ _ _⟩

lemma pL_ne_zero_imp {F : Type*} [Field F] (L : List (F × F)) (h : pL L ≠ 0) :
    ∀ cw ∈ L, cw.2 ≠ 0 := by
  intro cw hcw h0
  apply h
  unfold pL
  exact List.prod_eq_zero (List.mem_map.mpr ⟨cw, hcw, h0⟩)

set_option maxHeartbeats 1600000 in
/-- **A Liouville form over finitely many constants descends**: if `f ∈ K` has a Liouville form
in an extension `M` whose elements lie in `K(constants of M)`, then `f` has an elementary
integral over `K`. The constants are specialized to algebraic values (Zariski's lemma) at a point
where no denominator and no logarithm argument vanishes. -/
theorem hasElementaryIntegral_of_liouville_constGen
    (hk : ∀ c : k, (algebraMap k K c)′ = 0)
    (hkall : ∀ a : K, a′ = 0 → a ∈ Set.range (algebraMap k K))
    (f : K) (v : M) (L : List (M × M)) (hL : ∀ cw ∈ L, cw.1′ = 0 ∧ cw.2 ≠ 0)
    (hv : v ∈ IntermediateField.adjoin K {c : M | c′ = 0})
    (hw : ∀ cw ∈ L, cw.2 ∈ IntermediateField.adjoin K {c : M | c′ = 0})
    (h : algebraMap K M f = v′ + (L.map fun cw ↦ cw.1 * logDeriv cw.2).sum) :
    HasElementaryIntegral f := by
  classical
  -- A. finitely many constants
  obtain ⟨S, hS, hvS, hLS⟩ : ∃ S : Finset M, (∀ s ∈ S, s′ = 0) ∧
      v ∈ IntermediateField.adjoin K (S : Set M) ∧
      ∀ cw ∈ L, cw.1 ∈ S ∧ cw.2 ∈ IntermediateField.adjoin K (S : Set M) := by
    clear h
    induction L with
    | nil =>
      obtain ⟨T, hT, hvT⟩ := IntermediateField.exists_finset_of_mem_adjoin hv
      exact ⟨T, fun s hs ↦ hT hs, hvT, fun cw hcw ↦ absurd hcw List.not_mem_nil⟩
    | cons cw L ih =>
      obtain ⟨S, hS, hvS, hLS⟩ := ih (fun c hc ↦ hL c (List.mem_cons_of_mem _ hc))
        (fun c hc ↦ hw c (List.mem_cons_of_mem _ hc))
      obtain ⟨T, hT, hwT⟩ := IntermediateField.exists_finset_of_mem_adjoin
        (hw cw List.mem_cons_self)
      refine ⟨insert cw.1 (S ∪ T), ?_, ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact (hL cw List.mem_cons_self).1
        · rcases Finset.mem_union.mp hs with hs | hs
          · exact hS s hs
          · exact hT hs
      · exact IntermediateField.adjoin.mono K _ _ (by
          intro s hs; simp only [Finset.coe_insert, Finset.coe_union]
          exact Or.inr (Or.inl hs)) hvS
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨Finset.mem_insert_self _ _, IntermediateField.adjoin.mono K _ _ (by
            intro s hs; simp only [Finset.coe_insert, Finset.coe_union]
            exact Or.inr (Or.inr hs)) hwT⟩
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (hLS c hc).1),
            IntermediateField.adjoin.mono K _ _ (by
              intro s hs; simp only [Finset.coe_insert, Finset.coe_union]
              exact Or.inr (Or.inl hs)) (hLS c hc).2⟩
  -- B. the algebra of constants and the map `μ`
  have hkM : ∀ c : k, (algebraMap k M c)′ = 0 := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k K M, deriv_algebraMap, hk, map_zero]
  have hA : ∀ a : Algebra.adjoin k (S : Set M), ((Algebra.adjoin k (S : Set M)).val a)′ = 0 := by
    rintro ⟨a, ha⟩
    change a′ = 0
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap c => exact hkM c
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  haveI : Algebra.FiniteType k (Algebra.adjoin k (S : Set M)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset S)
  have hμ := pm_injective (K := K) (g := (Algebra.adjoin k (S : Set M)).val) hk hkall hA
    Subtype.val_injective
  set μ := pm (K := K) (Algebra.adjoin k (S : Set M)).val with hμdef
  have hμd : ∀ t, μ (dT hk _ t) = (μ t)′ := pm_dT _ hk hA
  -- C. representatives
  have hrep : ∀ z ∈ IntermediateField.adjoin K (S : Set M), ∃ a b, z = μ a / μ b := by
    intro z hz
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    obtain ⟨a, rfl⟩ := exists_pm_eq (k := k) (K := K) (S : Set M) r hr
    obtain ⟨b, rfl⟩ := exists_pm_eq (k := k) (K := K) (S : Set M) s hs
    exact ⟨a, b, rfl⟩
  obtain ⟨tN, tD, hD0, hvND⟩ : ∃ tN tD, μ tD ≠ 0 ∧ v = μ tN / μ tD := by
    obtain ⟨a, b, hab⟩ := hrep v hvS
    by_cases hb : μ b = 0
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [hab, hb, div_zero, map_zero, zero_div]⟩
    · exact ⟨a, b, hb, hab⟩
  obtain ⟨LT, hLT, hLTsum⟩ : ∃ LT : List ((K ⊗[k] Algebra.adjoin k (S : Set M)) ×
        (K ⊗[k] Algebra.adjoin k (S : Set M))),
      (∀ p ∈ LT, μ p.2 ≠ 0 ∧ ∃ c : Algebra.adjoin k (S : Set M), p.1 = 1 ⊗ₜ c) ∧
      (LT.map fun p ↦ μ p.1 * logDeriv (μ p.2)).sum =
        (L.map fun cw ↦ cw.1 * logDeriv cw.2).sum := by
    clear h hw
    induction L with
    | nil => exact ⟨[], fun p hp ↦ absurd hp List.not_mem_nil, rfl⟩
    | cons cw L ih =>
      obtain ⟨LT, hLT, hsum⟩ := ih (fun c hc ↦ hL c (List.mem_cons_of_mem _ hc))
        (fun c hc ↦ hLS c (List.mem_cons_of_mem _ hc))
      obtain ⟨hcS, hwS⟩ := hLS cw List.mem_cons_self
      obtain ⟨a, b, hab⟩ := hrep cw.2 hwS
      have hw0 := (hL cw List.mem_cons_self).2
      rw [hab] at hw0
      obtain ⟨ha0, hb0⟩ := div_ne_zero_iff.mp hw0
      let cA : Algebra.adjoin k (S : Set M) := ⟨cw.1, Algebra.subset_adjoin hcS⟩
      refine ⟨(1 ⊗ₜ cA, a) :: (1 ⊗ₜ (-cA), b) :: LT, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨ha0, cA, rfl⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hb0, -cA, rfl⟩
          · exact hLT p hp
      · simp only [List.map_cons, List.sum_cons, hsum]
        have h1 : μ (1 ⊗ₜ cA) = cw.1 := by rw [hμdef, pm_tmul]; simp [cA]
        have h2 : μ (1 ⊗ₜ (-cA)) = -cw.1 := by rw [hμdef, pm_tmul]; simp [cA]
        rw [h1, h2, hab, logDeriv_div _ _ ha0 hb0]
        ring
  -- D. the cleared identity, in `M` then in the tensor product
  have hid : algebraMap K M f = (μ tN / μ tD)′ +
      ((LT.map (Prod.map μ μ)).map fun cw ↦ cw.1 * logDeriv cw.2).sum := by
    rw [h, hvND, ← hLTsum, List.map_map]
    rfl
  have hwM : ∀ cw ∈ LT.map (Prod.map μ μ), cw.2 ≠ 0 := by
    intro cw hcw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcw
    exact (hLT p hp).1
  have hpμ : μ (pL LT) = pL (LT.map (Prod.map μ μ)) := map_pL (μ : _ →+* M) LT
  have hclr := (liouville_clear (algebraMap K M f) (μ tN) (μ tD) _ hD0 hwM).mp hid
  have hET : (f ⊗ₜ[k] (1 : Algebra.adjoin k (S : Set M))) * tD ^ 2 * pL LT =
      (dT hk _ tN * tD - tN * dT hk _ tD) * pL LT + tD ^ 2 * sL (dT hk _) LT := by
    apply hμ
    have hf : μ (f ⊗ₜ[k] (1 : Algebra.adjoin k (S : Set M))) = algebraMap K M f := by
      rw [hμdef, pm_tmul]; simp
    rw [map_add, map_mul, map_mul, map_mul, map_sub, map_mul, map_mul, map_mul, map_pow,
      hf, hμd, hμd]
    have hs : μ (sL (dT hk _) LT) = sL (fun z : M ↦ z′) (LT.map (Prod.map μ μ)) :=
      map_sL (μ : _ →+* M) (dT hk _) (fun z : M ↦ z′) hμd LT
    rw [hpμ, hs]
    exact hclr
  -- E. a specialization at which `tD` and the logarithm arguments do not vanish
  have ht0 : tD * pL LT ≠ 0 := by
    intro h0
    have := congrArg μ h0
    rw [map_mul, map_zero, hpμ] at this
    exact (mul_ne_zero hD0 (pL_ne_zero _ hwM)) this
  obtain ⟨σ, hσc, hσne⟩ := exists_pm_ne_zero (K := K) (Ω := AlgebraicClosure K) hk hkall
    (tD * pL LT) ht0
  set ν := pm (K := K) σ with hνdef
  have hνd : ∀ t, ν (dT hk _ t) = (ν t)′ := pm_dT _ hk hσc
  have hpν : ν (pL LT) = pL (LT.map (Prod.map ν ν)) :=
    map_pL (ν : _ →+* AlgebraicClosure K) LT
  have hsν : ν (sL (dT hk _) LT) =
      sL (fun z : AlgebraicClosure K ↦ z′) (LT.map (Prod.map ν ν)) :=
    map_sL (ν : _ →+* AlgebraicClosure K) (dT hk _) (fun z ↦ z′) hνd LT
  rw [map_mul, hpν] at hσne
  have hνD : ν tD ≠ 0 := left_ne_zero_of_mul hσne
  have hνw : ∀ cw ∈ LT.map (Prod.map ν ν), cw.2 ≠ 0 :=
    pL_ne_zero_imp _ (right_ne_zero_of_mul hσne)
  have hνf : ν (f ⊗ₜ[k] (1 : Algebra.adjoin k (S : Set M))) =
      algebraMap K (AlgebraicClosure K) f := by
    rw [hνdef, pm_tmul]; simp
  have hEΩ := congrArg ν hET
  rw [map_add, map_mul, map_mul, map_mul, map_sub, map_mul, map_mul, map_mul, map_pow,
    hνf, hνd, hνd, hpν, hsν] at hEΩ
  have hfin := (liouville_clear (algebraMap K (AlgebraicClosure K) f) (ν tN) (ν tD) _ hνD
    hνw).mpr hEΩ
  -- F. a Liouville form in the algebraic closure
  refine hasElementaryIntegral_of_liouville_algebraic f (ν tN / ν tD) (LT.map (Prod.map ν ν))
    (fun cw hcw ↦ ⟨?_, hνw cw hcw⟩) hfin
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcw
  obtain ⟨c, hc⟩ := (hLT p hp).2
  change (ν p.1)′ = 0
  rw [hc, hνdef, pm_tmul, map_one, one_mul]
  exact hσc c

end Descent

/-! ### The theorem -/

section Final

variable {K : Type u} {E : Type v} [Field K] [Field E] [Differential K] [Differential E]
variable [CharZero K]
variable [Algebra K E] [DifferentialAlgebra K E]

set_option maxHeartbeats 800000 in
/-- **Descent of constants.** If `E` is generated over `K` by constants and `f ∈ K` has an
elementary integral over `E`, then `f` has an elementary integral over `K`. -/
theorem HasElementaryIntegral.of_const_ext
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin K {c : E | c′ = 0}) (f : K)
    (h : HasElementaryIntegral (algebraMap K E f)) : HasElementaryIntegral f := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  obtain ⟨E₂, _, _, _, _, hE₂, g, hg⟩ := h
  obtain ⟨ι, sI, c, u, v, hdata, hv, heq⟩ := liouville_strong hE₂ (algebraMap K E f) g hg
  letI : Algebra K E₂ := ((algebraMap E E₂).comp (algebraMap K E)).toAlgebra
  haveI : IsScalarTower K E E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : DifferentialAlgebra K E₂ := ⟨fun a ↦ by
    change (algebraMap E E₂ (algebraMap K E a))′ = algebraMap E E₂ (algebraMap K E a′)
    rw [deriv_algebraMap, deriv_algebraMap]⟩
  letI iKK : Algebra (constants K) K := (constants K).subtype.toAlgebra
  letI iKE : Algebra (constants K) E₂ :=
    ((algebraMap K E₂).comp (constants K).subtype).toAlgebra
  haveI iT : IsScalarTower (constants K) K E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : CharZero (constants K) := ⟨fun a b hab ↦ by
    have := congrArg (fun z : constants K ↦ (z : K)) hab
    simpa using this⟩
  have hk : ∀ c : constants K, (algebraMap (constants K) K c)′ = 0 := fun c ↦ c.2
  have hkall : ∀ a : K, a′ = 0 → a ∈ Set.range (algebraMap (constants K) K) :=
    fun a ha ↦ ⟨⟨a, ha⟩, rfl⟩
  -- `E(constants) ⊆ K(constants)` inside `E₂`
  have himg : ∀ e : E, algebraMap E E₂ e ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0} := by
    intro e
    have hle : IntermediateField.adjoin K {c : E | c′ = 0} ≤
        (IntermediateField.adjoin K {c : E₂ | c′ = 0}).comap (IsScalarTower.toAlgHom K E E₂) := by
      rw [IntermediateField.adjoin_le_iff]
      intro c hc
      change algebraMap E E₂ c ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0}
      exact IntermediateField.subset_adjoin K _
        (by change (algebraMap E E₂ c)′ = 0; rw [deriv_algebraMap, hc, map_zero])
    exact hle (hgen e)
  have hsub : ∀ z ∈ constField E E₂, z ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0} := by
    let N : IntermediateField E E₂ :=
      { carrier := {w | w ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0}}
        mul_mem' := fun {a b} (ha : a ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0})
            (hb : b ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0}) ↦
          show a * b ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0} from mul_mem ha hb
        one_mem' := show (1 : E₂) ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0} from one_mem _
        add_mem' := fun {a b} (ha : a ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0})
            (hb : b ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0}) ↦
          show a + b ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0} from add_mem ha hb
        zero_mem' := show (0 : E₂) ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0} from
          zero_mem _
        algebraMap_mem' := himg
        inv_mem' := fun x (hx : x ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0}) ↦
          show x⁻¹ ∈ IntermediateField.adjoin K {c : E₂ | c′ = 0} from inv_mem hx }
    have hle : constField E E₂ ≤ N := by
      unfold constField
      rw [IntermediateField.adjoin_le_iff]
      exact fun c hc ↦ IntermediateField.subset_adjoin K _ hc
    exact fun z hz ↦ hle hz
  refine @hasElementaryIntegral_of_liouville_constGen (constants K) _ _ K _ _ _ E₂ _ _ iKK iKE
    _ iT _ hk hkall f v (sI.toList.map fun i ↦ (c i, u i)) ?_ (hsub v hv) ?_ ?_
  · intro cw hcw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcw
    have := hdata i (Finset.mem_toList.mp hi)
    exact ⟨this.1, this.2.2⟩
  · intro cw hcw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcw
    exact hsub _ (hdata i (Finset.mem_toList.mp hi)).2.1
  · change algebraMap E E₂ (algebraMap K E f) = _
    rw [heq, List.map_map, add_comm]
    congr 1
    exact (Finset.sum_map_toList sI _).symm

/-- **Elementary integrability does not depend on an extension by constants.** -/
theorem hasElementaryIntegral_const_ext_iff
    (hgen : ∀ z : E, z ∈ IntermediateField.adjoin K {c : E | c′ = 0}) (f : K) :
    HasElementaryIntegral (algebraMap K E f) ↔ HasElementaryIntegral f :=
  ⟨HasElementaryIntegral.of_const_ext hgen f, fun h ↦ h.over_ext E⟩

/-- **The same along a morphism of differential fields**: if `j : K → L` commutes with the
derivations and `L` is generated, as a field, by the image of `j` and constants, then `f ∈ K` has
an elementary integral over `K` if and only if `j f` has one over `L`. -/
theorem hasElementaryIntegral_map_iff {L : Type v} [Field L] [Differential L] (j : K →+* L)
    (hj : ∀ a : K, (j a)′ = j a′)
    (hgen : ∀ z : L, z ∈ Subfield.closure (Set.range j ∪ {c : L | c′ = 0})) (f : K) :
    HasElementaryIntegral (j f) ↔ HasElementaryIntegral f := by
  letI : Algebra K L := j.toAlgebra
  haveI : DifferentialAlgebra K L := ⟨hj⟩
  refine hasElementaryIntegral_const_ext_iff (K := K) (E := L) (fun z ↦ ?_) f
  have hle : Subfield.closure (Set.range j ∪ {c : L | c′ = 0}) ≤
      (IntermediateField.adjoin K {c : L | c′ = 0}).toSubfield := by
    rw [Subfield.closure_le]
    rintro w (⟨a, rfl⟩ | hw)
    · exact (IntermediateField.adjoin K {c : L | c′ = 0}).algebraMap_mem a
    · exact IntermediateField.subset_adjoin K _ hw
  exact hle (hgen z)

end Final

end Differential
