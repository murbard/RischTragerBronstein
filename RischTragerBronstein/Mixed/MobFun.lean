import RischTragerBronstein.Mixed.MumTrace
import RischTragerBronstein.Mixed.TraceCert

/-!
# The trace functional with several kinds of residues (a118)

a109's `exists_trace_functional` (`ℓ(z) = Tr(z/γ)/[K : ℚ]` on `K = ℚ(γ, aᵢ)`), built on a larger
field `K = ℚ(γ, aᵢ, zⱼ)`: it keeps a109's values on `γ g(aᵢ)` (`Tr_{ℚ(aᵢ)/ℚ}(g(aᵢ))/deg Uᵢ`) and,
as in a108's `indep_of_trace`, vanishes on every `c(t) u` with `t` among the `aᵢ, zⱼ`, `u` among
the `zⱼ`, `u² = Q(t)` and `Q(t)/q₀` not a square in `ℚ(t)` (`trace_odd`). a118 uses it for the
orbits where `f/q₀` is not a square (`u` an ordinate) and for the points at infinity (`t = θ`, a
root of `f`, `u = √lc(f)`).

* **`exists_trace_functional2`**.
-/

open Polynomial CPoly IntermediateField

namespace Sup

section Functional2

variable {F : Type*} [Field F] [CharZero F]

theorem exists_trace_functional2 {m n : ℕ} (a : Fin m → F) (U : Fin m → ℚ[X])
    (hU : ∀ i, Irreducible (U i)) (hUm : ∀ i, (U i).Monic) (haU : ∀ i, aeval (a i) (U i) = 0)
    (z : Fin n → F) (hz : ∀ j, IsIntegral ℚ (z j))
    (γ : F) (q0 : ℚ) (hγ : γ * γ = (q0 : F)) (hγ0 : γ ≠ 0) :
    ∃ ℓ : F →ₗ[ℚ] ℚ, (∀ i (g : ℚ[X]), ℓ (γ * aeval (a i) g) =
      (∑ j ∈ Finset.range (U i).natDegree, ((g * X ^ j) %ₘ U i).coeff j) / (U i).natDegree) ∧
      ∀ (t u : F) (Q P1 P2 : ℚ[X]), (t ∈ Set.range a ∨ t ∈ Set.range z) → u ∈ Set.range z →
        u * u = aeval t Q → (∀ r : ℚ[X], aeval t r * aeval t r * (q0 : F) ≠ aeval t Q) →
        ℓ (aeval t P1 / aeval t P2 * u) = 0 := by
  classical
  have hai : ∀ i, IsIntegral ℚ (a i) := fun i ↦ ⟨U i, hUm i, by rw [← aeval_def]; exact haU i⟩
  have hγi : IsIntegral ℚ γ := by
    refine ⟨X ^ 2 - Polynomial.C q0, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [← aeval_def, map_sub, map_pow, aeval_X, aeval_C, sq, hγ, eq_ratCast, sub_self]
  set T : Set F := insert γ (Set.range a ∪ Set.range z) with hT
  set K2 := adjoin ℚ T with hK2
  have : FiniteDimensional ℚ K2 := finiteDimensional_adjoin (by
    rintro x (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact hγi
    · exact hai i
    · exact hz j)
  have hγK : γ ∈ K2 := subset_adjoin _ _ (Set.mem_insert _ _)
  have haK : ∀ i, a i ∈ K2 := fun i ↦
    subset_adjoin _ _ (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
  have hzK : ∀ j, z j ∈ K2 := fun j ↦
    subset_adjoin _ _ (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩))
  set γ' : K2 := ⟨γ, hγK⟩ with hγ'
  have hγ'0 : γ' ≠ 0 := fun h0 ↦ hγ0 (congrArg Subtype.val h0)
  set n2 : ℕ := Module.finrank ℚ K2 with hn2
  set ℓK : K2 →ₗ[ℚ] ℚ :=
    ((n2 : ℚ)⁻¹) • ((Algebra.trace ℚ K2).comp (LinearMap.mulLeft ℚ γ'⁻¹)) with hℓK
  -- the extension to `F`
  let ιL : K2 →ₗ[ℚ] F := K2.val.toLinearMap
  have hinj : Function.Injective ιL := K2.val.injective
  let e := LinearEquiv.ofInjective ιL hinj
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend (ℓK.comp e.symm.toLinearMap)
  have hΛv : ∀ k : K2, Λ (k : F) = ℓK k := by
    intro k
    have := congrArg (fun G : LinearMap.range ιL →ₗ[ℚ] ℚ ↦ G (e k)) hΛ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Submodule.subtype_apply] at this
    rw [← this]
    rfl
  have hvalA : ∀ (x : K2) (P : ℚ[X]), ((aeval x P : K2) : F) = aeval (x : F) P := fun x P ↦ by
    show K2.val (aeval x P) = _
    rw [← aeval_algHom_apply]; rfl
  refine ⟨Λ, fun i g ↦ ?_, fun t u Q P1 P2 ht hu hu2 hns ↦ ?_⟩
  · set a' : K2 := ⟨a i, haK i⟩ with ha'
    have hmem : γ * aeval (a i) g = ((γ' * aeval a' g : K2) : F) := by
      rw [IntermediateField.coe_mul, hvalA]
    rw [hmem, hΛv, hℓK, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      ← mul_assoc, inv_mul_cancel₀ hγ'0, one_mul, smul_eq_mul]
    have hai' : IsIntegral ℚ a' := by
      obtain ⟨P, hPm, hP⟩ := hai i
      refine ⟨P, hPm, ?_⟩
      rw [← aeval_def] at hP ⊢
      apply Subtype.ext
      show K2.val (aeval a' P) = K2.val 0
      rw [← aeval_algHom_apply, map_zero]
      exact hP
    have hmin : minpoly ℚ a' = U i := by
      refine (minpoly.eq_of_irreducible_of_monic (hU i) ?_ (hUm i)).symm
      apply Subtype.ext
      show K2.val (aeval a' (U i)) = K2.val 0
      rw [← aeval_algHom_apply, map_zero]
      exact haU i
    set E := ℚ⟮a'⟯ with hE
    set pb := adjoin.powerBasis hai' with hpb
    have hgen : aeval a' g = algebraMap E K2 (aeval pb.gen g) := by
      rw [hpb, adjoin.powerBasis_gen, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    have htr := trace_aeval_pb pb g
    rw [hpb, adjoin.powerBasis_dim, adjoin.powerBasis_gen, minpoly_gen, hmin] at htr
    rw [hgen, ← Algebra.trace_trace (S := E), Algebra.trace_algebraMap, map_nsmul, hpb,
      adjoin.powerBasis_gen, htr]
    have hfr : n2 = Module.finrank E K2 * (U i).natDegree := by
      rw [hn2, ← Module.finrank_mul_finrank ℚ E K2, mul_comm, adjoin.finrank hai', hmin]
    have hE0 : 0 < Module.finrank E K2 := Module.finrank_pos
    rw [hfr, nsmul_eq_mul]
    push_cast
    have h1 : (Module.finrank E K2 : ℚ) ≠ 0 := by exact_mod_cast hE0.ne'
    by_cases hd : ((U i).natDegree : ℚ) = 0
    · rw [hd]; simp
    · field_simp
  · -- an odd element: its trace vanishes
    have htK : t ∈ K2 := by
      rcases ht with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact haK i
      · exact hzK j
    have huK : u ∈ K2 := by obtain ⟨j, rfl⟩ := hu; exact hzK j
    set t' : K2 := ⟨t, htK⟩ with ht'
    have htv : ((t' : K2) : F) = t := rfl
    set u' : K2 := (⟨u, huK⟩ : K2) * γ'⁻¹ with hu'
    have hti : IsIntegral ℚ t' := by
      have hti0 : IsIntegral ℚ t := by
        rcases ht with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact hai i
        · exact hz j
      obtain ⟨P, hPm, hP⟩ := hti0
      refine ⟨P, hPm, ?_⟩
      apply Subtype.ext
      rw [← aeval_def] at hP ⊢
      rw [hvalA, htv, hP]; rfl
    have hvalu : ((u' : K2) : F) = u / γ := by simp [hu', hγ', div_eq_mul_inv]
    have hu2' : u' * u' = aeval t' (Polynomial.C (q0⁻¹) * Q) := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, hvalu, hvalA, htv, map_mul, aeval_C, eq_ratCast,
        div_mul_div_comm, hu2, hγ, Rat.cast_inv]
      field_simp
    have hns' : ∀ r : ℚ[X], aeval t' r * aeval t' r ≠ aeval t' (Polynomial.C (q0⁻¹) * Q) := by
      intro r hr
      apply hns r
      have := congrArg Subtype.val hr
      rw [IntermediateField.coe_mul, hvalA, hvalA, htv, map_mul, aeval_C, eq_ratCast] at this
      rw [this, Rat.cast_inv]
      have hq0 : (q0 : F) ≠ 0 := by rw [← hγ]; exact mul_ne_zero hγ0 hγ0
      field_simp
    have hmem : aeval t P1 / aeval t P2 * u =
        ((γ' * (aeval t' P1 / aeval t' P2 * u') : K2) : F) := by
      rw [IntermediateField.coe_mul, IntermediateField.coe_mul, IntermediateField.coe_div,
        hvalA, hvalA, hvalu, htv]
      simp only [hγ']
      field_simp
    rw [hmem, hΛv, hℓK, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      ← mul_assoc, inv_mul_cancel₀ hγ'0, one_mul,
      TC.trace_odd t' u' _ hti hu2' hns' P1 P2, smul_zero]

end Functional2

end Sup
