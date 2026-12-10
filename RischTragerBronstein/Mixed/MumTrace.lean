import RischTragerBronstein.Mixed.ConstMumAux

/-!
# The trace functional on the residues of several orbits (a109)

When every residue is `γ g(α)` with `γ² = q₀ ∈ ℚ` and `g(α) ∈ ℚ(α)` for a pole `α` of an
irreducible factor `U` of the poles, the functional `ℓ(z) = Tr_{K/ℚ}(z/γ)/[K : ℚ]` (over a finite
subfield `K` containing everything, extended to the whole field) takes the **same rational value
on the whole orbit**: `Tr_{ℚ(α)/ℚ}(g(α))/deg U`, computed in the power basis of `ℚ[x]/(U)`.

* **`trace_aeval_pb`**: in a power basis, `Tr(g(θ)) = ∑ⱼ [Xʲ](g Xʲ mod μ)`;
* `trC` (computable), **`trC_eq`**: the same sum with the remainders of `CPoly.divMod`;
* **`exists_trace_functional`**: the functional, with its values on all the orbits.
-/

open Polynomial CPoly IntermediateField

namespace Sup

section PB

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **The trace of `g(θ)`** in a power basis: `Tr(g(θ)) = ∑ⱼ [Xʲ](g Xʲ mod μ)`. -/
theorem trace_aeval_pb (pb : PowerBasis K M) (g : K[X]) :
    Algebra.trace K M (aeval pb.gen g) = ∑ j ∈ Finset.range pb.dim,
      ((g * X ^ j) %ₘ minpoly K pb.gen).coeff j := by
  classical
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ((g * X ^ j) %ₘ minpoly K pb.gen).coeff j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis]
  set μ := minpoly K pb.gen
  have hμ : μ.Monic := minpoly.monic pb.isIntegral_gen
  set r := (g * X ^ (j : ℕ)) %ₘ μ with hr
  have hev : aeval pb.gen g * pb.gen ^ (j : ℕ) = aeval pb.gen r := by
    have h := modByMonic_add_div (g * X ^ (j : ℕ)) μ
    have h2 := congrArg (aeval pb.gen) h
    rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero, map_mul, map_pow, aeval_X] at h2
    exact h2.symm
  have hdeg : r.natDegree < pb.dim := by
    rw [← PowerBasis.natDegree_minpoly]
    by_cases h0 : r = 0
    · rw [h0, natDegree_zero]; exact Polynomial.natDegree_pos_iff_degree_pos.mpr
        (minpoly.degree_pos pb.isIntegral_gen)
    · exact natDegree_modByMonic_lt _ hμ (minpoly.ne_one K pb.gen)
  have hsum : aeval pb.gen r = ∑ k : Fin pb.dim, r.coeff k • pb.basis k := by
    rw [aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range (fun k ↦ r.coeff k • pb.gen ^ k)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerBasis.coe_basis]
  rw [hev, hsum, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ j]
  simp

end PB

/-! ### The computable trace -/

/-- `Xʲ g` as a list. -/
def xshift (j : ℕ) (g : CPoly ℚ) : CPoly ℚ := List.replicate j 0 ++ g

lemma toPoly_xshift (j : ℕ) (g : CPoly ℚ) : toPoly (xshift j g) = toPoly g * X ^ j := by
  induction j with
  | zero => simp [xshift]
  | succ j ih =>
    rw [xshift, List.replicate_succ, List.cons_append, toPoly_cons, ← xshift, ih]
    simp [pow_succ]
    ring

/-- **The trace of `g(α)`, `U(α) = 0`**, `U` irreducible (computable): `∑ⱼ [Xʲ](Xʲ g mod U)`. -/
def trC (U g : CPoly ℚ) : ℚ :=
  ∑ j ∈ Finset.range (U.length - 1), (divMod (xshift j g) U).2.getD j 0

/-- **`trC` is the sum of `ℚ[X]`'s remainders** by the monic `U / lc U`. -/
theorem trC_eq (U g : CPoly ℚ) (hlc : U.getD (U.length - 1) 0 ≠ 0) :
    trC U g = ∑ j ∈ Finset.range (toPoly U).natDegree,
      ((toPoly g * X ^ j) %ₘ (Polynomial.C (toPoly U).leadingCoeff⁻¹ * toPoly U)).coeff j := by
  have hdeg : (toPoly U).natDegree = U.length - 1 := natDegree_of_last hlc
  have hU0 : toPoly U ≠ 0 := fun h0 ↦ by
    apply hlc
    rw [← coeff_toPoly, h0, coeff_zero]
  have hlc0 : (toPoly U).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hU0
  set μ := Polynomial.C (toPoly U).leadingCoeff⁻¹ * toPoly U with hμ
  have hμm : μ.Monic := by
    rw [hμ, Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc0]
  have hUμ : toPoly U = Polynomial.C (toPoly U).leadingCoeff * μ := by
    rw [hμ, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc0, Polynomial.C_1, one_mul]
  have hdμ : μ.degree = (toPoly U).degree := by
    rw [hμ, degree_C_mul (inv_ne_zero hlc0)]
  rw [trC, hdeg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← coeff_toPoly]
  refine congrArg (fun P ↦ Polynomial.coeff P j) ?_
  have hs := divMod_spec (xshift j g) U
  have hd := divMod_degree_lt (xshift j g) U hU0
  rw [toPoly_xshift] at hs
  refine ((div_modByMonic_unique (toPoly (divMod (xshift j g) U).1 *
    Polynomial.C (toPoly U).leadingCoeff) _ hμm ⟨?_, ?_⟩).2).symm
  · linear_combination -hs - toPoly (divMod (xshift j g) U).1 * hUμ
  · rw [hdμ]; exact hd

/-! ### The functional -/

section Functional

variable {F : Type*} [Field F] [CharZero F]

/-- **The trace functional**: for poles `aᵢ` (roots of monic irreducible `Uᵢ`) and `γ`,
`γ² = q₀ ≠ 0`, a `ℚ`-linear `ℓ` on `F` with `ℓ(γ g(aᵢ)) = Tr_{ℚ(aᵢ)/ℚ}(g(aᵢ))/deg Uᵢ` for every
`g ∈ ℚ[X]`, the trace written in the power basis. -/
theorem exists_trace_functional {m : ℕ} (a : Fin m → F) (U : Fin m → ℚ[X])
    (hU : ∀ i, Irreducible (U i)) (hUm : ∀ i, (U i).Monic) (haU : ∀ i, aeval (a i) (U i) = 0)
    (γ : F) (q0 : ℚ) (hγ : γ * γ = (q0 : F)) (hγ0 : γ ≠ 0) :
    ∃ ℓ : F →ₗ[ℚ] ℚ, ∀ i (g : ℚ[X]), ℓ (γ * aeval (a i) g) =
      (∑ j ∈ Finset.range (U i).natDegree, ((g * X ^ j) %ₘ U i).coeff j) / (U i).natDegree := by
  classical
  have hai : ∀ i, IsIntegral ℚ (a i) := fun i ↦ ⟨U i, hUm i, by rw [← aeval_def]; exact haU i⟩
  have hγi : IsIntegral ℚ γ := by
    refine ⟨X ^ 2 - Polynomial.C q0, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [← aeval_def, map_sub, map_pow, aeval_X, aeval_C, sq, hγ, eq_ratCast, sub_self]
  set T : Set F := insert γ (Set.range a) with hT
  set K2 := adjoin ℚ T with hK2
  have : FiniteDimensional ℚ K2 := finiteDimensional_adjoin (by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hγi
    · exact hai i)
  have hγK : γ ∈ K2 := subset_adjoin _ _ (Set.mem_insert _ _)
  have haK : ∀ i, a i ∈ K2 := fun i ↦ subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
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
  refine ⟨Λ, fun i g ↦ ?_⟩
  set a' : K2 := ⟨a i, haK i⟩ with ha'
  have hval : ((aeval a' g : K2) : F) = aeval (a i) g := by
    show K2.val (aeval a' g) = _
    rw [← aeval_algHom_apply]; rfl
  have hmem : γ * aeval (a i) g = ((γ' * aeval a' g : K2) : F) := by
    rw [IntermediateField.coe_mul, hval]
  rw [hmem, hΛv, hℓK, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    ← mul_assoc, inv_mul_cancel₀ hγ'0, one_mul, smul_eq_mul]
  -- the trace through `ℚ⟮a'⟯`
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

end Functional

end Sup
