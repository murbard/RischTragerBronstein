import RischTragerBronstein.Elementary.ConstDescent
import RischTragerBronstein.Elementary.CommonExt
import RischTragerBronstein.Elementary.Algebraic

/-!
# Elementary integrals over a quadratic radical extension split

Let `F ⊆ K` be differential fields of characteristic zero, `K = F(y)` with `y² = a ∈ F`,
`y ∉ F`. The conjugation `u + v y ↦ u − v y` is a differential automorphism of `K`
(`quadConj`, `quadConj_deriv`), so `∫ f` is elementary iff `∫ σ(f)` is
(`hasElementaryIntegral_quadConj_iff`, by `hasElementaryIntegral_map_iff`). Hence

**`hasElementaryIntegral_quadratic_split`**: for `u, v ∈ F`,
`∫ (u + v y)` is elementary over `K` iff `∫ u` is elementary over `F` and `∫ v y` is elementary
over `K`.

This is what reduces several independent square roots to one radical at a time.
-/

open Polynomial

namespace Differential

universe u

variable {F K : Type u} [Field F] [Field K] [Differential F] [Differential K] [Algebra F K]
  [DifferentialAlgebra F K] [CharZero F] [CharZero K]

section

variable (y : K)

/-- The decomposition `u + v y` is unique when `y ∉ F`. -/
lemma quad_unique (hny : y ∉ Set.range (algebraMap F K)) {u v u' v' : F}
    (h : algebraMap F K u + algebraMap F K v * y = algebraMap F K u' + algebraMap F K v' * y) :
    u = u' ∧ v = v' := by
  have hv : v = v' := by
    by_contra hne
    have hne' : algebraMap F K (v - v') ≠ 0 :=
      (map_ne_zero (algebraMap F K)).mpr (sub_ne_zero.mpr hne)
    apply hny
    refine ⟨(u' - u) / (v - v'), ?_⟩
    rw [map_div₀, div_eq_iff hne', map_sub, map_sub]
    linear_combination -h
  subst hv
  refine ⟨?_, rfl⟩
  apply (algebraMap F K).injective
  linear_combination h

omit [Differential F] [Differential K] [DifferentialAlgebra F K] [CharZero F] [CharZero K] in
/-- **Every element of `F(y)`, `y² ∈ F`, is `u + v y`.** -/
theorem quad_decomp_mem {a : F} (hy : y ^ 2 = algebraMap F K a)
    (hny : y ∉ Set.range (algebraMap F K)) {z : K}
    (hz : z ∈ Subfield.closure (Set.range (algebraMap F K) ∪ {y})) :
    ∃ u v : F, z = algebraMap F K u + algebraMap F K v * y := by
  refine Subfield.closure_induction
    (p := fun z _ ↦ ∃ u v : F, z = algebraMap F K u + algebraMap F K v * y)
    ?_ ?_ ?_ ?_ ?_ ?_ hz
  · rintro w (⟨u, rfl⟩ | hw)
    · exact ⟨u, 0, by simp⟩
    · rw [Set.mem_singleton_iff.mp hw]
      exact ⟨0, 1, by simp⟩
  · exact ⟨1, 0, by simp⟩
  · rintro _ _ _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
    exact ⟨u₁ + u₂, v₁ + v₂, by simp only [map_add]; ring⟩
  · rintro _ _ ⟨u, v, rfl⟩
    exact ⟨-u, -v, by simp only [map_neg]; ring⟩
  · rintro _ _ ⟨u, v, rfl⟩
    by_cases hd : u ^ 2 - v ^ 2 * a = 0
    · by_cases hv : v = 0
      · subst hv
        have hu : u = 0 := by simpa using hd
        subst hu
        exact ⟨0, 0, by simp⟩
      · exfalso
        have hvK : algebraMap F K v ≠ 0 := (_root_.map_ne_zero _).mpr hv
        have h1 := congrArg (algebraMap F K) hd
        simp only [map_sub, map_pow, map_mul, map_zero] at h1
        have h2 : (algebraMap F K v * y - algebraMap F K u) *
            (algebraMap F K v * y + algebraMap F K u) = 0 := by
          linear_combination algebraMap F K v ^ 2 * hy - h1
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact hny ⟨u / v, by
            rw [map_div₀, div_eq_iff hvK]; linear_combination -h3⟩
        · exact hny ⟨-u / v, by
            rw [map_div₀, map_neg, div_eq_iff hvK]; linear_combination -h3⟩
    · refine ⟨u / (u ^ 2 - v ^ 2 * a), -v / (u ^ 2 - v ^ 2 * a), ?_⟩
      have hdK : algebraMap F K (u ^ 2 - v ^ 2 * a) ≠ 0 := (_root_.map_ne_zero _).mpr hd
      refine inv_eq_of_mul_eq_one_right ?_
      rw [map_div₀, map_div₀, map_neg]
      field_simp
      simp only [map_sub, map_pow, map_mul]
      linear_combination -(algebraMap F K v ^ 2) * hy
  · rintro _ _ _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
    refine ⟨u₁ * u₂ + v₁ * v₂ * a, u₁ * v₂ + u₂ * v₁, ?_⟩
    simp only [map_add, map_mul]
    linear_combination algebraMap F K v₁ * algebraMap F K v₂ * hy

omit [Differential F] [Differential K] [DifferentialAlgebra F K] [CharZero F] [CharZero K] in
/-- The same, when `y` generates `K` over `F`. -/
theorem quad_decomp {a : F} (hy : y ^ 2 = algebraMap F K a)
    (hny : y ∉ Set.range (algebraMap F K))
    (hcl : ∀ z : K, z ∈ Subfield.closure (Set.range (algebraMap F K) ∪ {y})) (z : K) :
    ∃ u v : F, z = algebraMap F K u + algebraMap F K v * y :=
  quad_decomp_mem y hy hny (hcl z)

variable (hgen : ∀ z : K, ∃ u v : F, z = algebraMap F K u + algebraMap F K v * y)

/-- The conjugate `u − v y` of `u + v y`. -/
noncomputable def quadConjFun (z : K) : K :=
  algebraMap F K (Classical.choose (hgen z)) -
    algebraMap F K (Classical.choose (Classical.choose_spec (hgen z))) * y

lemma quadConjFun_apply (hny : y ∉ Set.range (algebraMap F K)) (u v : F) :
    quadConjFun y hgen (algebraMap F K u + algebraMap F K v * y) =
      algebraMap F K u - algebraMap F K v * y := by
  have h := Classical.choose_spec (Classical.choose_spec
    (hgen (algebraMap F K u + algebraMap F K v * y)))
  obtain ⟨h1, h2⟩ := quad_unique y hny h
  have h1' := congrArg (algebraMap F K) h1
  have h2' := congrArg (algebraMap F K) h2
  unfold quadConjFun
  linear_combination -h1' + y * h2'

variable {a : F}

/-- **The conjugation of a quadratic radical extension**, a ring morphism. -/
noncomputable def quadConj (hy : y ^ 2 = algebraMap F K a)
    (hny : y ∉ Set.range (algebraMap F K)) : K →+* K where
  toFun := quadConjFun y hgen
  map_one' := by
    have h := quadConjFun_apply y hgen hny 1 0
    simpa using h
  map_zero' := by
    have h := quadConjFun_apply y hgen hny 0 0
    simpa using h
  map_add' z₁ z₂ := by
    obtain ⟨u₁, v₁, rfl⟩ := hgen z₁
    obtain ⟨u₂, v₂, rfl⟩ := hgen z₂
    have e : algebraMap F K u₁ + algebraMap F K v₁ * y +
        (algebraMap F K u₂ + algebraMap F K v₂ * y) =
        algebraMap F K (u₁ + u₂) + algebraMap F K (v₁ + v₂) * y := by
      simp only [map_add]; ring
    rw [e, quadConjFun_apply y hgen hny, quadConjFun_apply y hgen hny,
      quadConjFun_apply y hgen hny]
    simp only [map_add]; ring
  map_mul' z₁ z₂ := by
    obtain ⟨u₁, v₁, rfl⟩ := hgen z₁
    obtain ⟨u₂, v₂, rfl⟩ := hgen z₂
    have e : (algebraMap F K u₁ + algebraMap F K v₁ * y) *
        (algebraMap F K u₂ + algebraMap F K v₂ * y) =
        algebraMap F K (u₁ * u₂ + v₁ * v₂ * a) + algebraMap F K (u₁ * v₂ + u₂ * v₁) * y := by
      simp only [map_add, map_mul]
      linear_combination algebraMap F K v₁ * algebraMap F K v₂ * hy
    rw [e, quadConjFun_apply y hgen hny, quadConjFun_apply y hgen hny,
      quadConjFun_apply y hgen hny]
    simp only [map_add, map_mul]
    linear_combination -(algebraMap F K v₁ * algebraMap F K v₂) * hy

lemma quadConj_apply (hy : y ^ 2 = algebraMap F K a) (hny : y ∉ Set.range (algebraMap F K))
    (u v : F) :
    quadConj y hgen hy hny (algebraMap F K u + algebraMap F K v * y) =
      algebraMap F K u - algebraMap F K v * y :=
  quadConjFun_apply y hgen hny u v

/-- The conjugation is an involution. -/
lemma quadConj_quadConj (hy : y ^ 2 = algebraMap F K a) (hny : y ∉ Set.range (algebraMap F K))
    (z : K) : quadConj y hgen hy hny (quadConj y hgen hy hny z) = z := by
  obtain ⟨u, v, rfl⟩ := hgen z
  rw [quadConj_apply]
  have e : algebraMap F K u - algebraMap F K v * y =
      algebraMap F K u + algebraMap F K (-v) * y := by rw [map_neg]; ring
  rw [e, quadConj_apply, map_neg]
  ring

/-- `y′ = (a′/(2a)) y`. -/
lemma quad_deriv_y (hy : y ^ 2 = algebraMap F K a) (hny : y ∉ Set.range (algebraMap F K)) :
    y′ = algebraMap F K (a′ / (2 * a)) * y := by
  have hy0 : y ≠ 0 := fun h0 ↦ hny ⟨0, by rw [h0, map_zero]⟩
  have ha0 : algebraMap F K a ≠ 0 := by rw [← hy]; exact pow_ne_zero 2 hy0
  have h1 : (y ^ 2)′ = (algebraMap F K a)′ := by rw [hy]
  rw [Derivation.leibniz_pow, deriv_algebraMap] at h1
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h1
  rw [map_div₀, map_mul, map_ofNat]
  field_simp
  linear_combination y * h1 - 2 * y′ * hy

/-- **The conjugation commutes with the derivation.** -/
theorem quadConj_deriv (hy : y ^ 2 = algebraMap F K a) (hny : y ∉ Set.range (algebraMap F K))
    (z : K) : (quadConj y hgen hy hny z)′ = quadConj y hgen hy hny z′ := by
  obtain ⟨u, v, rfl⟩ := hgen z
  have hy' := quad_deriv_y y hy hny
  have e : (algebraMap F K u + algebraMap F K v * y)′ =
      algebraMap F K u′ + algebraMap F K (v′ + v * (a′ / (2 * a))) * y := by
    rw [map_add, Derivation.leibniz, deriv_algebraMap, deriv_algebraMap, hy']
    simp only [smul_eq_mul, map_add, map_mul]
    ring
  rw [e, quadConj_apply, quadConj_apply, map_sub, Derivation.leibniz, deriv_algebraMap,
    deriv_algebraMap, hy']
  simp only [smul_eq_mul, map_add, map_mul]
  ring

/-- **`∫ σ(f)` is elementary iff `∫ f` is.** -/
theorem hasElementaryIntegral_quadConj_iff (hy : y ^ 2 = algebraMap F K a)
    (hny : y ∉ Set.range (algebraMap F K)) (f : K) :
    HasElementaryIntegral (quadConj y hgen hy hny f) ↔ HasElementaryIntegral f :=
  hasElementaryIntegral_map_iff (quadConj y hgen hy hny) (quadConj_deriv y hgen hy hny)
    (fun z ↦ Subfield.subset_closure (Or.inl
      ⟨quadConj y hgen hy hny z, quadConj_quadConj y hgen hy hny z⟩)) f

include hgen in
/-- `K` is finite over `F`. -/
lemma quad_finite : Module.Finite F K := by
  let φ : (F × F) →ₗ[F] K :=
    LinearMap.coprod (Algebra.linearMap F K) (LinearMap.toSpanSingleton F K y)
  refine Module.Finite.of_surjective φ fun z ↦ ?_
  obtain ⟨u, v, rfl⟩ := hgen z
  refine ⟨(u, v), ?_⟩
  simp [φ, Algebra.smul_def]

include hgen in
/-- **Elementary integrals split over a quadratic radical extension.** -/
theorem hasElementaryIntegral_quadratic_split (hy : y ^ 2 = algebraMap F K a)
    (hny : y ∉ Set.range (algebraMap F K)) (u v : F) :
    HasElementaryIntegral (algebraMap F K u + algebraMap F K v * y) ↔
      HasElementaryIntegral u ∧ HasElementaryIntegral (algebraMap F K v * y) := by
  haveI : Module.Finite F K := quad_finite y hgen
  have hF : HasElementaryIntegral (algebraMap F K u) ↔ HasElementaryIntegral u :=
    hasElementaryIntegral_elementary_iff isElementaryExtension_of_finiteDimensional u
  constructor
  · intro h
    have hc := (hasElementaryIntegral_quadConj_iff y hgen hy hny _).mpr h
    rw [quadConj_apply] at hc
    have h2 : (2 : K)′ = 0 := by
      have h1 := Derivation.map_natCast (Differential.deriv : Derivation ℤ K K) 2
      simpa using h1
    have hinv : ((2 : K)⁻¹)′ = 0 := by
      have h3 : ((2 : K) * (2 : K)⁻¹)′ = 0 := by
        rw [mul_inv_cancel₀ (two_ne_zero)]; simp
      rw [Derivation.leibniz, h2, smul_zero, add_zero, smul_eq_mul] at h3
      exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
    have hu : HasElementaryIntegral (algebraMap F K u) := by
      have := (h.add hc).const_mul (2 : K)⁻¹ hinv
      have e : (2 : K)⁻¹ * (algebraMap F K u + algebraMap F K v * y +
          (algebraMap F K u - algebraMap F K v * y)) = algebraMap F K u := by
        field_simp; ring
      rwa [e] at this
    refine ⟨hF.mp hu, ?_⟩
    have := h.sub hu
    rwa [add_sub_cancel_left] at this
  · rintro ⟨hu, hv⟩
    exact (hF.mpr hu).add hv

end

end Differential
