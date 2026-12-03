import RischTragerBronstein.Mixed.AsinTPCore
import RischTragerBronstein.Liouville.StepResidueTest
import RischTragerBronstein.Algebraic.HypDecide

/-!
# The arctangent of a sum of three primitives: the residue criterion

`f = g/(B² + c)` with `B = k₁ t₁ + k₂ t₂ + k₃ t₃` a combination of three primitives over a base
field `F` (`tᵢ′ = ηᵢ ∈ F`, `k₃ ≠ 0`), `g ∈ F`, `c ≠ 0` rational (#1486 of the arcsine cluster:
`(B′ + 1/((x − 1)² + 1) − 1/((x − 3)² + 1))/(B² + 1)`, `B = log x + asin(x/2) − atan(x − 1)`).

* **The residue at `B² + c`** (`top_residue`, generic in `F`): the tower `F ⊂ F(t₁) ⊂ F(t₁)(t₂) ⊂
  F(t₁)(t₂)(B)` (`t₁`, `t₂`, `B` transcendental by limited integration: `η₁ ∉ D(F)`,
  `η₂ ∉ D(F) + C η₁`, `η_B ∉ D(F) + C η₁ + C η₂`), and the residue test at the top
  (`residueTest_step_primitive`): the residue polynomial of `g/(B² + c)` is `ρ X`, `ρ = −g/(2c η_B)`,
  and `X² + c ∣ T(ρ X, X² + c) = 2ρ′ X²` forces `ρ′ = 0`. So a Liouville form of `f` in the tower
  forces `g/η_B` to be a constant.
* **Over `C(w)`** (`s3_not_elem`): `F = C(w)` with `w′ = 1`, `ηᵢ = Nᵢ/L` (`L` squarefree, `Nᵢ` of
  smaller degree, polynomials over `ℚ`). A relation `∑ aᵢ ηᵢ = d′` (`d ∈ C(w)`, `aᵢ` constants) is a
  proper fraction with squarefree denominator that is a derivative, so `∑ aᵢ Nᵢ = 0`
  (`eq_zero_of_deriv_eq_proper_fraction`); a nonzero `3 × 3` minor of the coefficients of the `Nᵢ`
  (`det3`) makes the three limited-integration statements hold. `g = g_n/g_d`, `η_B = M/L`
  (`M = ∑ kᵢ Nᵢ`); `g/η_B` constant would make `g_n L` and `g_d M` proportional, refuted by two
  coefficients (`P_i Q_j ≠ P_j Q_i`). Hence `∫ f` is not elementary.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni.S3C

/-! ### The residue at the top of a tower of three primitives -/

section Top

variable {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  [Differential F] [Differential K] [DifferentialAlgebra F K]

/-- `X² + c` (`c ≠ 0`) is squarefree. -/
lemma sq_add_C_squarefree {R : Type*} [Field R] [CharZero R] (c : R) (hc : c ≠ 0) :
    Squarefree (X ^ 2 + C c : R[X]) := by
  refine Polynomial.Separable.squarefree ?_
  rw [Polynomial.separable_def, derivative_add, derivative_C, add_zero, derivative_X_pow]
  refine ⟨C c⁻¹, -C (c⁻¹ / 2) * X, ?_⟩
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  simp only [Nat.cast_ofNat, map_div₀]
  have : (C c⁻¹ : R[X]) * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  have e1 : C (c⁻¹ / 2) * C (2 : R) = (C c⁻¹ : R[X]) := by
    rw [← C_mul, div_mul_cancel₀ _ h2]
  calc C c⁻¹ * (X ^ 2 + C c) + -C (c⁻¹ / 2) * X * (C 2 * X ^ (2 - 1))
      = C c⁻¹ * (X ^ 2 + C c) - (C (c⁻¹ / 2) * C (2 : R)) * X ^ 2 := by ring
    _ = 1 := by rw [e1, ← this]; ring

/-- `X² + c` (`c ≠ 0`) divides `C a · X²` only for `a = 0`. -/
lemma eq_zero_of_dvd_X_sq {R : Type*} [Field R] (c a : R) (hc : c ≠ 0)
    (h : (X ^ 2 + C c : R[X]) ∣ C a * X ^ 2) : a = 0 := by
  by_contra ha
  have h1 : (X ^ 2 + C c : R[X]) ∣ C a * (X ^ 2 + C c) := dvd_mul_left _ _
  have h2 : (X ^ 2 + C c : R[X]) ∣ C (a * c) := by
    have := dvd_sub h1 h
    rwa [show C a * (X ^ 2 + C c) - C a * X ^ 2 = C (a * c) by rw [C_mul]; ring] at this
  have hu : IsUnit (C (a * c) : R[X]) := isUnit_C.mpr (Ne.isUnit (mul_ne_zero ha hc))
  have hu2 := isUnit_of_dvd_unit h2 hu
  have hdeg := natDegree_eq_zero_of_isUnit hu2
  have : (X ^ 2 + C c : R[X]).natDegree = 2 := by
    rw [natDegree_add_C, natDegree_X_pow]
  omega

/-- **The residue at `B² + c`**: in the tower `F ⊂ F(t₁) ⊂ F(t₁)(t₂) ⊂ F(t₁)(t₂)(B)` of
primitives with the three limited-integration statements, a Liouville form of `g/(B² + c)` in the
tower forces `(g/η_B)′ = 0`. -/
theorem top_residue (hcK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap F K))
    (t1 t2 B : K) (η1 η2 ηB : F) (h1 : t1′ = algebraMap F K η1) (h2 : t2′ = algebraMap F K η2)
    (hB : B′ = algebraMap F K ηB)
    (hT1 : ∀ d : F, d′ ≠ η1) (hT2 : ∀ c d : F, c′ = 0 → η2 ≠ c * η1 + d′)
    (hT3 : ∀ c1 c2 d : F, c1′ = 0 → c2′ = 0 → ηB ≠ c1 * η1 + c2 * η2 + d′)
    (g : F) (c : ℚ) (hc : c ≠ 0) (hηB : ηB ≠ 0)
    {ι : Type*} (s : Finset ι) (cc : ι → K) (u : ι → K) (v : K)
    (hd : ∀ i ∈ s, (cc i)′ = 0 ∧ u i ∈ ((F⟮t1⟯)⟮t2⟯)⟮B⟯ ∧ u i ≠ 0)
    (hv : v ∈ ((F⟮t1⟯)⟮t2⟯)⟮B⟯)
    (heq : algebraMap F K g / (B * B + c) = ∑ i ∈ s, cc i * logDeriv (u i) + v′) :
    (g / ηB)′ = 0 := by
  classical
  have hinjF : Function.Injective (algebraMap F K) := (algebraMap F K).injective
  have hcF : ∀ z : K, z′ = 0 → ∃ f : F, f′ = 0 ∧ algebraMap F K f = z := fun z hz ↦ by
    obtain ⟨f, rfl⟩ := hcK z hz
    refine ⟨f, hinjF ?_, rfl⟩
    rw [← deriv_algebraMap, hz, map_zero]
  -- `F(t₁)`
  have htr1 : Transcendental F t1 := transcendental_primitive η1 h1 hT1
  have hw1 : t1′ = aeval t1 (C η1 : F[X]) := by rw [aeval_C, h1]
  let _ : Differential F⟮t1⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t1 (C η1) hw1)
  have hDA1 : DifferentialAlgebra F⟮t1⟯ K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple t1 (C η1) hw1)
  have hchar1 : CharZero F⟮t1⟯ :=
    charZero_of_injective_algebraMap (algebraMap F F⟮t1⟯).injective
  have hconst1 : ∀ z ∈ F⟮t1⟯, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z _ hz ↦ hcK z hz
  -- `F(t₁)(t₂)`
  set η2' : F⟮t1⟯ := algebraMap F F⟮t1⟯ η2 with hη2'
  have h2' : t2′ = algebraMap F⟮t1⟯ K η2' := h2
  have htr2 : Transcendental F⟮t1⟯ t2 :=
    transcendental_second_primitive t1 t2 htr1 η1 η2 h1 h2 hconst1 hT2 fun _ ↦ rfl
  have hw2 : t2′ = aeval t2 (C η2' : F⟮t1⟯[X]) := by rw [aeval_C, h2']
  let _ : Differential (F⟮t1⟯)⟮t2⟯ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple t2 (C η2') hw2)
  have hDA2 : DifferentialAlgebra (F⟮t1⟯)⟮t2⟯ K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple t2 (C η2') hw2)
  have hchar2 : CharZero (F⟮t1⟯)⟮t2⟯ :=
    charZero_of_injective_algebraMap (algebraMap F⟮t1⟯ (F⟮t1⟯)⟮t2⟯).injective
  have hconst2 : ∀ z ∈ (F⟮t1⟯)⟮t2⟯, z′ = 0 → z ∈ Set.range (algebraMap F⟮t1⟯ K) := fun z _ hz ↦ by
    obtain ⟨f, rfl⟩ := hcK z hz
    exact ⟨algebraMap F F⟮t1⟯ f, rfl⟩
  -- the elements of `F` in `F(t₁)(t₂)`
  let ι2 : F →+* (F⟮t1⟯)⟮t2⟯ := (algebraMap F⟮t1⟯ (F⟮t1⟯)⟮t2⟯).comp (algebraMap F F⟮t1⟯)
  have hι2 : ∀ f : F, ((ι2 f : (F⟮t1⟯)⟮t2⟯) : K) = algebraMap F K f := fun _ ↦ rfl
  have hι2d : ∀ f : F, (ι2 f)′ = ι2 f′ := fun f ↦ by
    apply Subtype.ext
    change ((ι2 f : (F⟮t1⟯)⟮t2⟯) : K)′ = _
    rw [hι2, hι2, deriv_algebraMap]
  have hι2inj : Function.Injective ι2 := fun a b h ↦ hinjF (by rw [← hι2, ← hι2, h])
  set ηB2 : (F⟮t1⟯)⟮t2⟯ := ι2 ηB with hηB2
  have hB2 : B′ = algebraMap (F⟮t1⟯)⟮t2⟯ K ηB2 := hB
  -- `B` is transcendental over `F(t₁)(t₂)`: a derivative there of `η_B` would give a
  -- limited integral over `F`
  have htrB : Transcendental (F⟮t1⟯)⟮t2⟯ B := by
    refine transcendental_primitive ηB2 hB2 fun b hb ↦ ?_
    have hbK : ((b : (F⟮t1⟯)⟮t2⟯) : K)′ = algebraMap F K ηB := by
      rw [← hι2]
      exact congrArg Subtype.val hb
    obtain ⟨_e, c0, d, -, hc0, hrel⟩ := liouville_step_primitive (F := F⟮t1⟯) t2 htr2 η2' h2'
      hconst2 (∅ : Finset ι) (fun _ ↦ 0) (fun _ ↦ 1) (by simp) (b : K) b.2
      (algebraMap F F⟮t1⟯ ηB) (by rw [Finset.sum_empty, zero_add, hbK]; rfl)
    rw [Finset.sum_empty, zero_add] at hrel
    obtain ⟨f0, hf0, hf0K⟩ := hcF (c0 : K) (congrArg Subtype.val hc0)
    have hdK : ((d : F⟮t1⟯) : K)′ = algebraMap F K (ηB - f0 * η2) := by
      have := congrArg (fun z : F⟮t1⟯ ↦ (z : K)) hrel
      simp only [IntermediateField.coe_add, IntermediateField.coe_mul] at this
      rw [map_sub, map_mul, hf0K]
      change algebraMap F K ηB = (c0 : K) * algebraMap F K η2 + ((d′ : F⟮t1⟯) : K) at this
      have e : ((d′ : F⟮t1⟯) : K) = ((d : F⟮t1⟯) : K)′ := rfl
      rw [e] at this
      linear_combination -this
    obtain ⟨_e', c1, d0, -, hc1, hrel'⟩ := liouville_step_primitive (F := F) t1 htr1 η1 h1
      hconst1 (∅ : Finset ι) (fun _ ↦ 0) (fun _ ↦ 1) (by simp) (d : K) d.2 (ηB - f0 * η2)
      (by rw [Finset.sum_empty, zero_add, hdK])
    rw [Finset.sum_empty, zero_add] at hrel'
    exact hT3 c1 f0 d0 hc1 hf0 (by linear_combination hrel')
  -- the constants of the Liouville form, in `F(t₁)(t₂)`
  have hex : ∀ i, ∃ f : (F⟮t1⟯)⟮t2⟯, i ∈ s → algebraMap (F⟮t1⟯)⟮t2⟯ K f = cc i ∧ f′ = 0 :=
    fun i ↦ by
      by_cases hi : i ∈ s
      · obtain ⟨f, hf, hfK⟩ := hcF (cc i) (hd i hi).1
        refine ⟨ι2 f, fun _ ↦ ⟨hfK, ?_⟩⟩
        rw [hι2d, hf, map_zero]
      · exact ⟨0, fun h ↦ absurd h hi⟩
  choose cF hcF2 using hex
  have hconst3 : ∀ z ∈ ((F⟮t1⟯)⟮t2⟯)⟮B⟯, z′ = 0 →
      z ∈ Set.range (algebraMap (F⟮t1⟯)⟮t2⟯ K) := fun z _ hz ↦ by
    obtain ⟨f, rfl⟩ := hcK z hz
    exact ⟨ι2 f, rfl⟩
  -- the residue test
  set g2 : (F⟮t1⟯)⟮t2⟯ := ι2 g with hg2
  set c2 : (F⟮t1⟯)⟮t2⟯ := (c : (F⟮t1⟯)⟮t2⟯) with hc2
  have hc20 : c2 ≠ 0 := by rw [hc2]; exact_mod_cast hc
  have hηB20 : ηB2 ≠ 0 := fun h0 ↦ hηB (hι2inj (by rw [← hηB2, h0, map_zero]))
  have hc2d : c2′ = 0 := by
    rw [hc2]
    exact Differential.deriv_ratCast_L c
  set ρ : (F⟮t1⟯)⟮t2⟯ := -g2 / (2 * c2 * ηB2) with hρ
  have hmapsd : mapCoeffs (X ^ 2 + C c2 : ((F⟮t1⟯)⟮t2⟯)[X]) = 0 := by
    rw [map_add, mapCoeffs_C, hc2d, map_zero, add_zero, pow_two, Derivation.leibniz, mapCoeffs_X,
      smul_zero, add_zero]
  have hdsd : derivative (X ^ 2 + C c2 : ((F⟮t1⟯)⟮t2⟯)[X]) = C 2 * X := by
    rw [derivative_add, derivative_C, add_zero, derivative_X_pow]
    simp
  have hdvd := residueTest_step_primitive (F := (F⟮t1⟯)⟮t2⟯) (E := K) B htrB ηB2 hB2 hconst3 s cF u
    (fun i hi ↦ ⟨(hd i hi).2.1, (hd i hi).2.2⟩) (fun i hi ↦ (hcF2 i hi).2) v hv (C g2)
    (X ^ 2 + C c2) (C ρ * X) (sq_add_C_squarefree c2 hc20) (by
      rw [hmapsd, zero_add, hdsd]
      refine ⟨-C (g2 / c2), ?_⟩
      have e1 : ρ * (ηB2 * 2) = -(g2 / c2) := by
        rw [hρ]
        field_simp
      have e2 : C ρ * X * (C ηB2 * (C 2 * X)) - C g2 =
          C (ρ * (ηB2 * 2)) * X ^ 2 - C g2 := by
        simp only [C_mul]
        ring
      rw [e2, e1]
      have e3 : C g2 = C (g2 / c2) * C c2 := by rw [← C_mul, div_mul_cancel₀ _ hc20]
      rw [e3, C_neg]
      ring) (by
      rw [aeval_C, map_add, map_pow, aeval_X, aeval_C]
      have e1 : algebraMap (F⟮t1⟯)⟮t2⟯ K g2 = algebraMap F K g := rfl
      have e2 : algebraMap (F⟮t1⟯)⟮t2⟯ K c2 = (c : K) := by simp [hc2]
      rw [e1, e2, pow_two, heq]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(hcF2 i hi).1])
  -- `T(ρ X, X² + c) = 2 ρ′ X²`
  have hT : residueTest (C ρ * X) (X ^ 2 + C c2) = C (2 * ρ′) * X ^ 2 := by
    unfold residueTest
    rw [hmapsd, mul_zero, sub_zero, hdsd, Derivation.leibniz, mapCoeffs_C, mapCoeffs_X, smul_zero,
      zero_add, smul_eq_mul]
    simp only [C_mul]
    ring
  rw [hT] at hdvd
  have hρ0 : 2 * ρ′ = 0 := eq_zero_of_dvd_X_sq c2 _ hc20 hdvd
  have hρ1 : ρ′ = 0 := by
    rcases mul_eq_zero.mp hρ0 with h | h
    · exact absurd h two_ne_zero
    · exact h
  -- back to `F`
  have hgη : ρ = ι2 ((-1 / (2 * c : F)) * (g / ηB)) := by
    rw [hρ, map_mul, map_div₀, map_div₀, map_neg, map_one, map_mul, map_ofNat, map_ratCast,
      ← hg2, ← hηB2, ← hc2]
    field_simp
  have h3 : (ι2 ((-1 / (2 * c : F)) * (g / ηB)))′ = 0 := by rw [← hgη]; exact hρ1
  rw [hι2d] at h3
  have h4 : ((-1 / (2 * c : F)) * (g / ηB))′ = 0 := hι2inj (by rw [h3, map_zero])
  have hk : (-1 / (2 * c : F))′ = 0 := by
    rw [show (-1 / (2 * c : F)) = ((-1 / (2 * c) : ℚ) : F) by push_cast; ring]
    exact Differential.deriv_ratCast_L _
  rw [Derivation.leibniz, hk, smul_zero, add_zero, smul_eq_mul] at h4
  have hk0 : (-1 / (2 * c : F)) ≠ 0 := by
    have : (c : F) ≠ 0 := by exact_mod_cast hc
    exact div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero this)
  exact (mul_eq_zero.mp h4).resolve_left hk0

end Top

/-! ### Over `C(w)` -/

/-- The `3 × 3` determinant of the coefficients `i₁, i₂, i₃` of `N₁, N₂, N₃`. -/
def det3 (N1 N2 N3 : ℚ[X]) (i1 i2 i3 : ℕ) : ℚ :=
  N1.coeff i1 * (N2.coeff i2 * N3.coeff i3 - N3.coeff i2 * N2.coeff i3) -
  N2.coeff i1 * (N1.coeff i2 * N3.coeff i3 - N3.coeff i2 * N1.coeff i3) +
  N3.coeff i1 * (N1.coeff i2 * N2.coeff i3 - N2.coeff i2 * N1.coeff i3)

section Indep

variable {Cc : Type*} [Field Cc] [CharZero Cc]

/-- **Linear independence from a nonzero minor**: `∑ aᵢ Nᵢ = 0` over `Cc ⊇ ℚ` forces `aᵢ = 0`. -/
lemma indep3 (N1 N2 N3 : ℚ[X]) (i1 i2 i3 : ℕ) (hdet : det3 N1 N2 N3 i1 i2 i3 ≠ 0)
    (a1 a2 a3 : Cc)
    (h : C a1 * N1.map (algebraMap ℚ Cc) + C a2 * N2.map (algebraMap ℚ Cc) +
      C a3 * N3.map (algebraMap ℚ Cc) = 0) :
    a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have hc : ∀ i, a1 * (N1.coeff i : Cc) + a2 * (N2.coeff i : Cc) + a3 * (N3.coeff i : Cc) = 0 :=
    fun i ↦ by
      have := congrArg (fun P ↦ P.coeff i) h
      simpa [coeff_add, coeff_C_mul, coeff_map] using this
  have e1 := hc i1
  have e2 := hc i2
  have e3 := hc i3
  have hD : ((det3 N1 N2 N3 i1 i2 i3 : ℚ) : Cc) ≠ 0 := by exact_mod_cast hdet
  set D : Cc := ((det3 N1 N2 N3 i1 i2 i3 : ℚ) : Cc) with hDdef
  have hDe : D = (N1.coeff i1 : Cc) * ((N2.coeff i2 : Cc) * N3.coeff i3 - N3.coeff i2 * N2.coeff i3) -
      (N2.coeff i1 : Cc) * ((N1.coeff i2 : Cc) * N3.coeff i3 - N3.coeff i2 * N1.coeff i3) +
      (N3.coeff i1 : Cc) * ((N1.coeff i2 : Cc) * N2.coeff i3 - N2.coeff i2 * N1.coeff i3) := by
    rw [hDdef, det3]
    push_cast
    ring
  set n11 : Cc := ((N1.coeff i1 : ℚ) : Cc)
  set n12 : Cc := ((N1.coeff i2 : ℚ) : Cc)
  set n13 : Cc := ((N1.coeff i3 : ℚ) : Cc)
  set n21 : Cc := ((N2.coeff i1 : ℚ) : Cc)
  set n22 : Cc := ((N2.coeff i2 : ℚ) : Cc)
  set n23 : Cc := ((N2.coeff i3 : ℚ) : Cc)
  set n31 : Cc := ((N3.coeff i1 : ℚ) : Cc)
  set n32 : Cc := ((N3.coeff i2 : ℚ) : Cc)
  set n33 : Cc := ((N3.coeff i3 : ℚ) : Cc)
  have k1 : a1 * D = 0 := by
    rw [hDe]
    linear_combination (n22 * n33 - n32 * n23) * e1 - (n21 * n33 - n31 * n23) * e2 +
      (n21 * n32 - n31 * n22) * e3
  have k2 : a2 * D = 0 := by
    rw [hDe]
    linear_combination -(n12 * n33 - n32 * n13) * e1 + (n11 * n33 - n31 * n13) * e2 -
      (n11 * n32 - n31 * n12) * e3
  have k3 : a3 * D = 0 := by
    rw [hDe]
    linear_combination (n12 * n23 - n22 * n13) * e1 - (n11 * n23 - n21 * n13) * e2 +
      (n11 * n22 - n21 * n12) * e3
  exact ⟨(mul_eq_zero.mp k1).resolve_right hD, (mul_eq_zero.mp k2).resolve_right hD,
    (mul_eq_zero.mp k3).resolve_right hD⟩

end Indep

section Lim

variable {Cf L : Type*} [Field Cf] [CharZero Cf] [Field L] [CharZero L] [Algebra Cf L]
  [Differential Cf] [Differential L] [DifferentialAlgebra Cf L]

/-- **The limited-integration certificate over `C(w)`**: `∑ aᵢ Nᵢ/L = d′` with `d ∈ C(w)`,
`L` squarefree, `deg Nᵢ < deg L`, and a nonzero minor of the `Nᵢ`: all `aᵢ = 0`. -/
theorem lim_cert (hC : ∀ c : Cf, c′ = 0) (w : L) (hw : w′ = 1) (Lq N1 N2 N3 : ℚ[X])
    (hL : Squarefree Lq) (h1 : N1.degree < Lq.degree) (h2 : N2.degree < Lq.degree)
    (h3 : N3.degree < Lq.degree) (i1 i2 i3 : ℕ) (hdet : det3 N1 N2 N3 i1 i2 i3 ≠ 0)
    (a1 a2 a3 : Cf) (d : L) (hd : d ∈ Cf⟮w⟯)
    (h : algebraMap Cf L a1 * (aeval w N1 / aeval w Lq) +
      algebraMap Cf L a2 * (aeval w N2 / aeval w Lq) +
      algebraMap Cf L a3 * (aeval w N3 / aeval w Lq) = d′) :
    a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  classical
  have htr : Transcendental Cf w :=
    transcendental_of_deriv_ne_zero hC (by rw [hw]; exact one_ne_zero)
  have hw1 : w′ = aeval w (1 : Cf[X]) := by rw [hw, map_one]
  let _ := algebraAdjoinSimple (F := Cf) w
  let _ : Differential Cf[X] := polynomialOfDeriv 1
  let _ : Differential Cf⟮w⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple w 1 hw1)
  have hFR : IsFractionRing Cf[X] Cf⟮w⟯ := isFractionRing_adjoin_simple w htr
  have hDA : DifferentialAlgebra Cf[X] Cf⟮w⟯ := differentialAlgebra_adjoin_simple w 1 hw1
  have hD : ∀ P : Cf[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hC P
  have hchar : CharZero Cf⟮w⟯ := charZero_of_injective_algebraMap (algebraMap Cf Cf⟮w⟯).injective
  have e1 : ∀ P : Cf[X], ((algebraMap Cf[X] Cf⟮w⟯ P : Cf⟮w⟯) : L) = aeval w P :=
    fun P ↦ algebraMap_adjoinSimple w P
  have hm : ∀ P : ℚ[X], aeval w (P.map (algebraMap ℚ Cf)) = aeval w P := fun P ↦
    aeval_map_algebraMap Cf w P
  set A : Cf[X] := C a1 * N1.map (algebraMap ℚ Cf) + C a2 * N2.map (algebraMap ℚ Cf) +
    C a3 * N3.map (algebraMap ℚ Cf) with hA
  set Lc : Cf[X] := Lq.map (algebraMap ℚ Cf) with hLc
  have hLsq : Squarefree Lc := TPC.map_sq hL
  have hdegA : A.degree < Lc.degree := by
    rw [hLc, degree_map]
    have hb : ∀ (a : Cf) (N : ℚ[X]), N.degree < Lq.degree →
        (C a * N.map (algebraMap ℚ Cf)).degree < Lq.degree := fun a N hN ↦ by
      rcases eq_or_ne a 0 with rfl | ha
      · rw [C_0, zero_mul, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (by rw [Ne, degree_eq_bot]; exact hL.ne_zero)
      · rw [degree_C_mul ha, degree_map]; exact hN
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (hb a1 N1 h1) (hb a2 N2 h2))) (hb a3 N3 h3))
  have hA0 := eq_zero_of_deriv_eq_proper_fraction (K := Cf⟮w⟯) hD A Lc hLsq hdegA ⟨d, hd⟩
    (Subtype.ext (by
      change d′ = ((algebraMap Cf[X] Cf⟮w⟯ A / algebraMap Cf[X] Cf⟮w⟯ Lc : Cf⟮w⟯) : L)
      rw [IntermediateField.coe_div, e1, e1, hA, hLc, map_add, map_add, map_mul, map_mul, map_mul,
        aeval_C, aeval_C, aeval_C, hm, hm, hm, hm, ← h]
      have hLne : aeval w Lq ≠ 0 := by
        rw [← hm]
        intro h0
        exact hLsq.ne_zero (transcendental_iff_injective.mp htr (by rw [h0, map_zero]))
      field_simp))
  exact indep3 N1 N2 N3 i1 i2 i3 hdet a1 a2 a3 hA0

end Lim

section Main

universe u

set_option maxHeartbeats 1600000 in
/-- **`g/(B² + c)` has no elementary integral** over `E = Kc(w, t₁, t₂, t₃)`, `B = ∑ kᵢ tᵢ`,
under the certificates of the module doc. -/
theorem s3_not_elem {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (w t1 t2 t3 : E) (hw : w′ = 1)
    (Lq N1 N2 N3 : ℚ[X]) (hL : Squarefree Lq) (hd1 : N1.degree < Lq.degree)
    (hd2 : N2.degree < Lq.degree) (hd3 : N3.degree < Lq.degree)
    (ht1 : t1′ = aeval w N1 / aeval w Lq) (ht2 : t2′ = aeval w N2 / aeval w Lq)
    (ht3 : t3′ = aeval w N3 / aeval w Lq)
    (i1 i2 i3 : ℕ) (hdet : det3 N1 N2 N3 i1 i2 i3 ≠ 0)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({w, t1, t2, t3} : Set E))
    (k1 k2 k3 : ℚ) (hk3 : k3 ≠ 0) (c : ℚ) (hc : c ≠ 0)
    (gn gd : ℚ[X]) (hgd : gd ≠ 0) (j1 j2 : ℕ)
    (hwit : (gn * Lq).coeff j1 * (gd * (C k1 * N1 + C k2 * N2 + C k3 * N3)).coeff j2 ≠
      (gn * Lq).coeff j2 * (gd * (C k1 * N1 + C k2 * N2 + C k3 * N3)).coeff j1) :
    ¬HasElementaryIntegral ((aeval w gn / aeval w gd) /
      (((k1 : E) * t1 + k2 * t2 + k3 * t3) * ((k1 : E) * t1 + k2 * t2 + k3 * t3) + c)) := by
  classical
  intro hEl
  obtain ⟨K, _, _, _, _, ι, sI, cc, u, v, hd, hv, heq⟩ :=
    (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
  set ψ := algebraMap E K with hψ
  have hcharK : CharZero K := charZero_of_injective_algebraMap ψ.injective
  let Cc := constants K
  let _ : Differential Cc := ⟨0⟩
  have hCc0 : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
  have hDAc : DifferentialAlgebra Cc K := ⟨fun c ↦ c.2⟩
  have hcharC : CharZero Cc := ⟨fun m n h ↦ by
    have := congrArg (fun z : Cc ↦ (z : K)) h
    simpa using this⟩
  have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ by rw [hψ, deriv_algebraMap]
  set wK := ψ w with hwK
  have hwK' : wK′ = 1 := by rw [hwK, hψd, hw, map_one]
  have haevK : ∀ r : ℚ[X], ψ (aeval w r) = aeval wK r := fun r ↦ by
    rw [hwK, hψ, aeval_algebraMap_apply]
  have haevC : ∀ r : ℚ[X], aeval wK (r.map (algebraMap ℚ Cc)) = aeval wK r := fun r ↦ by
    rw [aeval_map_algebraMap]
  have htrw : Transcendental Cc wK :=
    transcendental_of_deriv_ne_zero hCc0 (by rw [hwK']; exact one_ne_zero)
  have hnz : ∀ r : ℚ[X], r ≠ 0 → aeval wK r ≠ 0 := fun r hr h0 ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hr
      (transcendental_iff_injective.mp htrw (by rw [haevC, h0, map_zero]))
  -- the base field `F = C(w)`
  have hw1 : wK′ = aeval wK (1 : Cc[X]) := by rw [hwK', map_one]
  let F0 := Cc⟮wK⟯
  let _ : Differential F0 := differentialOfDerivClosed (derivClosed_adjoin_simple wK 1 hw1)
  have hDA0 : DifferentialAlgebra F0 K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple wK 1 hw1)
  have hchar0 : CharZero F0 := charZero_of_injective_algebraMap (algebraMap Cc F0).injective
  have hpolK : ∀ r : ℚ[X], aeval wK r ∈ F0 := fun r ↦ by
    rw [← haevC]
    exact Algebra.adjoin_le (S := (Cc⟮wK⟯).toSubalgebra)
      (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self Cc wK))
      (Polynomial.aeval_mem_adjoin_singleton Cc wK)
  have hratK : ∀ a b : ℚ[X], aeval wK a / aeval wK b ∈ F0 := fun a b ↦
    div_mem (hpolK a) (hpolK b)
  have hcK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap F0 K) := fun z hz ↦
    ⟨algebraMap Cc F0 ⟨z, hz⟩, rfl⟩
  have hcC : ∀ z : F0, z′ = 0 → ∃ κ : Cc, (z : K) = algebraMap Cc K κ := fun z hz ↦
    ⟨⟨(z : K), congrArg Subtype.val hz⟩, rfl⟩
  -- the primitives
  let η1 : F0 := ⟨aeval wK N1 / aeval wK Lq, hratK _ _⟩
  let η2 : F0 := ⟨aeval wK N2 / aeval wK Lq, hratK _ _⟩
  let η3 : F0 := ⟨aeval wK N3 / aeval wK Lq, hratK _ _⟩
  set M : ℚ[X] := C k1 * N1 + C k2 * N2 + C k3 * N3 with hM
  let ηB : F0 := ⟨aeval wK M / aeval wK Lq, hratK _ _⟩
  have hηBv : (ηB : K) = (k1 : K) * (η1 : K) + k2 * (η2 : K) + k3 * (η3 : K) := by
    change aeval wK M / aeval wK Lq = _
    rw [hM]
    simp only [map_add, map_mul, aeval_C, eq_ratCast]
    ring
  have h1K : (ψ t1)′ = algebraMap F0 K η1 := by
    rw [hψd, ht1, map_div₀, haevK, haevK]; rfl
  have h2K : (ψ t2)′ = algebraMap F0 K η2 := by
    rw [hψd, ht2, map_div₀, haevK, haevK]; rfl
  have h3K : (ψ t3)′ = algebraMap F0 K η3 := by
    rw [hψd, ht3, map_div₀, haevK, haevK]; rfl
  set BK : K := (k1 : K) * ψ t1 + k2 * ψ t2 + k3 * ψ t3 with hBK
  have hBK' : BK′ = algebraMap F0 K ηB := by
    rw [hBK, map_add, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      Differential.deriv_ratCast_L, Differential.deriv_ratCast_L, Differential.deriv_ratCast_L,
      h1K, h2K, h3K]
    change _ = (ηB : K)
    rw [hηBv]
    simp only [smul_eq_mul, mul_zero, add_zero]
    rfl
  -- the limited-integration statements
  have hlim : ∀ (a1 a2 a3 : Cc) (d : F0), (algebraMap Cc K a1 * (η1 : K) +
      algebraMap Cc K a2 * (η2 : K) + algebraMap Cc K a3 * (η3 : K) = (d : K)′) →
      a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := fun a1 a2 a3 d h ↦
    lim_cert hCc0 wK hwK' Lq N1 N2 N3 hL hd1 hd2 hd3 i1 i2 i3 hdet a1 a2 a3 (d : K) d.2 h
  have hT1 : ∀ d : F0, d′ ≠ η1 := fun d hd' ↦ by
    have := (hlim 1 0 0 d (by
      rw [map_one, map_zero, one_mul, zero_mul, zero_mul, add_zero, add_zero]
      exact (congrArg Subtype.val hd').symm)).1
    exact one_ne_zero this
  have hT2 : ∀ c0 d : F0, c0′ = 0 → η2 ≠ c0 * η1 + d′ := fun c0 d hc0 he ↦ by
    obtain ⟨κ, hκ⟩ := hcC c0 hc0
    have := (hlim (-κ) 1 0 d (by
      have := congrArg Subtype.val he
      change (η2 : K) = (c0 : K) * (η1 : K) + (d : K)′ at this
      rw [map_neg, map_one, map_zero, zero_mul, add_zero, this, hκ]
      ring)).2.1
    exact one_ne_zero this
  have hT3 : ∀ c1 c2 d : F0, c1′ = 0 → c2′ = 0 → ηB ≠ c1 * η1 + c2 * η2 + d′ :=
    fun c1 c2 d hc1 hc2 he ↦ by
      obtain ⟨κ1, hκ1⟩ := hcC c1 hc1
      obtain ⟨κ2, hκ2⟩ := hcC c2 hc2
      have := (hlim ((k1 : Cc) - κ1) ((k2 : Cc) - κ2) (k3 : Cc) d (by
        have := congrArg Subtype.val he
        change (ηB : K) = (c1 : K) * (η1 : K) + (c2 : K) * (η2 : K) + (d : K)′ at this
        rw [hηBv, hκ1, hκ2] at this
        simp only [map_sub, map_ratCast]
        linear_combination this)).2.2
      exact hk3 (by exact_mod_cast this)
  -- `η_B ≠ 0`
  have hM0 : M ≠ 0 := by
    intro h0
    have := (indep3 (Cc := Cc) N1 N2 N3 i1 i2 i3 hdet (k1 : Cc) (k2 : Cc) (k3 : Cc) (by
      have := congrArg (Polynomial.map (algebraMap ℚ Cc)) h0
      rw [hM] at this
      simpa [Polynomial.map_add, Polynomial.map_mul, map_C] using this)).2.2
    exact hk3 (by exact_mod_cast this)
  have hLq0 : aeval wK Lq ≠ 0 := hnz Lq hL.ne_zero
  have hηB0 : ηB ≠ 0 := fun h0 ↦ by
    have := congrArg Subtype.val h0
    change aeval wK M / aeval wK Lq = 0 at this
    exact (div_ne_zero (hnz M hM0) hLq0) this
  -- the tower contains `E`
  set T : IntermediateField ((F0⟮ψ t1⟯)⟮ψ t2⟯) K := ((F0⟮ψ t1⟯)⟮ψ t2⟯)⟮BK⟯ with hT
  have hF0T : ∀ z ∈ F0, z ∈ T := fun z hz ↦
    T.algebraMap_mem (algebraMap F0⟮ψ t1⟯ (F0⟮ψ t1⟯)⟮ψ t2⟯ (algebraMap F0 F0⟮ψ t1⟯ ⟨z, hz⟩))
  have ht1T : ψ t1 ∈ T :=
    T.algebraMap_mem (algebraMap F0⟮ψ t1⟯ (F0⟮ψ t1⟯)⟮ψ t2⟯ ⟨ψ t1, mem_adjoin_simple_self _ _⟩)
  have ht2T : ψ t2 ∈ T := T.algebraMap_mem ⟨ψ t2, mem_adjoin_simple_self _ _⟩
  have hBT : BK ∈ T := mem_adjoin_simple_self _ _
  have hk3K : (k3 : K) ≠ 0 := by exact_mod_cast hk3
  have ht3T : ψ t3 ∈ T := by
    have e : ψ t3 = (BK - (k1 : K) * ψ t1 - (k2 : K) * ψ t2) / (k3 : K) := by
      rw [hBK]; field_simp; ring
    rw [e]
    have hq : ∀ q : ℚ, (q : K) ∈ T := fun q ↦ by
      have := T.algebraMap_mem (q : (F0⟮ψ t1⟯)⟮ψ t2⟯)
      simpa using this
    exact div_mem (sub_mem (sub_mem hBT (mul_mem (hq k1) ht1T)) (mul_mem (hq k2) ht2T)) (hq k3)
  have hwT : wK ∈ T := hF0T _ (mem_adjoin_simple_self Cc wK)
  have hKc : ∀ k : Kc, (ψ (algebraMap Kc E k))′ = 0 := fun k ↦ by
    rw [hψd, deriv_algebraMap, hC, map_zero, map_zero]
  have hBc : ∀ z : K, z′ = 0 → z ∈ T := fun z hz ↦ hF0T z (by
    obtain ⟨f, rfl⟩ := hcK z hz
    exact f.2)
  let M1 : IntermediateField Kc E :=
    { carrier := {k | ψ k ∈ T}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ T; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ T; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ T; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ T; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun k ↦ hBc _ (hKc k)
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ T; rw [map_inv₀]; exact inv_mem hk }
  have hEB : ∀ z : E, ψ z ∈ T := fun z ↦ by
    have : adjoin Kc ({w, t1, t2, t3} : Set E) ≤ M1 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl | rfl)
      · exact hwT
      · exact ht1T
      · exact ht2T
      · exact ht3T)
    exact this (hgen z)
  have hcf : ∀ z ∈ constField E K, z ∈ T := by
    let N : IntermediateField E K := { T.toSubfield with algebraMap_mem' := hEB }
    have : constField E K ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBc z hz
    exact fun z hz ↦ this hz
  -- the residue
  let g : F0 := ⟨aeval wK gn / aeval wK gd, hratK _ _⟩
  have hres := top_residue (F := F0) hcK (ψ t1) (ψ t2) BK η1 η2 ηB h1K h2K hBK' hT1 hT2 hT3 g c hc
    hηB0 sI cc u v (fun i hi ↦ ⟨(hd i hi).1, hcf _ (hd i hi).2.1, (hd i hi).2.2⟩) (hcf _ hv) (by
      have hψB : ψ ((k1 : E) * t1 + k2 * t2 + k3 * t3) = BK := by
        simp only [hBK, map_add, map_mul, map_ratCast]
      rw [← heq, map_div₀, map_div₀, haevK, haevK, map_add, map_mul, hψB, map_ratCast]
      rfl)
  obtain ⟨κ, hκ⟩ := hcC _ hres
  -- `g/η_B = κ`: `g_n L = κ g_d M`
  have hgd0 : aeval wK gd ≠ 0 := hnz gd hgd
  have hval : aeval wK gn * aeval wK Lq = algebraMap Cc K κ * (aeval wK gd * aeval wK M) := by
    have e : ((g / ηB : F0) : K) = (aeval wK gn / aeval wK gd) / (aeval wK M / aeval wK Lq) := rfl
    rw [e] at hκ
    have hM0K : aeval wK M ≠ 0 := hnz M hM0
    field_simp at hκ
    linear_combination hκ
  have hpol : (gn * Lq).map (algebraMap ℚ Cc) = C κ * (gd * M).map (algebraMap ℚ Cc) := by
    apply transcendental_iff_injective.mp htrw
    rw [map_mul, aeval_C, haevC, haevC, map_mul, map_mul, hval]
  have hj : ∀ j, (((gn * Lq).coeff j : ℚ) : Cc) = κ * (((gd * M).coeff j : ℚ) : Cc) := fun j ↦ by
    have := congrArg (fun P ↦ P.coeff j) hpol
    simp only [coeff_map, coeff_C_mul, eq_ratCast] at this
    exact this
  apply hwit
  apply (algebraMap ℚ Cc).injective
  simp only [map_mul, eq_ratCast]
  rw [hj j1, hj j2]
  ring

end Main

end Uni.S3C
