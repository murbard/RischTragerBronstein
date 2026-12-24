import RischTragerBronstein.Computable.RDENonCancelExp

/-!
# The non-cancellation Risch equation over a top level, for any computable model (a231)

`y′ + g y = A / D` in `K₂ = K₁(t)` with `g ∈ K₁[t]` of positive degree, the coefficients being
codes of **any** computable model `M : CField α K₁ O` (in `RDENonCancelModel`, `RDENonCancelExp`
the model is the one of `R(x)`). `t` is primitive (`rdeP`) or exponential (`rdeE`: the power of
`t` in the denominator is split off, `y = Y / (tᵐ D₁)`).

* `rdeP_sound`, `rdeP_complete`: over a primitive level, every prime being normal;
* `rdeE_sound`, `rdeE_complete`: over an exponential level `t′ = η t`, provided
  `e′ + (g₀ − r η) e ≠ 0` for `e ≠ 0`, `r > 0` (`g₀` the constant term of `g`).

The use (`TrigTopCore231`): the model of the pairs `a + i b` (`CField.cplx`) over a level of a
tower given over `ℚ`, `g = i n u′` for `sin u`, `cos u` — the equations `y′ + i n u′ y = c` of
the exponential `e^{iu}` over the tower, when `u′` has positive degree in the last generator.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace RTB231

section Defs

variable {α : Type*} (O : COps α)

/-- **The solver over a primitive level**: `y = Y / D`. -/
def rdeP (w g A D : GPoly α) : Option (GPoly α) := GPoly.rdeNC O w g A D

/-- The constant `m η` as a polynomial code. -/
def mEta (η : α) (m : ℕ) : GPoly α := [O.mul (O.natCast m) η]

/-- **The solver over an exponential level** `t′ = η t`: `y = Y / (tᵐ D₁)`. -/
def rdeE (η : α) (w g A D : GPoly α) : Option (GPoly α) :=
  let sp := GPoly.splitX O D
  GPoly.rdeNC O w (GPoly.sub O g (mEta O η sp.1)) A sp.2

end Defs

variable {α K₁ K₂ : Type*} [Field K₁] [CharZero K₁] [Differential K₁] [Differential K₁[X]]
variable [Field K₂] [Differential K₂] [Algebra K₁[X] K₂]
variable [IsFractionRing K₁[X] K₂] [DifferentialAlgebra K₁[X] K₂]
variable {O : COps α} (M : CField α K₁ O)

local notation "φ₂" => algebraMap K₁[X] K₂

lemma toPoly_mEta (η : α) (m : ℕ) :
    GPoly.toPoly M (mEta O η m) = C ((m : K₁) * M.sem η) := by
  rw [mEta, GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, M.sem_mul, M.sem_natCast]

/-- **Soundness over a primitive level** (any step `w`). -/
theorem rdeP_sound (w g A D : GPoly α)
    (hDW : ∀ P : K₁[X], P′ = implicitDeriv (GPoly.toPoly M w) P)
    (hD0 : GPoly.toPoly M D ≠ 0) {Y : GPoly α} (h : rdeP O w g A D = some Y) :
    (φ₂ (GPoly.toPoly M Y) / φ₂ (GPoly.toPoly M D))′ +
        φ₂ (GPoly.toPoly M g) * (φ₂ (GPoly.toPoly M Y) / φ₂ (GPoly.toPoly M D)) =
      φ₂ (GPoly.toPoly M A) / φ₂ (GPoly.toPoly M D) := by
  have hs := GPoly.rdeNC_sound M w g A D hDW h
  have hinj : Function.Injective φ₂ := IsFractionRing.injective K₁[X] K₂
  have hφD : φ₂ (GPoly.toPoly M D) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hD0
  have := congrArg φ₂ hs
  simp only [map_add, map_mul, map_sub] at this
  rw [Derivation.leibniz_div, deriv_algebraMap, deriv_algebraMap]
  simp only [smul_eq_mul]
  field_simp
  linear_combination this

/-- **Completeness over a level with normal primes** and `deg P′ ≤ deg P`. -/
theorem rdeP_complete (w g A D : GPoly α)
    (hDW : ∀ P : K₁[X], P′ = implicitDeriv (GPoly.toPoly M w) P)
    (hnorm : ∀ p : K₁[X], Irreducible p → ¬p ∣ p′)
    (hder : ∀ P : K₁[X], (P′).natDegree ≤ P.natDegree)
    (hg : 1 ≤ (GPoly.toPoly M g).natDegree) (hD0 : GPoly.toPoly M D ≠ 0) (y : K₂)
    (hy : y′ + φ₂ (GPoly.toPoly M g) * y =
      φ₂ (GPoly.toPoly M A) / φ₂ (GPoly.toPoly M D)) :
    (rdeP O w g A D).isSome = true := by
  obtain ⟨Y, hY⟩ := rde_denominator_regular (K := K₂) hnorm (φ₂ (GPoly.toPoly M g))
    (fun p hp ↦ algebraMap_mem_regularAt hp.prime _) _ _ hD0 y hy
  have hpoly := rde_poly_of_rde (K := K₂) (GPoly.toPoly M g) _ _ Y hD0 y hY hy
  have hg0 : GPoly.toPoly M g ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hg; omega
  obtain ⟨Y', hY'⟩ := GPoly.rdeNC_complete M w g A D hDW hder hg hg0 hD0 Y hpoly
  rw [rdeP, hY']
  rfl

/-- **Soundness over an exponential level.** -/
theorem rdeE_sound (η : α) (w : GPoly α) (hw : GPoly.toPoly M w = C (M.sem η) * X)
    (hD₂ : ∀ P : K₁[X], P′ = implicitDeriv (C (M.sem η) * X) P)
    (g A D : GPoly α) (hD0 : GPoly.toPoly M D ≠ 0) {Y : GPoly α}
    (h : rdeE O η w g A D = some Y) :
    (φ₂ (GPoly.toPoly M Y) / φ₂ (GPoly.toPoly M D))′ +
        φ₂ (GPoly.toPoly M g) * (φ₂ (GPoly.toPoly M Y) / φ₂ (GPoly.toPoly M D)) =
      φ₂ (GPoly.toPoly M A) / φ₂ (GPoly.toPoly M D) := by
  have hinj : Function.Injective φ₂ := IsFractionRing.injective K₁[X] K₂
  have hDW : ∀ P : K₁[X], P′ = implicitDeriv (GPoly.toPoly M w) P := fun P ↦ by
    rw [hw]; exact hD₂ P
  have hsp := GPoly.toPoly_splitX M D
  simp only [rdeE] at h
  generalize GPoly.splitX O D = sp at h hsp
  have hD₁0 : GPoly.toPoly M sp.2 ≠ 0 := fun h0' ↦ hD0 (by rw [hsp, h0', mul_zero])
  have hs := GPoly.rdeNC_sound M w _ A sp.2 hDW h
  rw [GPoly.toPoly_sub, toPoly_mEta] at hs
  have hφD₁ : φ₂ (GPoly.toPoly M sp.2) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hD₁0
  have hX0 : φ₂ (X : K₁[X]) ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  have hXm : (φ₂ (X : K₁[X]) ^ sp.1)′ = φ₂ (C ((sp.1 : K₁) * M.sem η)) * φ₂ X ^ sp.1 := by
    rw [← map_pow, deriv_algebraMap, hD₂, deriv_X_pow, map_mul, map_pow]
  have := congrArg φ₂ hs
  simp only [map_add, map_mul, map_sub] at this
  rw [hsp, map_mul, map_pow, Derivation.leibniz_div, deriv_algebraMap, Derivation.leibniz, hXm,
    deriv_algebraMap]
  simp only [smul_eq_mul]
  have hCm : φ₂ (C ((sp.1 : K₁) * M.sem η)) = φ₂ (C (sp.1 : K₁)) * φ₂ (C (M.sem η)) := by
    rw [C_mul, map_mul]
  rw [hCm]
  field_simp
  linear_combination this

/-- **Completeness over an exponential level**, when `g₀ − r η` is never the negative of a
logarithmic derivative in `K₁` (`r > 0`). -/
theorem rdeE_complete (η : α) (w : GPoly α) (hw : GPoly.toPoly M w = C (M.sem η) * X)
    (hD₂ : ∀ P : K₁[X], P′ = implicitDeriv (C (M.sem η) * X) P)
    (hnorm' : ∀ p : K₁[X], p.Monic → Irreducible p → p ≠ X → ¬p ∣ p′)
    (g A D : GPoly α) (hg : 1 ≤ (GPoly.toPoly M g).natDegree)
    (hg₀ : ∀ r : ℕ, 0 < r → ∀ e : K₁, e ≠ 0 →
      e′ + ((GPoly.toPoly M g).coeff 0 - r * M.sem η) * e ≠ 0)
    (hD0 : GPoly.toPoly M D ≠ 0) (y : K₂)
    (hy : y′ + φ₂ (GPoly.toPoly M g) * y =
      φ₂ (GPoly.toPoly M A) / φ₂ (GPoly.toPoly M D)) :
    (rdeE O η w g A D).isSome = true := by
  have hDW : ∀ P : K₁[X], P′ = implicitDeriv (GPoly.toPoly M w) P := fun P ↦ by
    rw [hw]; exact hD₂ P
  have hder : ∀ P : K₁[X], (P′).natDegree ≤ P.natDegree := fun P ↦ by
    rw [hD₂]; exact Tower.natDegree_implicitDeriv_C_mul_X_le _ P
  have hsp := GPoly.toPoly_splitX M D
  have hXD₁ := GPoly.not_X_dvd_splitX M D hD0
  simp only [rdeE]
  generalize GPoly.splitX O D = sp at hsp hXD₁
  have hD₁0 : GPoly.toPoly M sp.2 ≠ 0 := fun h0' ↦ hD0 (by rw [hsp, h0', mul_zero])
  rw [hsp, map_mul, map_pow] at hy
  obtain ⟨Y, -, hYode⟩ := rde_denominator_exp_poly (K := K₂) (M.sem η) hD₂ hnorm' _ sp.1
    (fun r hr ↦ hg₀ r (by omega)) _ _ hXD₁ y hy
  have hg' : 1 ≤ (GPoly.toPoly M (GPoly.sub O g (mEta O η sp.1))).natDegree := by
    rw [GPoly.toPoly_sub, toPoly_mEta, natDegree_sub_C]; exact hg
  have hg'0 : GPoly.toPoly M (GPoly.sub O g (mEta O η sp.1)) ≠ 0 := fun h0' ↦ by
    rw [h0', natDegree_zero] at hg'; omega
  obtain ⟨Y', hY'⟩ := GPoly.rdeNC_complete M w _ A sp.2 hDW hder hg' hg'0 hD₁0 Y (by
    rw [GPoly.toPoly_sub, toPoly_mEta]
    exact hYode)
  rw [hY']
  rfl

end RTB231
