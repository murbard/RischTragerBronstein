import RischTragerBronstein.Mixed.ExpGen
import RischTragerBronstein.Mixed.ExpLaurentRDE
import RischTragerBronstein.RDE.ExponentialDenominator
import RischTragerBronstein.Liouville.ExponentialCore
import RischTragerBronstein.Liouville.StepExponentialLaurent
import RischTragerBronstein.Liouville.Transcendence

/-!
# Several exponentials over one base: the Risch equations of a Laurent polynomial (a240)

`E` a differential field, `F₁ ⊆ E` a subfield closed under the derivation that contains the
constants of `E`, and `τ₁, …, τ_r ∈ E` exponentials over `F₁`: `τ_s′ = η_s τ_s`, `η_s = b_s′`,
`η_s, b_s ∈ F₁` (`Good`). The exponentials are **independent** (`Indep`): for integers
`m ≠ 0` no `z ≠ 0` of `F₁` has `z′ = (∑ m_s η_s) z`.

* `laurent_rde_structure`: one exponential `t` over a base `F` — a solution `y ∈ F(t)` of
  `y′ + g y = A(t)/tⁿ` (`g ∈ F`) is a Laurent polynomial `P(t)/tᵐ`, and the equation is the
  identity of its coefficients (no hypothesis on `g`: the order at `t = 0` is whatever it is);
* `homP`: a solution `z ≠ 0` of `z′ + g z = 0` in `F₁(τ₁, …, τ_r)` gives one in `F₁` of
  `e′ + (g + ∑ m_s η_s) e = 0` for some integers `m` — so each `τ` is transcendental over the
  field of the others (`transc_step`);
* `rdeP`: a solution in `F₁(τ₁, …, τ_r)` of `y′ + g y = ∑ a_m τ^m` (`a_m ∈ F₁`, distinct
  exponent vectors) gives solutions in `F₁` of every `y′ + (g + ∑ m_s η_s) y = a_m`;
* **`liouP`**: if `∑ a_m τ^m = ∑ cᵢ uᵢ′/uᵢ + v′` with `uᵢ, v ∈ F₁(τ₁, …, τ_r)` and constants
  `cᵢ` (the form Liouville's theorem gives for an elementary integral), then every
  `y′ + (∑ m_s η_s) y = a_m` with `m ≠ 0` has a solution in `F₁`.

All by induction on the list of the exponentials, the top one treated by the one-variable
statements over the field of the others (`rde_step_exponential_laurent` for the Liouville form).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace RTB240

/-! ### One exponential over a base -/

section OneVar

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
variable [Differential F] [Differential E] [DifferentialAlgebra F E]

/-- The polynomial `∑_{j ∈ J} αⱼ X^{j + n}`. -/
noncomputable def lauP (J : Finset ℤ) (α : ℤ → F) (n : ℕ) : F[X] :=
  ∑ j ∈ J, monomial (j + (n : ℤ)).toNat (α j)

lemma lauP_aeval (t : E) (ht0 : t ≠ 0) (J : Finset ℤ) (α : ℤ → F) (n : ℕ)
    (hn : ∀ j ∈ J, 0 ≤ j + (n : ℤ)) :
    aeval t (lauP J α n) / t ^ n = ∑ j ∈ J, algebraMap F E (α j) * t ^ j := by
  have htn : t ^ n ≠ 0 := pow_ne_zero _ ht0
  rw [lauP, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [aeval_monomial, ← zpow_natCast t (j + (n : ℤ)).toNat, Int.toNat_of_nonneg (hn j hj),
    zpow_add₀ ht0, zpow_natCast, ← mul_assoc]
  exact mul_div_cancel_right₀ _ htn

lemma lauP_coeff (J : Finset ℤ) (α : ℤ → F) (n : ℕ) (hn : ∀ j ∈ J, 0 ≤ j + (n : ℤ))
    (j₀ : ℤ) (hj₀ : j₀ ∈ J) : (lauP J α n).coeff (j₀ + (n : ℤ)).toNat = α j₀ := by
  rw [lauP, finset_sum_coeff, Finset.sum_eq_single j₀]
  · rw [coeff_monomial, if_pos rfl]
  · intro j hj hne
    rw [coeff_monomial, if_neg]
    intro h
    have h1 := hn j hj
    have h2 := hn j₀ hj₀
    exact hne (by omega)
  · intro h
    exact absurd hj₀ h

/-- **The solutions in `F(t)` of `y′ + g y = A(t)/tⁿ`** are Laurent polynomials, and the
equation is the identity of the coefficients. -/
theorem laurent_rde_structure (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    (hconst : ∀ x ∈ F⟮t⟯, x′ = 0 → x ∈ Set.range (algebraMap F E))
    (g : F) (y : E) (hy : y ∈ F⟮t⟯) (A : F[X]) (n : ℕ)
    (h : y′ + algebraMap F E g * y = aeval t A / t ^ n) :
    ∃ (P : F[X]) (m : ℕ), y = aeval t P / t ^ m ∧
      (implicitDeriv (C η * X) P + C (g - m * η) * P) * X ^ n = A * X ^ m := by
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
  have hnorm := Tower.normal_of_hconst η hD hconstE
  set y₂ : F⟮t⟯ := ⟨y, hy⟩ with hy₂
  have hXn0 : (X : F[X]) ^ n ≠ 0 := pow_ne_zero _ X_ne_zero
  have h₂ : y₂′ + algebraMap F[X] F⟮t⟯ (C g) * y₂ =
      algebraMap F[X] F⟮t⟯ A / algebraMap F[X] F⟮t⟯ (X ^ n) := by
    apply Subtype.ext
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div,
      algebraMap_adjoinSimple, algebraMap_adjoinSimple, algebraMap_adjoinSimple, aeval_C,
      map_pow, aeval_X]
    exact h
  obtain ⟨P, k, hP⟩ := exists_laurent_of_regularAt (y₂ * algebraMap F[X] F⟮t⟯ (X ^ n))
    fun p hm hp hpX ↦ rde_regularAt_of_normal p hp (hnorm p hm hp hpX) _
      (algebraMap_mem_regularAt hp.prime _) A (X ^ n) hXn0 y₂ h₂
  have hφX0 : algebraMap F[X] F⟮t⟯ X ≠ 0 := (map_ne_zero_iff _ hinjφ).mpr X_ne_zero
  have hXm0 : ∀ i : ℕ, algebraMap F[X] F⟮t⟯ X ^ i ≠ 0 := fun i ↦ pow_ne_zero _ hφX0
  have hyP : y₂ = algebraMap F[X] F⟮t⟯ P / algebraMap F[X] F⟮t⟯ X ^ (k + n) := by
    rw [map_pow] at hP
    rw [pow_add, ← div_div, ← hP]
    exact (mul_div_cancel_right₀ _ (hXm0 n)).symm
  refine ⟨P, k + n, ?_, ?_⟩
  · have h3 := congrArg (fun z : F⟮t⟯ ↦ (z : E)) hyP
    simp only [IntermediateField.coe_div, IntermediateField.coe_pow] at h3
    rw [algebraMap_adjoinSimple, algebraMap_adjoinSimple, aeval_X] at h3
    exact h3
  · apply hinjφ
    have hXm : (algebraMap F[X] F⟮t⟯ X ^ (k + n))′ =
        algebraMap F[X] F⟮t⟯ (C ((k + n : ℕ) : F)) * algebraMap F[X] F⟮t⟯ (C η) *
          algebraMap F[X] F⟮t⟯ X ^ (k + n) := by
      rw [← map_pow, deriv_algebraMap, hD, deriv_X_pow, map_mul, map_pow, C_mul, map_mul]
    have h3 := h₂
    rw [hyP, Derivation.leibniz_div, hXm, deriv_algebraMap, hD, map_pow] at h3
    simp only [smul_eq_mul] at h3
    have e1 := hXm0 (k + n)
    have e2 := hXm0 n
    simp only [map_mul, map_add, map_sub, map_pow, C_sub, C_mul]
    field_simp at h3
    linear_combination h3

/-- The coefficient equations of `laurent_rde_structure`. -/
theorem laurent_rde_coeffs (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    (hconst : ∀ x ∈ F⟮t⟯, x′ = 0 → x ∈ Set.range (algebraMap F E))
    (g : F) (y : E) (hy : y ∈ F⟮t⟯) (A : F[X]) (n : ℕ)
    (h : y′ + algebraMap F E g * y = aeval t A / t ^ n) (i : ℕ) :
    ∃ yi : F, (algebraMap F E yi)′ +
      (algebraMap F E g + ((i : E) - n) * algebraMap F E η) * algebraMap F E yi =
        algebraMap F E (A.coeff i) := by
  obtain ⟨P, m, -, hid⟩ := laurent_rde_structure t htr η ht hconst g y hy A n h
  have hc : ((implicitDeriv (C η * X) P + C (g - m * η) * P) * X ^ n).coeff (i + m) =
      A.coeff i := by rw [hid, coeff_mul_X_pow]
  have key : ∃ yi : F, yi′ + (g + ((i : F) - n) * η) * yi = A.coeff i := by
    by_cases him : n ≤ i + m
    · obtain ⟨j, hj⟩ : ∃ j, i + m = j + n := ⟨i + m - n, by omega⟩
      rw [hj, coeff_mul_X_pow, coeff_add, coeff_implicitDeriv_C_mul_X, coeff_C_mul] at hc
      refine ⟨P.coeff j, ?_⟩
      have hjF : (j : F) = (i : F) + m - n := by
        have h1 : ((j + n : ℕ) : F) = ((i + m : ℕ) : F) := by rw [hj]
        push_cast at h1
        linear_combination h1
      rw [← hc, hjF]
      ring
    · refine ⟨0, ?_⟩
      rw [coeff_mul_X_pow', if_neg him] at hc
      rw [← hc]
      simp
  obtain ⟨yi, hyi⟩ := key
  refine ⟨yi, ?_⟩
  have h1 := congrArg (algebraMap F E) hyi
  rw [map_add, map_mul, map_add, map_mul, map_sub, map_natCast, map_natCast,
    ← deriv_algebraMap] at h1
  exact h1

/-- The homogeneous case of `laurent_rde_structure`. -/
theorem laurent_rde_hom (t : E) (htr : Transcendental F t) (η : F)
    (ht : t′ = algebraMap F E η * t)
    (hconst : ∀ x ∈ F⟮t⟯, x′ = 0 → x ∈ Set.range (algebraMap F E))
    (g : F) (y : E) (hy : y ∈ F⟮t⟯) (hy0 : y ≠ 0)
    (h : y′ + algebraMap F E g * y = 0) :
    ∃ (l : ℤ) (e : F), e ≠ 0 ∧ (algebraMap F E e)′ +
      (algebraMap F E g + (l : E) * algebraMap F E η) * algebraMap F E e = 0 := by
  obtain ⟨P, m, hyP, hid⟩ := laurent_rde_structure t htr η ht hconst g y hy 0 0 (by
    rw [h, map_zero, zero_div])
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hy0 (by rw [hyP, map_zero, zero_div])
  rw [zero_mul, pow_zero, mul_one] at hid
  obtain ⟨j, hj⟩ : ∃ j, P.coeff j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hP0 (Polynomial.ext fun j ↦ by rw [hcon j, coeff_zero])
  refine ⟨(j : ℤ) - m, P.coeff j, hj, ?_⟩
  have hc : (implicitDeriv (C η * X) P + C (g - m * η) * P).coeff j = 0 := by
    rw [hid, coeff_zero]
  rw [coeff_add, coeff_implicitDeriv_C_mul_X, coeff_C_mul] at hc
  have h1 := congrArg (algebraMap F E) hc
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, map_mul, map_natCast, map_natCast,
    map_zero, ← deriv_algebraMap] at h1
  push_cast
  linear_combination h1

end OneVar

/-! ### The field of the other exponentials as the base -/

section Chain

variable {C E : Type*} [Field C] [Field E] [CharZero E] [Algebra C E]
variable [Differential C] [Differential E] [DifferentialAlgebra C E]

lemma mem_adjoin_of_mem_sup (M : IntermediateField C E) (τ : E) {z : E}
    (hz : z ∈ M ⊔ C⟮τ⟯) : z ∈ (IntermediateField.adjoin M {τ} : IntermediateField M E) := by
  have hle : M ⊔ C⟮τ⟯ ≤ (IntermediateField.adjoin M {τ}).restrictScalars C := by
    refine sup_le (fun w hw ↦ ?_) ?_
    · exact (IntermediateField.adjoin M {τ}).algebraMap_mem ⟨w, hw⟩
    · rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact IntermediateField.mem_adjoin_simple_self M τ
  exact hle hz

/-- **The top exponential, the equation**: over the field `M` of the other exponentials. -/
theorem step_rde (M : IntermediateField C E) (hM : DerivClosed M) (τ η : E) (hη : η ∈ M)
    (hτ0 : τ ≠ 0) (hτ : τ′ = η * τ) (htr : Transcendental M τ)
    (hconst : ∀ z : E, z′ = 0 → z ∈ M) (g : E) (hg : g ∈ M) (y : E) (hy : y ∈ M ⊔ C⟮τ⟯)
    (J : Finset ℤ) (α : ℤ → E) (hα : ∀ j ∈ J, α j ∈ M)
    (h : y′ + g * y = ∑ j ∈ J, α j * τ ^ j) :
    ∀ j ∈ J, ∃ y₀ ∈ M, y₀′ + (g + (j : E) * η) * y₀ = α j := by
  classical
  letI : Differential M := differentialOfDerivClosed hM
  haveI : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hM
  haveI : CharZero M := (algebraMap M E).charZero
  set n : ℕ := ∑ j ∈ J, j.natAbs with hn
  have hnJ : ∀ j ∈ J, 0 ≤ j + (n : ℤ) := fun j hj ↦ by
    have h1 : j.natAbs ≤ n :=
      Finset.single_le_sum (f := fun j : ℤ ↦ j.natAbs) (fun _ _ ↦ Nat.zero_le _) hj
    omega
  let α' : ℤ → M := fun j ↦ if hj : j ∈ J then ⟨α j, hα j hj⟩ else 0
  have hA : aeval τ (lauP J α' n) / τ ^ n = ∑ j ∈ J, α j * τ ^ j := by
    rw [lauP_aeval τ hτ0 J α' n hnJ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [α', dif_pos hj]
    rfl
  have ht' : τ′ = algebraMap M E ⟨η, hη⟩ * τ := hτ
  have hc' : ∀ x ∈ (IntermediateField.adjoin M {τ} : IntermediateField M E), x′ = 0 →
      x ∈ Set.range (algebraMap M E) := fun x _ hx ↦ ⟨⟨x, hconst x hx⟩, rfl⟩
  intro j hj
  obtain ⟨yi, hyi⟩ := laurent_rde_coeffs (F := M) τ htr ⟨η, hη⟩ ht' hc' ⟨g, hg⟩ y
    (mem_adjoin_of_mem_sup M τ hy) (lauP J α' n) n (by rw [hA]; exact h) (j + (n : ℤ)).toNat
  rw [lauP_coeff J α' n hnJ j hj] at hyi
  simp only [α', dif_pos hj] at hyi
  have hyi' : (yi : E)′ + (g + ((((j + (n : ℤ)).toNat : ℕ) : E) - n) * η) * (yi : E) = α j := hyi
  have hcast : (((j + (n : ℤ)).toNat : ℕ) : E) - (n : E) = (j : E) := by
    have h1 : (((j + (n : ℤ)).toNat : ℕ) : ℤ) = j + n := Int.toNat_of_nonneg (hnJ j hj)
    have h2 : ((((j + (n : ℤ)).toNat : ℕ) : ℤ) : E) = ((j + n : ℤ) : E) := by rw [h1]
    push_cast at h2
    rw [h2]
    ring
  refine ⟨(yi : E), yi.2, ?_⟩
  rw [← hyi', hcast]

/-- **The top exponential, the homogeneous equation.** -/
theorem step_hom (M : IntermediateField C E) (hM : DerivClosed M) (τ η : E) (hη : η ∈ M)
    (hτ0 : τ ≠ 0) (hτ : τ′ = η * τ) (htr : Transcendental M τ)
    (hconst : ∀ z : E, z′ = 0 → z ∈ M) (g : E) (hg : g ∈ M) (y : E) (hy : y ∈ M ⊔ C⟮τ⟯)
    (hy0 : y ≠ 0) (h : y′ + g * y = 0) :
    ∃ (l : ℤ), ∃ e ∈ M, e ≠ 0 ∧ e′ + (g + (l : E) * η) * e = 0 := by
  classical
  letI : Differential M := differentialOfDerivClosed hM
  haveI : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hM
  haveI : CharZero M := (algebraMap M E).charZero
  have ht' : τ′ = algebraMap M E ⟨η, hη⟩ * τ := hτ
  have hc' : ∀ x ∈ (IntermediateField.adjoin M {τ} : IntermediateField M E), x′ = 0 →
      x ∈ Set.range (algebraMap M E) := fun x _ hx ↦ ⟨⟨x, hconst x hx⟩, rfl⟩
  obtain ⟨l, e, he0, hee⟩ := laurent_rde_hom (F := M) τ htr ⟨η, hη⟩ ht' hc' ⟨g, hg⟩ y
    (mem_adjoin_of_mem_sup M τ hy) hy0 h
  exact ⟨l, (e : E), e.2, fun h0 ↦ he0 (Subtype.ext h0), hee⟩

/-- **The top exponential, the Liouville form**: the equations of the powers `j ≠ 0`, and a
Liouville form of the term without `τ` over the field of the other exponentials. -/
theorem step_liou (M : IntermediateField C E) (hM : DerivClosed M) (τ η : E) (hη : η ∈ M)
    (hτ0 : τ ≠ 0) (hτ : τ′ = η * τ) (htr : Transcendental M τ)
    (hconst : ∀ z : E, z′ = 0 → z ∈ M) (b : E) (hb : b ∈ M) (hbη : b′ = η)
    {ι : Type*} (s : Finset ι) (c u : ι → E) (hc : ∀ i ∈ s, (c i)′ = 0)
    (hu : ∀ i ∈ s, u i ∈ M ⊔ C⟮τ⟯ ∧ u i ≠ 0) (v : E) (hv : v ∈ M ⊔ C⟮τ⟯)
    (J : Finset ℤ) (α : ℤ → E) (hα : ∀ j ∈ J, α j ∈ M)
    (h : ∑ j ∈ J, α j * τ ^ j = ∑ i ∈ s, c i * logDeriv (u i) + v′) :
    (∀ j ∈ J, j ≠ 0 → ∃ y₀ ∈ M, y₀′ + (j : E) * η * y₀ = α j) ∧
      ((0 : ℤ) ∈ J → ∃ (e : ι → E) (d : E), (∀ i ∈ s, e i ∈ M ∧ e i ≠ 0) ∧ d ∈ M ∧
        α 0 = ∑ i ∈ s, c i * logDeriv (e i) + d′) := by
  classical
  letI : Differential M := differentialOfDerivClosed hM
  haveI : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hM
  haveI : CharZero M := (algebraMap M E).charZero
  set n : ℕ := ∑ j ∈ J, j.natAbs with hn
  have hnJ : ∀ j ∈ J, 0 ≤ j + (n : ℤ) := fun j hj ↦ by
    have h1 : j.natAbs ≤ n :=
      Finset.single_le_sum (f := fun j : ℤ ↦ j.natAbs) (fun _ _ ↦ Nat.zero_le _) hj
    omega
  let α' : ℤ → M := fun j ↦ if hj : j ∈ J then ⟨α j, hα j hj⟩ else 0
  have hA : aeval τ (lauP J α' n) / τ ^ n = ∑ j ∈ J, α j * τ ^ j := by
    rw [lauP_aeval τ hτ0 J α' n hnJ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [α', dif_pos hj]
    rfl
  have ht' : τ′ = algebraMap M E ⟨η, hη⟩ * τ := hτ
  have hc' : ∀ x ∈ (IntermediateField.adjoin M {τ} : IntermediateField M E), x′ = 0 →
      x ∈ Set.range (algebraMap M E) := fun x _ hx ↦ ⟨⟨x, hconst x hx⟩, rfl⟩
  let c' : ι → M := fun i ↦ if hi : i ∈ s then ⟨c i, hconst _ (hc i hi)⟩ else 0
  have hc'E : ∀ i ∈ s, ((c' i : M) : E) = c i := fun i hi ↦ by simp only [c', dif_pos hi]
  obtain ⟨h1, e, mm, d, he, h2⟩ := rde_step_exponential_laurent (F := M) τ htr ⟨η, hη⟩ ht' hc'
    s c' u (fun i hi ↦ ⟨mem_adjoin_of_mem_sup M τ (hu i hi).1, (hu i hi).2⟩) v
    (mem_adjoin_of_mem_sup M τ hv) (lauP J α' n) n (by
      rw [hA, h]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hc'E i hi]
      rfl)
  refine ⟨fun j hj hj0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hne : (j + (n : ℤ)).toNat ≠ n := by
      have := hnJ j hj
      omega
    obtain ⟨y, hy⟩ := h1 _ hne
    rw [lauP_coeff J α' n hnJ j hj] at hy
    simp only [α', dif_pos hj] at hy
    have hy1 := congrArg (algebraMap M E) hy
    rw [map_add, map_mul, map_mul, map_sub, map_natCast, map_natCast, ← deriv_algebraMap] at hy1
    have hy' : (y : E)′ + ((((j + (n : ℤ)).toNat : ℕ) : E) - n) * η * (y : E) = α j := hy1
    have hcast : (((j + (n : ℤ)).toNat : ℕ) : E) - (n : E) = (j : E) := by
      have h1 : (((j + (n : ℤ)).toNat : ℕ) : ℤ) = j + n := Int.toNat_of_nonneg (hnJ j hj)
      have h2 : ((((j + (n : ℤ)).toNat : ℕ) : ℤ) : E) = ((j + n : ℤ) : E) := by rw [h1]
      push_cast at h2
      rw [h2]
      ring
    refine ⟨(y : E), y.2, ?_⟩
    rw [← hy', hcast]
  · have hn0 : n = ((0 : ℤ) + (n : ℤ)).toNat := by omega
    have hco := lauP_coeff J α' n hnJ 0 h0
    rw [← hn0] at hco
    rw [hco] at h2
    simp only [α', dif_pos h0] at h2
    have h3 := congrArg (algebraMap M E) h2
    rw [map_add, map_add, map_mul, map_sum, map_sum, ← deriv_algebraMap] at h3
    have hσ : (∑ i ∈ s, c i * (mm i : E))′ = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Derivation.leibniz, hc i hi, Derivation.map_intCast, smul_zero, smul_zero, add_zero]
    refine ⟨fun i ↦ (e i : E), (d : E) + (∑ i ∈ s, c i * (mm i : E)) * b,
      fun i hi ↦ ⟨(e i).2, fun h0' ↦ he i hi (Subtype.ext h0')⟩,
      add_mem d.2 (mul_mem (sum_mem fun i hi ↦ mul_mem (hconst _ (hc i hi)) (_root_.intCast_mem _ _)) hb),
      ?_⟩
    have h4 : α 0 = ∑ i ∈ s, c i * logDeriv ((e i : M) : E) +
        (∑ i ∈ s, c i * (mm i : E)) * η + (d : E)′ := by
      have e1 : ∀ i ∈ s, algebraMap M E (c' i * logDeriv (e i)) =
          c i * logDeriv ((e i : M) : E) := fun i hi ↦ by
        rw [map_mul, ← logDeriv_algebraMap]
        congr 1
        exact hc'E i hi
      have e2 : ∀ i ∈ s, algebraMap M E (c' i * (mm i : M)) = c i * (mm i : E) := fun i hi ↦ by
        rw [map_mul, map_intCast]
        congr 1
        exact hc'E i hi
      rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at h3
      exact h3
    rw [h4, map_add, Derivation.leibniz, hσ, hbη, smul_zero, add_zero, smul_eq_mul]
    ring

/-! ### The chain of the exponentials -/

/-- `F₁(τ₁, …, τ_r)`: the list holds the pairs `(τ, η)`, the head is the top. -/
noncomputable def chain (F₁ : IntermediateField C E) : List (E × E) → IntermediateField C E
  | [] => F₁
  | p :: l => chain F₁ l ⊔ C⟮p.1⟯

/-- The monomial `∏ τ_s ^ m_s`. -/
noncomputable def mon : List (E × E) → List ℤ → E
  | [], _ => 1
  | _ :: _, [] => 1
  | p :: l, j :: m => p.1 ^ j * mon l m

/-- The exponent `∑ m_s η_s`. -/
noncomputable def om : List (E × E) → List ℤ → E
  | [], _ => 0
  | _ :: _, [] => 0
  | p :: l, j :: m => (j : E) * p.2 + om l m

/-- Exponentials over `F₁`: `τ ≠ 0`, `τ′ = η τ`, `η = b′`, `η, b ∈ F₁`. -/
def Good (F₁ : IntermediateField C E) (l : List (E × E)) : Prop :=
  ∀ p ∈ l, p.1 ≠ 0 ∧ p.1′ = p.2 * p.1 ∧ p.2 ∈ F₁ ∧ ∃ b ∈ F₁, b′ = p.2

/-- The exponentials are independent over `F₁`. -/
def Indep (F₁ : IntermediateField C E) (l : List (E × E)) : Prop :=
  ∀ m : List ℤ, m.length = l.length → (∃ j ∈ m, j ≠ 0) →
    ∀ z ∈ F₁, z′ = om l m * z → z = 0

variable {F₁ : IntermediateField C E}

lemma le_chain : ∀ l : List (E × E), F₁ ≤ chain F₁ l
  | [] => le_rfl
  | _ :: l => le_sup_of_le_left (le_chain l)

lemma gen_mem_chain (p : E × E) (l : List (E × E)) : p.1 ∈ chain F₁ (p :: l) :=
  (le_sup_right : C⟮p.1⟯ ≤ chain F₁ l ⊔ C⟮p.1⟯) (mem_adjoin_simple_self C p.1)

lemma mem_chain_of_mem : ∀ (l : List (E × E)) (p : E × E), p ∈ l → p.1 ∈ chain F₁ l
  | [], _, h => absurd h List.not_mem_nil
  | q :: l, p, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact gen_mem_chain p l
    · exact (le_sup_left : chain F₁ l ≤ chain F₁ l ⊔ C⟮q.1⟯) (mem_chain_of_mem l p h')

lemma chain_derivClosed (hF : DerivClosed F₁) : ∀ l : List (E × E), Good F₁ l →
    DerivClosed (chain F₁ l)
  | [], _ => hF
  | p :: l, hG => by
    have hG' : Good F₁ l := fun q hq ↦ hG q (List.mem_cons_of_mem _ hq)
    obtain ⟨-, hτ, hη, -⟩ := hG p List.mem_cons_self
    refine (chain_derivClosed hF l hG').adjoin p.1 ?_
    rw [hτ]
    exact mul_mem (le_sup_left (a := chain F₁ l) (b := C⟮p.1⟯) (le_chain l hη))
      (gen_mem_chain p l)

lemma mon_mem : ∀ (l : List (E × E)) (m : List ℤ), mon l m ∈ chain F₁ l
  | [], _ => by
    rw [mon]
    exact one_mem _
  | p :: l, [] => by
    rw [mon]
    exact one_mem _
  | p :: l, j :: m => by
    rw [mon]
    exact mul_mem (zpow_mem (gen_mem_chain p l) j)
      (le_sup_left (a := chain F₁ l) (b := C⟮p.1⟯) (mon_mem l m))

lemma Indep.tail {p : E × E} {l : List (E × E)} (h : Indep F₁ (p :: l)) : Indep F₁ l := by
  intro m hm ⟨j, hj, hj0⟩ z hz hzz
  refine h (0 :: m) (by simp [hm]) ⟨j, List.mem_cons_of_mem _ hj, hj0⟩ z hz ?_
  rw [om, hzz]
  push_cast
  ring

lemma om_neg : ∀ (l : List (E × E)) (m : List ℤ), om l (m.map Neg.neg) = -om l m
  | [], _ => by simp [om]
  | p :: l, [] => by simp [om]
  | p :: l, j :: m => by
    rw [List.map_cons, om, om, om_neg l m]
    push_cast
    ring

/-- A solution of `z′ + g z = 0` in the chain comes from one of `e′ + (g + ∑ m η) e = 0` in
`F₁`. -/
def HomP (F₁ : IntermediateField C E) (l : List (E × E)) : Prop :=
  ∀ g ∈ F₁, ∀ z ∈ chain F₁ l, z ≠ 0 → z′ + g * z = 0 →
    ∃ m : List ℤ, m.length = l.length ∧ ∃ e ∈ F₁, e ≠ 0 ∧ e′ + (g + om l m) * e = 0

/-- The top exponential is transcendental over the field of the others. -/
theorem transc_step {p : E × E} {l : List (E × E)} (hG : Good F₁ (p :: l))
    (hI : Indep F₁ (p :: l)) (hH : HomP F₁ l) (hM : DerivClosed (chain F₁ l)) :
    Transcendental (chain F₁ l) p.1 := by
  letI : Differential (chain F₁ l) := differentialOfDerivClosed hM
  haveI : DifferentialAlgebra (chain F₁ l) E := differentialAlgebra_of_derivClosed hM
  haveI : CharZero (chain F₁ l) :=
    (algebraMap (chain F₁ l) E).charZero
  obtain ⟨hτ0, hτ, hη, -⟩ := hG p List.mem_cons_self
  refine transcendental_exponential (F := chain F₁ l) ⟨p.2, le_chain l hη⟩ hτ0 hτ
    (fun n hn b hb ↦ ?_)
  by_contra hb0
  have hb1 := congrArg (algebraMap (chain F₁ l) E) hb
  rw [map_mul, map_mul, map_natCast, ← deriv_algebraMap] at hb1
  have hb2 : (b : E)′ = (n : E) * p.2 * (b : E) := hb1
  have hbE : (b : E)′ + (-(n : E) * p.2) * (b : E) = 0 := by
    rw [hb2]
    ring
  obtain ⟨m, hml, e, he, he0, hee⟩ := hH (-(n : E) * p.2)
    (mul_mem (neg_mem (_root_.natCast_mem _ n)) hη) (b : E) b.2 (fun h ↦ hb0 (Subtype.ext h)) hbE
  refine he0 (hI ((n : ℤ) :: m.map Neg.neg) (by simp [hml])
    ⟨(n : ℤ), List.mem_cons_self, by exact_mod_cast hn⟩ e he ?_)
  rw [om, om_neg]
  push_cast
  linear_combination hee

variable (hF : DerivClosed F₁) (hconst : ∀ z : E, z′ = 0 → z ∈ F₁)

include hF hconst in
/-- **The homogeneous equation over the chain.** -/
theorem homP : ∀ l : List (E × E), Good F₁ l → Indep F₁ l → HomP F₁ l
  | [], _, _ => fun g _ z hz hz0 h ↦ ⟨[], rfl, z, hz, hz0, by
      rw [om, add_zero]
      exact h⟩
  | p :: l, hG, hI => by
    have hG' : Good F₁ l := fun q hq ↦ hG q (List.mem_cons_of_mem _ hq)
    have IH := homP l hG' hI.tail
    obtain ⟨hτ0, hτ, hη, -⟩ := hG p List.mem_cons_self
    have hM := chain_derivClosed hF l hG'
    have htr := transc_step hG hI IH hM
    intro g hg z hz hz0 h
    obtain ⟨j, e₁, he₁, he₁0, hee₁⟩ := step_hom (chain F₁ l) hM p.1 p.2 (le_chain l hη) hτ0 hτ
      htr (fun z hz ↦ le_chain l (hconst z hz)) g (le_chain l hg) z hz hz0 h
    obtain ⟨m, hml, e, he, he0, hee⟩ := IH (g + (j : E) * p.2)
      (add_mem hg (mul_mem (intCast_mem _ j) hη)) e₁ he₁ he₁0 hee₁
    refine ⟨j :: m, by simp [hml], e, he, he0, ?_⟩
    rw [om]
    linear_combination hee

/-! ### Grouping by the exponent of the top exponential -/

lemma eq_cons_of_length {m : List ℤ} {n : ℕ} (h : m.length = n + 1) :
    m = m.headD 0 :: m.tail := by
  cases m with
  | nil => simp at h
  | cons j m' => rfl

/-- The tails of the exponent vectors with head `j`. -/
def fiberTail (S : Finset (List ℤ)) (j : ℤ) : Finset (List ℤ) :=
  (S.filter fun m ↦ m.headD 0 = j).image List.tail

lemma cons_mem_of_mem_fiberTail {S : Finset (List ℤ)} {n : ℕ}
    (hS : ∀ m ∈ S, m.length = n + 1) {j : ℤ} {m' : List ℤ} (h : m' ∈ fiberTail S j) :
    j :: m' ∈ S := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hmS, hmj⟩ := Finset.mem_filter.mp hm
  have := eq_cons_of_length (hS m hmS)
  rw [hmj] at this
  rwa [← this]

lemma mem_fiberTail_of_cons_mem {S : Finset (List ℤ)} {j : ℤ} {m' : List ℤ} (h : j :: m' ∈ S) :
    m' ∈ fiberTail S j :=
  Finset.mem_image.mpr ⟨j :: m', Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

lemma length_of_mem_fiberTail {S : Finset (List ℤ)} {n : ℕ}
    (hS : ∀ m ∈ S, m.length = n + 1) {j : ℤ} {m' : List ℤ} (h : m' ∈ fiberTail S j) :
    m'.length = n := by
  have := hS _ (cons_mem_of_mem_fiberTail hS h)
  simpa using this

lemma sum_split_head (p : E × E) (l : List (E × E)) (S : Finset (List ℤ))
    (hS : ∀ m ∈ S, m.length = l.length + 1) (a : List ℤ → E) :
    ∑ m ∈ S, a m * mon (p :: l) m =
      ∑ j ∈ S.image (fun m ↦ m.headD 0),
        (∑ m' ∈ fiberTail S j, a (j :: m') * mon l m') * p.1 ^ j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : List ℤ ↦ m.headD 0)
    (t := S.image fun m ↦ m.headD 0) (fun m hm ↦ Finset.mem_image_of_mem _ hm)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fiberTail, Finset.sum_image, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hmS, hmj⟩ := Finset.mem_filter.mp hm
    obtain ⟨j', m', rfl⟩ : ∃ j' m', m = j' :: m' := ⟨_, _, eq_cons_of_length (hS m hmS)⟩
    simp only [List.headD_cons] at hmj
    subst hmj
    rw [List.tail_cons, mon]
    ring
  · intro m₁ h₁ m₂ h₂ ht
    obtain ⟨h₁S, h₁j⟩ := Finset.mem_filter.mp h₁
    obtain ⟨h₂S, h₂j⟩ := Finset.mem_filter.mp h₂
    rw [eq_cons_of_length (hS m₁ h₁S), eq_cons_of_length (hS m₂ h₂S), h₁j, h₂j, ht]

include hF hconst in
/-- **The equation over the chain**: a solution in `F₁(τ₁, …, τ_r)` of
`y′ + g y = ∑ a_m τ^m` gives solutions in `F₁` of every `y′ + (g + ∑ m_s η_s) y = a_m`. -/
theorem rdeP : ∀ l : List (E × E), Good F₁ l → Indep F₁ l → ∀ g ∈ F₁,
    ∀ S : Finset (List ℤ), (∀ m ∈ S, m.length = l.length) →
    ∀ a : List ℤ → E, (∀ m ∈ S, a m ∈ F₁) → ∀ y ∈ chain F₁ l,
      y′ + g * y = ∑ m ∈ S, a m * mon l m →
      ∀ m ∈ S, ∃ y₀ ∈ F₁, y₀′ + (g + om l m) * y₀ = a m
  | [], _, _ => fun g _ S hS a _ y hy h m hm ↦ by
    have hm0 : m = [] := List.length_eq_zero_iff.mp (hS m hm)
    subst hm0
    have hS1 : S = {[]} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hm, fun x hx ↦ List.length_eq_zero_iff.mp (hS x hx)⟩
    rw [hS1, Finset.sum_singleton, mon, mul_one] at h
    exact ⟨y, hy, by rw [om, add_zero]; exact h⟩
  | p :: l, hG, hI => by
    classical
    have hG' : Good F₁ l := fun q hq ↦ hG q (List.mem_cons_of_mem _ hq)
    obtain ⟨hτ0, hτ, hη, -⟩ := hG p List.mem_cons_self
    have hM := chain_derivClosed hF l hG'
    have htr := transc_step hG hI (homP hF hconst l hG' hI.tail) hM
    intro g hg S hS a ha y hy h m hm
    have hS' : ∀ m ∈ S, m.length = l.length + 1 := fun m hm ↦ by
      rw [hS m hm, List.length_cons]
    rw [sum_split_head p l S hS' a] at h
    have hα : ∀ j ∈ S.image (fun m : List ℤ ↦ m.headD 0),
        (fun j ↦ ∑ m' ∈ fiberTail S j, a (j :: m') * mon l m') j ∈ chain F₁ l :=
      fun j _ ↦ sum_mem fun m' hm' ↦
        mul_mem (le_chain l (ha _ (cons_mem_of_mem_fiberTail hS' hm'))) (mon_mem l m')
    have key := step_rde (chain F₁ l) hM p.1 p.2 (le_chain l hη) hτ0 hτ htr
      (fun z hz ↦ le_chain l (hconst z hz)) g (le_chain l hg) y hy _
      (fun j ↦ ∑ m' ∈ fiberTail S j, a (j :: m') * mon l m') hα h
    have hmc := eq_cons_of_length (hS' m hm)
    obtain ⟨j, hj⟩ : ∃ j, j = m.headD 0 := ⟨_, rfl⟩
    obtain ⟨m', hm'⟩ : ∃ m', m' = m.tail := ⟨_, rfl⟩
    rw [← hj, ← hm'] at hmc
    subst hmc
    obtain ⟨yj, hyj, hyy⟩ := key j (Finset.mem_image_of_mem (fun m : List ℤ ↦ m.headD 0) hm)
    obtain ⟨y₀, hy₀, hy0⟩ := rdeP l hG' hI.tail (g + (j : E) * p.2)
      (add_mem hg (mul_mem (intCast_mem _ j) hη)) (fiberTail S j)
      (fun m hm ↦ length_of_mem_fiberTail hS' hm) (fun m' ↦ a (j :: m'))
      (fun m' hm' ↦ ha _ (cons_mem_of_mem_fiberTail hS' hm')) yj hyj hyy m'
      (mem_fiberTail_of_cons_mem hm)
    refine ⟨y₀, hy₀, ?_⟩
    rw [om]
    linear_combination hy0

include hF hconst in
/-- **The Liouville form over the chain**: if `∑ a_m τ^m = ∑ cᵢ uᵢ′/uᵢ + v′` with `uᵢ`, `v` in
`F₁(τ₁, …, τ_r)` and constants `cᵢ`, every `y′ + (∑ m_s η_s) y = a_m`, `m ≠ 0`, has a solution
in `F₁`. -/
theorem liouP {ι : Type*} (s : Finset ι) (c : ι → E) (hc : ∀ i ∈ s, (c i)′ = 0) :
    ∀ l : List (E × E), Good F₁ l → Indep F₁ l →
    ∀ S : Finset (List ℤ), (∀ m ∈ S, m.length = l.length) →
    ∀ a : List ℤ → E, (∀ m ∈ S, a m ∈ F₁) → ∀ (u : ι → E) (v : E),
      (∀ i ∈ s, u i ∈ chain F₁ l ∧ u i ≠ 0) → v ∈ chain F₁ l →
      ∑ m ∈ S, a m * mon l m = ∑ i ∈ s, c i * logDeriv (u i) + v′ →
      ∀ m ∈ S, (∃ j ∈ m, j ≠ 0) → ∃ y₀ ∈ F₁, y₀′ + om l m * y₀ = a m
  | [], _, _ => fun S hS _ _ _ _ _ _ _ m hm ⟨j, hj, _⟩ ↦ by
    rw [List.length_eq_zero_iff.mp (hS m hm)] at hj
    exact absurd hj List.not_mem_nil
  | p :: l, hG, hI => by
    classical
    have hG' : Good F₁ l := fun q hq ↦ hG q (List.mem_cons_of_mem _ hq)
    obtain ⟨hτ0, hτ, hη, b, hb, hbη⟩ := hG p List.mem_cons_self
    have hM := chain_derivClosed hF l hG'
    have htr := transc_step hG hI (homP hF hconst l hG' hI.tail) hM
    intro S hS a ha u v hu hv h m hm hnz
    have hS' : ∀ m ∈ S, m.length = l.length + 1 := fun m hm ↦ by
      rw [hS m hm, List.length_cons]
    rw [sum_split_head p l S hS' a] at h
    have hα : ∀ j ∈ S.image (fun m : List ℤ ↦ m.headD 0),
        (fun j ↦ ∑ m' ∈ fiberTail S j, a (j :: m') * mon l m') j ∈ chain F₁ l :=
      fun j _ ↦ sum_mem fun m' hm' ↦
        mul_mem (le_chain l (ha _ (cons_mem_of_mem_fiberTail hS' hm'))) (mon_mem l m')
    obtain ⟨h1, h2⟩ := step_liou (chain F₁ l) hM p.1 p.2 (le_chain l hη) hτ0 hτ htr
      (fun z hz ↦ le_chain l (hconst z hz)) b (le_chain l hb) hbη s c u hc hu v hv _
      (fun j ↦ ∑ m' ∈ fiberTail S j, a (j :: m') * mon l m') hα h
    have hmc := eq_cons_of_length (hS' m hm)
    obtain ⟨j, hj⟩ : ∃ j, j = m.headD 0 := ⟨_, rfl⟩
    obtain ⟨m', hm'⟩ : ∃ m', m' = m.tail := ⟨_, rfl⟩
    rw [← hj, ← hm'] at hmc
    subst hmc
    have hjJ : j ∈ S.image (fun m : List ℤ ↦ m.headD 0) :=
      Finset.mem_image_of_mem (fun m : List ℤ ↦ m.headD 0) hm
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨e, d, he, hd, hα0⟩ := h2 hjJ
      have hnz' : ∃ i ∈ m', i ≠ 0 := by
        obtain ⟨i, hi, hi0⟩ := hnz
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact absurd rfl hi0
        · exact ⟨i, hi', hi0⟩
      obtain ⟨y₀, hy₀, hyy⟩ := liouP s c hc l hG' hI.tail (fiberTail S 0)
        (fun m hm ↦ length_of_mem_fiberTail hS' hm) (fun m' ↦ a (0 :: m'))
        (fun m' hm' ↦ ha _ (cons_mem_of_mem_fiberTail hS' hm')) e d he hd hα0 m'
        (mem_fiberTail_of_cons_mem hm) hnz'
      refine ⟨y₀, hy₀, ?_⟩
      rw [om]
      push_cast
      linear_combination hyy
    · obtain ⟨yj, hyj, hyy⟩ := h1 j hjJ hj0
      obtain ⟨y₀, hy₀, hy0⟩ := rdeP hF hconst l hG' hI.tail ((j : E) * p.2)
        (mul_mem (intCast_mem _ j) hη) (fiberTail S j)
        (fun m hm ↦ length_of_mem_fiberTail hS' hm) (fun m' ↦ a (j :: m'))
        (fun m' hm' ↦ ha _ (cons_mem_of_mem_fiberTail hS' hm')) yj hyj hyy m'
        (mem_fiberTail_of_cons_mem hm)
      refine ⟨y₀, hy₀, ?_⟩
      rw [om]
      exact hy0

/-! ### The monomials, and the chain as an elementary extension -/

lemma deriv_zpow_exp {τ η : E} (hτ0 : τ ≠ 0) (hτ : τ′ = η * τ) (j : ℤ) :
    (τ ^ j)′ = (j : E) * η * τ ^ j := by
  rw [Derivation.leibniz_zpow, hτ, zpow_sub_one₀ hτ0]
  simp only [zsmul_eq_mul, smul_eq_mul]
  have h1 : τ⁻¹ * τ = 1 := inv_mul_cancel₀ hτ0
  linear_combination ((j : E) * τ ^ j * η) * h1

lemma mon_deriv : ∀ l : List (E × E), Good F₁ l → ∀ m : List ℤ,
    (mon l m)′ = om l m * mon l m
  | [], _, _ => by simp [mon, om]
  | _ :: _, _, [] => by simp [mon, om]
  | p :: l, hG, j :: m => by
    have hG' : Good F₁ l := fun q hq ↦ hG q (List.mem_cons_of_mem _ hq)
    obtain ⟨hτ0, hτ, -, -⟩ := hG p List.mem_cons_self
    rw [mon, om, Derivation.leibniz, deriv_zpow_exp hτ0 hτ, mon_deriv l hG' m]
    simp only [smul_eq_mul]
    ring

lemma mon_ne_zero : ∀ l : List (E × E), Good F₁ l → ∀ m : List ℤ, mon l m ≠ 0
  | [], _, _ => by simp [mon]
  | _ :: _, _, [] => by simp [mon]
  | p :: l, hG, j :: m => by
    have hG' : Good F₁ l := fun q hq ↦ hG q (List.mem_cons_of_mem _ hq)
    rw [mon]
    exact mul_ne_zero (zpow_ne_zero _ (hG p List.mem_cons_self).1) (mon_ne_zero l hG' m)

lemma mon_zero : ∀ l : List (E × E), mon l (List.replicate l.length 0) = 1
  | [] => by simp [mon]
  | p :: l => by
    rw [List.length_cons, List.replicate_succ, mon, zpow_zero, one_mul, mon_zero l]

/-- The chain is inside an elementary tower over `F₁`. -/
theorem chain_isElementary (hF : DerivClosed F₁) :
    letI := differentialOfDerivClosed hF
    ∀ l : List (E × E), Good F₁ l →
      ∃ N : IntermediateField F₁ E, IsElementaryTower N ∧ ∀ z ∈ chain F₁ l, z ∈ N := by
  letI := differentialOfDerivClosed hF
  intro l
  induction l with
  | nil =>
    exact fun _ ↦ ⟨⊥, IsElementaryTower.base,
      fun z hz ↦ IntermediateField.mem_bot.mpr ⟨⟨z, hz⟩, rfl⟩⟩
  | cons p l ih =>
    intro hG
    have hG' : Good F₁ l := fun q hq ↦ hG q (List.mem_cons_of_mem _ hq)
    obtain ⟨N, hN, hmem⟩ := ih hG'
    obtain ⟨hτ0, hτ, -, b, hb, hbη⟩ := hG p List.mem_cons_self
    refine ⟨N ⊔ F₁⟮p.1⟯, IsElementaryTower.adjoin N p.1 hN
      (Or.inr (Or.inr ⟨hτ0, b, hmem b (le_chain l hb), ?_⟩)), ?_⟩
    · rw [logDeriv, hτ, mul_div_assoc, div_self hτ0, mul_one, hbη]
    · have hle : chain F₁ l ⊔ C⟮p.1⟯ ≤ (N ⊔ F₁⟮p.1⟯).restrictScalars C := by
        refine sup_le (fun w hw ↦ ?_) ?_
        · exact (le_sup_left : N ≤ N ⊔ F₁⟮p.1⟯) (hmem w hw)
        · rw [IntermediateField.adjoin_le_iff]
          intro w hw
          rw [Set.mem_singleton_iff.mp hw]
          exact (le_sup_right : F₁⟮p.1⟯ ≤ N ⊔ F₁⟮p.1⟯) (mem_adjoin_simple_self F₁ p.1)
      exact fun z hz ↦ hle hz

/-- The chain is carried by a homomorphism into the chain of the images. -/
theorem chain_map {C' E' : Type*} [Field C'] [Field E'] [CharZero E'] [Algebra C' E']
    [Differential C'] [Differential E'] [DifferentialAlgebra C' E'] (ψ : E →+* E')
    (F₁ : IntermediateField C E) (F₁' : IntermediateField C' E')
    (hbase : ∀ z ∈ F₁, ψ z ∈ F₁') (hC : ∀ c : C, ψ (algebraMap C E c) ∈ F₁') :
    ∀ (l : List (E × E)) (z : E), z ∈ chain F₁ l →
      ψ z ∈ chain F₁' (l.map fun p ↦ (ψ p.1, ψ p.2))
  | [], z, hz => hbase z hz
  | p :: l, z, hz => by
    let R : IntermediateField C' E' := chain F₁' ((p :: l).map fun p ↦ (ψ p.1, ψ p.2))
    let K : IntermediateField C E :=
      { carrier := {w | ψ w ∈ R}
        mul_mem' := fun {a b} (ha : ψ a ∈ R) (hb : ψ b ∈ R) ↦
          show ψ (a * b) ∈ R by rw [map_mul]; exact mul_mem ha hb
        one_mem' := show ψ 1 ∈ R by rw [map_one]; exact one_mem _
        add_mem' := fun {a b} (ha : ψ a ∈ R) (hb : ψ b ∈ R) ↦
          show ψ (a + b) ∈ R by rw [map_add]; exact add_mem ha hb
        zero_mem' := show ψ 0 ∈ R by rw [map_zero]; exact zero_mem _
        algebraMap_mem' := fun c ↦ show ψ (algebraMap C E c) ∈ R from le_chain _ (hC c)
        inv_mem' := fun a (ha : ψ a ∈ R) ↦
          show ψ a⁻¹ ∈ R by rw [map_inv₀]; exact inv_mem ha }
    have hle : chain F₁ l ⊔ C⟮p.1⟯ ≤ K := by
      refine sup_le (fun w hw ↦ ?_) ?_
      · exact (le_sup_left : chain F₁' (l.map fun p ↦ (ψ p.1, ψ p.2)) ≤
          chain F₁' (l.map fun p ↦ (ψ p.1, ψ p.2)) ⊔ C'⟮ψ p.1⟯)
          (chain_map ψ F₁ F₁' hbase hC l w hw)
      · rw [IntermediateField.adjoin_le_iff]
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        exact (le_sup_right : C'⟮ψ p.1⟯ ≤
          chain F₁' (l.map fun p ↦ (ψ p.1, ψ p.2)) ⊔ C'⟮ψ p.1⟯)
          (mem_adjoin_simple_self C' (ψ p.1))
    exact hle hz

end Chain

end RTB240
