import RischTragerBronstein.Mixed.RealModel

/-!
# Readings of compositions with inverse functions, for the real functions (a163)

The parser writes the hyperbolic functions and their inverses with `exp` and `log`
(`tanh u = (eᵘ − e⁻ᵘ)/(eᵘ + e⁻ᵘ)`, `atanh w = ½ log((1 + w)/(1 − w))`, `asinh w = log(w + √(w² + 1))`,
`acoth w = ½ log((w + 1)/(w − 1))`), and keeps `sin`, `cos` of an arctangent as trigonometric
functions of the argument `atan L`. In the semantics of `UE` (`Realizes`) a logarithm is any
solution of `L′ = a′/a`, so `atanh(tanh u)` is only `u` up to a constant there; for the real
functions it is `u` itself. These readings are identities of the real functions (`rv`, the real
logarithm, `Real.arctan`, the principal real roots), for every real `t`:

* `atanhTanh_rv`: `atanh(tanh u) = u`; `asinhSinh_rv`: `asinh(sinh u) = u`;
  `acothCoth_rv`: `acoth(coth u) = u` (at `u = 0` both sides are `0` with Lean's `x/0 = 0` and
  `Real.log` of a negative number);
* `cosAt_rv`, `sinAt_rv`: `cos(k atan L) = Cₖ(L)/√(1 + L²)ᵏ`, `sin(k atan L) = Sₖ(L)/√(1 + L²)ᵏ`,
  `C₀ = 1`, `S₀ = 0`, `Cₖ₊₁ = Cₖ − L Sₖ`, `Sₖ₊₁ = Sₖ + L Cₖ` (the addition formulas, with
  `cos(atan L) = 1/√(1 + L²)`, `sin(atan L) = L/√(1 + L²)`);
* `tanHalf_rv`: `tan(atan(L)/2) = (√(1 + L²) − 1)/L` (both sides `0` at `L = 0`).

The decision of the read expression is then a decision for the input as a real function.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace Uni

namespace RM

open UE

/-- `exp u − exp(−u)` as the parser writes it. -/
def emU (u : UE) : UE := .add (.exp u) (.neg (.exp (.neg u)))

/-- `exp u + exp(−u)`. -/
def epU (u : UE) : UE := .add (.exp u) (.exp (.neg u))

/-- `tanh u`. -/
def thU (u : UE) : UE := .mul (emU u) (.inv (epU u))

/-- `sinh u`. -/
def shU (u : UE) : UE := .mul (.cst (1 / 2)) (emU u)

/-- `coth u`. -/
def cthU (u : UE) : UE := .mul (epU u) (.inv (emU u))

/-- `atanh w`. -/
def atanhU (w : UE) : UE :=
  .mul (.cst (1 / 2)) (.log (.mul (.add (.cst 1) w) (.inv (.add (.cst 1) (.neg w)))))

/-- `asinh w`. -/
def asinhU (w : UE) : UE := .log (.add w (.root 2 (.add (.mul w w) (.cst 1))))

/-- `acoth w`. -/
def acothU (w : UE) : UE :=
  .mul (.cst (1 / 2)) (.log (.mul (.add w (.cst 1)) (.inv (.add w (.cst (-1))))))

lemma rv_emU (u : UE) (t : ℝ) :
    rv (emU u) t = Real.exp (rv u t) - (Real.exp (rv u t))⁻¹ := by
  simp only [emU, rv, Pi.add_apply, Pi.neg_apply, Real.exp_neg]
  ring

lemma rv_epU (u : UE) (t : ℝ) :
    rv (epU u) t = Real.exp (rv u t) + (Real.exp (rv u t))⁻¹ := by
  simp only [epU, rv, Pi.add_apply, Pi.neg_apply, Real.exp_neg]

/-- **`atanh(tanh u) = u`** for the real functions. -/
theorem atanhTanh_rv (u : UE) (t : ℝ) : rv (atanhU (thU u)) t = rv u t := by
  have ha : 0 < Real.exp (rv u t) := Real.exp_pos _
  set a := Real.exp (rv u t) with hadef
  have hs : a + a⁻¹ ≠ 0 := by positivity
  have hkey : (1 + (a - a⁻¹) * (a + a⁻¹)⁻¹) * (1 + -((a - a⁻¹) * (a + a⁻¹)⁻¹))⁻¹ = a ^ 2 := by
    have h1 : 1 + -((a - a⁻¹) * (a + a⁻¹)⁻¹) = 2 * a⁻¹ / (a + a⁻¹) := by
      field_simp; ring
    rw [h1]
    field_simp
    ring
  simp only [atanhU, thU, rv, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply,
    rv_emU, rv_epU]
  push_cast
  rw [← hadef, hkey, Real.log_pow, hadef, Real.log_exp]
  push_cast
  ring

/-- **`acoth(coth u) = u`** for the real functions. -/
theorem acothCoth_rv (u : UE) (t : ℝ) : rv (acothU (cthU u)) t = rv u t := by
  simp only [acothU, cthU, rv, Pi.mul_apply, Pi.add_apply, Pi.inv_apply, rv_emU, rv_epU]
  push_cast
  have ha : 0 < Real.exp (rv u t) := Real.exp_pos _
  set a := Real.exp (rv u t) with hadef
  have ha0 : a ≠ 0 := ha.ne'
  by_cases hd : a ^ 2 - 1 = 0
  · -- `u = 0`
    have ha1 : a = 1 := by nlinarith
    have hu : rv u t = 0 := by rw [← Real.log_exp (rv u t), ← hadef, ha1, Real.log_one]
    rw [ha1, hu]
    norm_num
  · have hK : (a + a⁻¹) * (a - a⁻¹)⁻¹ = (a ^ 2 + 1) / (a ^ 2 - 1) := by
      have : a - a⁻¹ = (a ^ 2 - 1) / a := by field_simp
      rw [this]
      field_simp
    have hkey : ((a ^ 2 + 1) / (a ^ 2 - 1) + 1) * ((a ^ 2 + 1) / (a ^ 2 - 1) + -1)⁻¹ = a ^ 2 := by
      have h1 : (a ^ 2 + 1) / (a ^ 2 - 1) + -1 = 2 / (a ^ 2 - 1) := by
        field_simp; ring
      rw [h1]
      field_simp
      ring
    rw [hK, hkey, Real.log_pow, hadef, Real.log_exp]
    ring

/-- **`asinh(sinh u) = u`** for the real functions. -/
theorem asinhSinh_rv (u : UE) (t : ℝ) : rv (asinhU (shU u)) t = rv u t := by
  simp only [asinhU, shU, rv, Pi.mul_apply, Pi.add_apply, rv_emU]
  push_cast
  have ha : 0 < Real.exp (rv u t) := Real.exp_pos _
  set a := Real.exp (rv u t) with hadef
  have hc : 0 ≤ (a + a⁻¹) / 2 := by positivity
  have hsq : 1 / 2 * (a - a⁻¹) * (1 / 2 * (a - a⁻¹)) + 1 = ((a + a⁻¹) / 2) ^ 2 := by
    field_simp; ring
  have hr := Real.pow_rpow_inv_natCast hc (two_ne_zero (α := ℕ))
  push_cast at hr
  rw [hsq, hr]
  have : 1 / 2 * (a - a⁻¹) + (a + a⁻¹) / 2 = a := by ring
  rw [this, hadef, Real.log_exp]

/-! ### Sines and cosines of multiples of an arctangent -/

/-- `1 + L²`. -/
def oplU (L : UE) : UE := .add (.cst 1) (.mul L L)

/-- The numerators `(Cₖ, Sₖ)`. -/
def csN (L : UE) : ℕ → UE × UE
  | 0 => (.cst 1, .cst 0)
  | k + 1 => (.add (csN L k).1 (.neg (.mul L (csN L k).2)),
      .add (csN L k).2 (.mul L (csN L k).1))

/-- `√(1 + L²)ᵏ` as a product of square roots. -/
def rpowU (L : UE) : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul (rpowU L k) (.root 2 (oplU L))

/-- `cos(k atan L) = Cₖ/√(1 + L²)ᵏ`. -/
def cosAtU (k : ℕ) (L : UE) : UE := .mul (csN L k).1 (.inv (rpowU L k))

/-- `sin(k atan L) = Sₖ/√(1 + L²)ᵏ`. -/
def sinAtU (k : ℕ) (L : UE) : UE := .mul (csN L k).2 (.inv (rpowU L k))

lemma rv_root_opl (L : UE) (t : ℝ) :
    rv (.root 2 (oplU L)) t = √(1 + rv L t ^ 2) := by
  simp only [rv, oplU, Pi.add_apply, Pi.mul_apply]
  rw [Real.sqrt_eq_rpow]
  push_cast
  ring_nf

lemma rv_rpowU (L : UE) (t : ℝ) : ∀ k : ℕ, rv (rpowU L k) t = √(1 + rv L t ^ 2) ^ k
  | 0 => by simp [rpowU, rv]
  | k + 1 => by
    simp only [rpowU, rv, Pi.mul_apply]
    rw [rv_rpowU L t k, pow_succ]
    congr 1
    exact rv_root_opl L t

lemma csN_rv (L : UE) (t : ℝ) : ∀ k : ℕ,
    Real.cos (k * Real.arctan (rv L t)) * √(1 + rv L t ^ 2) ^ k = rv (csN L k).1 t ∧
    Real.sin (k * Real.arctan (rv L t)) * √(1 + rv L t ^ 2) ^ k = rv (csN L k).2 t
  | 0 => by simp [csN, rv]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := csN_rv L t k
    set y := rv L t
    set s := √(1 + y ^ 2) with hs
    have hs0 : s ≠ 0 := by rw [hs]; positivity
    have hc := Real.cos_arctan y
    have hsn := Real.sin_arctan y
    rw [← hs] at hc hsn
    have e1 : ((k + 1 : ℕ) : ℝ) * Real.arctan y = k * Real.arctan y + Real.arctan y := by
      push_cast; ring
    simp only [csN, rv, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
    rw [← h1, ← h2, e1, Real.cos_add, Real.sin_add, hc, hsn, pow_succ]
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- **`cos(k atan L)`** for the real functions. -/
theorem cosAt_rv (k : ℕ) (L : UE) (t : ℝ) :
    Real.cos (k * Real.arctan (rv L t)) = rv (cosAtU k L) t := by
  have hs0 : √(1 + rv L t ^ 2) ≠ 0 := by positivity
  simp only [cosAtU, rv, Pi.mul_apply, Pi.inv_apply, rv_rpowU]
  rw [← (csN_rv L t k).1]
  field_simp

/-- **`sin(k atan L)`** for the real functions. -/
theorem sinAt_rv (k : ℕ) (L : UE) (t : ℝ) :
    Real.sin (k * Real.arctan (rv L t)) = rv (sinAtU k L) t := by
  have hs0 : √(1 + rv L t ^ 2) ≠ 0 := by positivity
  simp only [sinAtU, rv, Pi.mul_apply, Pi.inv_apply, rv_rpowU]
  rw [← (csN_rv L t k).2]
  field_simp

/-- `(√(1 + L²) − 1)/L`. -/
def tanHalfU (L : UE) : UE := .mul (.add (.root 2 (oplU L)) (.cst (-1))) (.inv L)

lemma half_aux (h : ℝ) (hc : 0 < Real.cos h) (hs : Real.sin (2 * h) ≠ 0)
    (hc2 : Real.cos (2 * h) ≠ 0) :
    Real.sin h / Real.cos h =
      ((Real.cos (2 * h))⁻¹ + -1) * (Real.sin (2 * h) / Real.cos (2 * h))⁻¹ := by
  rw [Real.sin_two_mul] at hs ⊢
  rw [Real.cos_two_mul] at hc2 ⊢
  have hsin : Real.sin h ≠ 0 := by intro h0; apply hs; rw [h0]; ring
  have := Real.sin_sq_add_cos_sq h
  have e1 : ((2 * Real.cos h ^ 2 - 1)⁻¹ + -1) * (2 * Real.cos h ^ 2 - 1) =
      2 * Real.sin h ^ 2 := by
    rw [add_mul, inv_mul_cancel₀ hc2]
    linear_combination (-2) * this
  rw [inv_div, ← mul_div_assoc, e1]
  field_simp

/-- **`tan(atan(L)/2) = (√(1 + L²) − 1)/L`** for the real functions. -/
theorem tanHalf_rv (L : UE) (t : ℝ) :
    Real.tan (Real.arctan (rv L t) / 2) = rv (tanHalfU L) t := by
  have e0 : rv (tanHalfU L) t = (rv (.root 2 (oplU L)) t + -1) * (rv L t)⁻¹ := by
    simp [tanHalfU, rv]
  rw [e0, rv_root_opl]
  obtain ⟨y, hy⟩ : ∃ y, y = rv L t := ⟨_, rfl⟩
  rw [← hy]
  by_cases hy0 : y = 0
  · rw [hy0]; simp
  obtain ⟨h, hh⟩ : ∃ h, h = Real.arctan y / 2 := ⟨_, rfl⟩
  rw [← hh]
  have h2 : Real.arctan y = 2 * h := by rw [hh]; ring
  have hcos : 0 < Real.cos h := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have := Real.neg_pi_div_two_lt_arctan y
      rw [hh]; linarith [Real.pi_pos]
    · have := Real.arctan_lt_pi_div_two y
      rw [hh]; linarith [Real.pi_pos]
  have hc2 : 0 < Real.cos (Real.arctan y) := Real.cos_arctan_pos y
  have hs : √(1 + y ^ 2) = (Real.cos (Real.arctan y))⁻¹ := by
    rw [Real.cos_arctan]; simp
  have hyt : y = Real.sin (Real.arctan y) / Real.cos (Real.arctan y) := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hsy : Real.sin (Real.arctan y) ≠ 0 := by
    intro h0; apply hy0; rw [hyt, h0, zero_div]
  rw [h2] at hc2 hsy hyt
  rw [hs, Real.tan_eq_sin_div_cos]
  calc Real.sin h / Real.cos h
      = ((Real.cos (2 * h))⁻¹ + -1) * (Real.sin (2 * h) / Real.cos (2 * h))⁻¹ :=
        half_aux h hcos hsy hc2.ne'
    _ = ((Real.cos (Real.arctan y))⁻¹ + -1) * y⁻¹ := by rw [h2, ← hyt]

end RM

end Uni
