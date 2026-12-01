import RischTragerBronstein.Mixed.PellCompat
import RischTragerBronstein.Differential.Monomial

/-!
# The linear identity of the Manin certificate

Over a differential field `(K, δ)`, the polynomial ring `K[X]` has the two commuting derivations
`dX = d/dX` and `dC = δ` on the coefficients (`dC X = 0`). For Pell data
`p² − A q² = κ E`, with `δ E = 0`, `E′ T = E u` (`T` the radical of `E`, `δ T = 0`) and `q`
coprime to `E`, **`pell_linear`** gives polynomials `S₂`, `Q₁` with

  `2 A · δS₂ − S₂ · δA = T (2 A · Q₁′ − Q₁ · A′)`,   `q S₂ = 2 p′ T − p u`.

(`S₂ = W_∂ T/K`, `Q₁ = W_δ/K`; `PellManin.pell_compat_ring`, `Wd_dvd`.) The first equation is
linear in the coefficients of `S₂`, `Q₁` and `δS₂`; the second gives the values of `S₂` at the
roots of `T`. This is the input of the certificate of `agents/a53/PLAN.md` (session 4).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace PellManin

variable {K : Type*} [Field K] [CharZero K] [Differential K]

/-- `d/dX` as a derivation of `K[X]` over `ℤ`. -/
noncomputable def dX : Derivation ℤ K[X] K[X] :=
  Derivation.mk' ((derivative : K[X] →ₗ[K] K[X]).restrictScalars ℤ) fun a b ↦ by
    change derivative (a * b) = a • derivative b + b • derivative a
    rw [derivative_mul, smul_eq_mul, smul_eq_mul]
    ring

lemma dX_apply (z : K[X]) : dX z = derivative z := rfl

/-- The derivation of the coefficients, `X ↦ 0`. -/
noncomputable def dC : Derivation ℤ K[X] K[X] := implicitDeriv (0 : K[X])

lemma dC_C (a : K) : dC (C a) = C a′ := implicitDeriv_C 0 a

lemma dC_X : dC (X : K[X]) = 0 := implicitDeriv_X 0

lemma dC_X_pow (n : ℕ) : dC ((X : K[X]) ^ n) = 0 := by
  rw [Derivation.leibniz_pow, dC_X, smul_zero, smul_zero]

/-- The two derivations commute. -/
lemma dC_dX (z : K[X]) : dC (dX z) = dX (dC z) := by
  induction z using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, dX_apply, derivative_C_mul_X_pow, Derivation.leibniz,
      Derivation.leibniz, dC_X_pow, dC_X_pow, dC_C, dC_C, dX_apply]
    simp only [smul_eq_mul, mul_zero, zero_add]
    rw [mul_comm (X ^ n) (C a′), derivative_C_mul_X_pow, Derivation.leibniz,
      Derivation.map_natCast, mul_comm (X ^ (n - 1))]
    simp only [smul_eq_mul, mul_zero, zero_add, C_mul, map_natCast]
    ring

/-- **The linear identity** for Pell data `p² − A q² = κ E`. -/
theorem pell_linear (A p q E T u : K[X]) (κ : K) (hκ : κ ≠ 0)
    (hK : p * p - A * (q * q) = C κ * E) (hE0 : E ≠ 0) (hδE : dC E = 0) (hδT : dC T = 0)
    (hE' : derivative E * T = E * u) (hcop : IsCoprime E q) :
    ∃ S₂ Q₁ : K[X], Wd dX p q A * T = (p * p - A * (q * q)) * S₂ ∧
      Wd dC p q A = (p * p - A * (q * q)) * Q₁ ∧
      2 * A * dC S₂ - S₂ * dC A = T * (2 * A * derivative Q₁ - Q₁ * derivative A) ∧
      q * S₂ = 2 * derivative p * T - p * u := by
  set N := p * p - A * (q * q) with hN
  have hN0 : N ≠ 0 := by rw [hK]; exact mul_ne_zero (C_ne_zero.mpr hκ) hE0
  have hCκ : C κ * C κ⁻¹ = (1 : K[X]) := by rw [← C_mul, mul_inv_cancel₀ hκ, C_1]
  -- the `d/dX` instance
  have hdN1 : dX N * T = N * u := by
    rw [hK, Derivation.leibniz, dX_apply, dX_apply, derivative_C, smul_zero, add_zero,
      smul_eq_mul, mul_assoc, hE', mul_assoc]
  obtain ⟨s, hs⟩ := Wd_dvd dX p q A (C κ) E T u hK hdN1 hcop
  have hW1 : Wd dX p q A * T = N * (C κ⁻¹ * s) := by
    rw [hs, hK]
    linear_combination (-(E * s)) * hCκ
  -- the coefficient instance
  have hdN2 : dC N * C κ = N * C κ′ := by
    rw [hK, Derivation.leibniz, hδE, dC_C]
    simp only [smul_eq_mul, mul_zero, zero_add]
    ring
  obtain ⟨s', hs'⟩ := Wd_dvd dC p q A (C κ) E (C κ) (C κ′) hK hdN2 hcop
  have hW2 : Wd dC p q A = N * (C κ⁻¹ * C κ⁻¹ * s') := by
    rw [hK]
    linear_combination (C κ⁻¹) * hs' + (-(Wd dC p q A) - C κ⁻¹ * E * s') * hCκ
  set S₂ := C κ⁻¹ * s with hS₂
  set Q₁ := C κ⁻¹ * C κ⁻¹ * s' with hQ₁
  set W1 := Wd dX p q A with hW1def
  set W2 := Wd dC p q A with hW2def
  have h1 : dC W1 * T = dC N * S₂ + N * dC S₂ := by
    have := congrArg dC hW1
    rw [Derivation.leibniz, Derivation.leibniz, hδT] at this
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    linear_combination this
  have h2 : dX W2 = dX N * Q₁ + N * dX Q₁ := by
    have := congrArg dX hW2
    rw [Derivation.leibniz] at this
    simp only [smul_eq_mul] at this
    linear_combination this
  have hcompat := pell_compat_ring dX dC dC_dX p q A
  rw [← hN, ← hW1def, ← hW2def] at hcompat
  refine ⟨S₂, Q₁, hW1, hW2, ?_, ?_⟩
  · have key : N * N * (2 * A * dC S₂ - S₂ * dC A -
        T * (2 * A * derivative Q₁ - Q₁ * derivative A)) = 0 := by
      rw [← dX_apply Q₁, ← dX_apply A]
      linear_combination T * hcompat - 2 * A * N * h1 + (dC A * N + 2 * A * dC N) * hW1 +
        T * 2 * A * N * h2 - T * (dX A * N + 2 * A * dX N) * hW2
    have := (mul_eq_zero.mp key).resolve_left (mul_ne_zero hN0 hN0)
    exact sub_eq_zero.mp this
  · have hq := q_mul_Wd dX p q A
    rw [← hN, ← hW1def] at hq
    have key : N * (q * S₂ - (2 * derivative p * T - p * u)) = 0 := by
      rw [← dX_apply p]
      linear_combination T * hq - q * hW1 - p * hdN1
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hN0)

end PellManin
