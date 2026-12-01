import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Pell equations and two commuting derivations: the algebra behind a Manin map on divisors

On a hyperelliptic curve `θ² = A(t)` over a differential field `(F, δ)`, a relation
`N (P − ιP) + μ (P₊ − P₋) ∼ 0` between classes of points with constant abscissae is a function
`U = p + q θ`, `p, q ∈ F̄[t]`, with `p² − A q² = κ (t − c)^{2N} t^{2μ}` (a Pell equation). The two
derivations `∂ = d/dt` and `δ` (coefficientwise, `δ t = 0`) of `F̄(t)(θ)` commute, so
`δ(∂U/U) = ∂(δU/U)`. This file proves the identities that turn this into a linear system for
polynomials (`agents/a53/PLAN.md`, session 2):

* `pell_deriv`: for any derivation `d`, with `K = p² − A q²`,
  `q (2A (p·dq − dp·q) + p q·dA) = 2 dp·K − p·dK`;
* `pell_logDeriv_mul`, `pell_logDeriv`: `dU/U = (dK·qθ + 2 dp·K − p·dK)/(2 q θ K)`, i.e.
  `dU/U = dK/(2K) + ((dp − p·dK/(2K))/q)/θ`: the logarithmic derivative of `U` is its norm part
  plus `1/θ` times a quantity computed from `p`, `q`, `K` alone;
* `logDeriv_comm`: `d₂(d₁U/U) = d₁(d₂U/U)` for commuting derivations;
* `pell_compat`: the compatibility equation between the two expressions.

Nothing here mentions curves, places or orders: the statements are identities in a commutative
ring or a field.
-/

namespace PellManin

section Ring

variable {R : Type*} [CommRing R] (d : Derivation ℤ R R)

/-- The derivative of the Pell form `K = p² − A q²`. -/
lemma deriv_pell (p q A : R) :
    d (p ^ 2 - A * q ^ 2) = 2 * p * d p - (q ^ 2 * d A + 2 * A * q * d q) := by
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- **The Pell identity for a derivation**: with `K = p² − A q²`,
`q (2A (p·dq − dp·q) + p q·dA) = 2 dp·K − p·dK`. -/
theorem pell_deriv (p q A : R) :
    q * (2 * A * (p * d q - d p * q) + p * q * d A) =
      2 * d p * (p ^ 2 - A * q ^ 2) - p * d (p ^ 2 - A * q ^ 2) := by
  rw [deriv_pell]
  ring

/-- **The logarithmic derivative of `U = p + q θ`, cross-multiplied**: with
`K = p² − θ² q²`, `dU · (2 q θ K) = U · (dK · qθ + 2 dp · K − p · dK)`. -/
theorem pell_logDeriv_mul (p q θ : R) :
    d (p + q * θ) * (2 * q * θ * (p ^ 2 - θ ^ 2 * q ^ 2)) =
      (p + q * θ) * (d (p ^ 2 - θ ^ 2 * q ^ 2) * (q * θ) + 2 * d p * (p ^ 2 - θ ^ 2 * q ^ 2) -
        p * d (p ^ 2 - θ ^ 2 * q ^ 2)) := by
  rw [deriv_pell]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end Ring

section Field

variable {M : Type*} [Field M] [CharZero M]

/-- **The logarithmic derivative of `U = p + q θ`**, `θ² = A`, `K = p² − A q² ≠ 0`:
`dU/U = (dK · qθ + 2 dp · K − p · dK)/(2 q θ K)`. -/
theorem pell_logDeriv (d : Derivation ℤ M M) (p q A θ : M) (hθ : θ ^ 2 = A) (hθ0 : θ ≠ 0)
    (hq : q ≠ 0) (hK : p ^ 2 - A * q ^ 2 ≠ 0) :
    d (p + q * θ) / (p + q * θ) =
      (d (p ^ 2 - A * q ^ 2) * (q * θ) + 2 * d p * (p ^ 2 - A * q ^ 2) -
        p * d (p ^ 2 - A * q ^ 2)) / (2 * q * θ * (p ^ 2 - A * q ^ 2)) := by
  subst hθ
  have hU : p + q * θ ≠ 0 := by
    intro h0
    apply hK
    have : p ^ 2 - θ ^ 2 * q ^ 2 = (p + q * θ) * (p - q * θ) := by ring
    rw [this, h0, zero_mul]
  have hD : 2 * q * θ * (p ^ 2 - θ ^ 2 * q ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hq) hθ0) hK
  rw [div_eq_div_iff hU hD]
  rw [pell_logDeriv_mul d p q θ, mul_comm]

/-- Logarithmic derivatives for two commuting derivations: `d₂(d₁U/U) = d₁(d₂U/U)`. -/
theorem logDeriv_comm (d₁ d₂ : Derivation ℤ M M) (hc : ∀ z, d₂ (d₁ z) = d₁ (d₂ z))
    (U : M) : d₂ (d₁ U / U) = d₁ (d₂ U / U) := by
  rw [Derivation.leibniz_div, Derivation.leibniz_div, hc U]
  simp only [smul_eq_mul]
  ring

/-- **The compatibility equation** for `U = p + q θ`, `θ² = A`: the two expressions of
`pell_logDeriv`, for commuting derivations `d₁`, `d₂`, satisfy `d₂(expr₁) = d₁(expr₂)`. With
`d₁ = d/dt`, `d₂ = δ` and `K = κ (t − c)^{2N} t^{2μ}` this is the linear system of the Manin
certificate. -/
theorem pell_compat (d₁ d₂ : Derivation ℤ M M) (hc : ∀ z, d₂ (d₁ z) = d₁ (d₂ z))
    (p q A θ : M) (hθ : θ ^ 2 = A) (hθ0 : θ ≠ 0) (hq : q ≠ 0) (hK : p ^ 2 - A * q ^ 2 ≠ 0) :
    d₂ ((d₁ (p ^ 2 - A * q ^ 2) * (q * θ) + 2 * d₁ p * (p ^ 2 - A * q ^ 2) -
        p * d₁ (p ^ 2 - A * q ^ 2)) / (2 * q * θ * (p ^ 2 - A * q ^ 2))) =
      d₁ ((d₂ (p ^ 2 - A * q ^ 2) * (q * θ) + 2 * d₂ p * (p ^ 2 - A * q ^ 2) -
        p * d₂ (p ^ 2 - A * q ^ 2)) / (2 * q * θ * (p ^ 2 - A * q ^ 2))) := by
  rw [← pell_logDeriv d₁ p q A θ hθ hθ0 hq hK, ← pell_logDeriv d₂ p q A θ hθ hθ0 hq hK]
  exact logDeriv_comm d₁ d₂ hc _

end Field

end PellManin
