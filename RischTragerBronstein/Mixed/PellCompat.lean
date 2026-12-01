import RischTragerBronstein.Mixed.PellManin
import Mathlib.RingTheory.Coprime.Basic

/-!
# The compatibility of two derivations on a Pell equation, without square roots

For `U = p + q θ`, `θ² = A`, `K = p² − A q²` and a derivation `d`,
`dU/U = dK/(2K) + W_d/(2 θ K)` with `W_d = 2A (p·dq − dp·q) + p q·dA` (`PellManin.pell_logDeriv`).
For two commuting derivations the equation `d₂(d₁U/U) = d₁(d₂U/U)` is, after clearing `θ`,

  `2 A K · d₂ W₁ − W₁ (d₂A · K + 2 A · d₂K) = 2 A K · d₁ W₂ − W₂ (d₁A · K + 2 A · d₁K)`,

an identity in any commutative ring (**`pell_compat_ring`**, by `ring`): no field and no `θ`
are needed. **`Wd_dvd`**: if `K = k E`, `dK · T = K · u` (the logarithmic derivative of `K` has
denominator `T`) and `q` is coprime to `E`, then `E ∣ W_d · T` — the polynomials `Q = W_δ/(2K)`
and `S = W_∂ T/(2K)` of the Manin certificate exist.
-/

namespace PellManin

variable {R : Type*} [CommRing R]

/-- `W_d = 2A (p·dq − dp·q) + p q·dA`: `2 θ K` times the `1/θ`-part of `dU/U`. -/
def Wd (d : Derivation ℤ R R) (p q A : R) : R :=
  A * (p * d q - d p * q) + A * (p * d q - d p * q) + p * q * d A

lemma q_mul_Wd (d : Derivation ℤ R R) (p q A : R) :
    q * Wd d p q A = 2 * d p * (p * p - A * (q * q)) - p * d (p * p - A * (q * q)) := by
  simp only [Wd, map_sub, Derivation.leibniz, smul_eq_mul]
  ring

/-- **The compatibility equation, in a commutative ring.** -/
theorem pell_compat_ring (d₁ d₂ : Derivation ℤ R R) (hc : ∀ z, d₂ (d₁ z) = d₁ (d₂ z))
    (p q A : R) :
    2 * A * (p * p - A * (q * q)) * d₂ (Wd d₁ p q A) -
        Wd d₁ p q A * (d₂ A * (p * p - A * (q * q)) + 2 * A * d₂ (p * p - A * (q * q))) =
      2 * A * (p * p - A * (q * q)) * d₁ (Wd d₂ p q A) -
        Wd d₂ p q A * (d₁ A * (p * p - A * (q * q)) + 2 * A * d₁ (p * p - A * (q * q))) := by
  simp only [Wd, map_add, map_sub, Derivation.leibniz, smul_eq_mul, hc p, hc q, hc A]
  ring

/-- **Divisibility of `W_d`**: with `K = p² − A q² = k E`, `dK · T = K · u` and `q` coprime to
`E`, `E` divides `W_d · T`. -/
theorem Wd_dvd (d : Derivation ℤ R R) (p q A k E T u : R)
    (hK : p * p - A * (q * q) = k * E)
    (hdK : d (p * p - A * (q * q)) * T = (p * p - A * (q * q)) * u) (hcop : IsCoprime E q) :
    E ∣ Wd d p q A * T := by
  have h1 : q * (Wd d p q A * T) = E * (k * (2 * d p * T - p * u)) := by
    rw [← mul_assoc, q_mul_Wd, sub_mul, mul_assoc p, hdK, hK]
    ring
  exact hcop.dvd_of_dvd_mul_left ⟨_, h1⟩

end PellManin
