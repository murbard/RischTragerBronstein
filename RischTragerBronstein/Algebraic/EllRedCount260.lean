import RischTragerBronstein.Algebraic.EllDecideNF
import RischTragerBronstein.Algebraic.EllQuadDecide

/-!
# (a260) The elliptic deciders over a field `K` at the computed torsion bound

`ellDecideK_spec`, `ellDecideADK_spec`, `ellDecideNF_spec` are stated for a torsion bound `N`
with `#E(𝔽_p) + 1 ≤ N` (`hN`); for a smaller `N` the procedures can answer `some false`
wrongly (`N = 0`). Here the bound is the computed one, `N = redCount p a b c + 1`
(`card_RedPts`), and the hypothesis `hN` disappears. The odd prime `p` of good reduction and the
embedding `K → ℚ_p` remain hypotheses.
-/

open Polynomial Differential

namespace EllQuad

open CPoly EllDV NFC

section K

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [QCoords K]
variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- `ellDecideK` at the bound `redCount p a b c + 1`: every answer is correct. -/
theorem ellDecideK_spec_redCount (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (a b c : ℤ) (hsq : Squarefree (X ^ 3 + C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)))
    (hy : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) (hgen : ∀ z : E, InHyp Kc x y z)
    (ι : K →+* Kc) (B : CPoly K) (pts : List (K × K × K)) (p0 : ℕ) [Fact p0.Prime]
    (hp02 : p0 ≠ 2) (hgood : goodRedMod p0 a b c) (φ : K →ₐ[ℚ] ℚ_[p0])
    (ans : Bool) (h : ellDecideK a b c B pts (redCount p0 a b c + 1) = some ans) :
    ans = true ↔ HasElementaryIntegral ((evF ι x B + (pts.map fun q ↦
      algebraMap Kc E (ι (q.2.2 * q.2.1)) / (x - algebraMap Kc E (ι q.1))).sum) / y) :=
  ellDecideK_spec hC hCall x y hx a b c hsq hy hgen ι B pts p0 hp02 hgood φ
    (redCount p0 a b c + 1) (by rw [Fintype.card_option, card_RedPts]) ans h

/-- `ellDecideADK` at the bound `redCount p a b c + 1`: every answer is correct. -/
theorem ellDecideADK_spec_redCount (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (a b c : ℤ) (hsq : Squarefree (X ^ 3 + C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)))
    (hy : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) (hgen : ∀ z : E, InHyp Kc x y z)
    (ι : K →+* Kc) (A D : CPoly ℚ) (pts : List (K × K)) (p0 : ℕ) [Fact p0.Prime]
    (hp02 : p0 ≠ 2) (hgood : goodRedMod p0 a b c) (φ : K →ₐ[ℚ] ℚ_[p0])
    (ans : Bool) (h : ellDecideADK a b c A D pts (redCount p0 a b c + 1) = some ans) :
    ans = true ↔ HasElementaryIntegral (aeval x (toPoly A) / (aeval x (toPoly D) * y)) :=
  ellDecideADK_spec hC hCall x y hx a b c hsq hy hgen ι A D pts p0 hp02 hgood φ
    (redCount p0 a b c + 1) (by rw [Fintype.card_option, card_RedPts]) ans h

end K

section NF

variable (f : CPoly ℚ) [hf : Fact (Irreducible (toPoly f))]
variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- `ellDecideNF` at the bound `redCount p a b c + 1`: every answer is correct. -/
theorem ellDecideNF_spec_redCount (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (a b c : ℤ) (hsq : Squarefree (X ^ 3 + C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)))
    (hy : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) (hgen : ∀ z : E, InHyp Kc x y z)
    (ι : NF f →+* Kc) (A D : CPoly ℚ) (p0 : ℕ) [Fact p0.Prime]
    (hp02 : p0 ≠ 2) (hgood : goodRedMod p0 a b c) (φ : NF f →ₐ[ℚ] ℚ_[p0])
    (ans : Bool) (h : ellDecideNF f a b c A D (redCount p0 a b c + 1) = some ans) :
    ans = true ↔ HasElementaryIntegral (aeval x (toPoly A) / (aeval x (toPoly D) * y)) :=
  ellDecideNF_spec f hC hCall x y hx a b c hsq hy hgen ι A D p0 hp02 hgood φ
    (redCount p0 a b c + 1) (by rw [Fintype.card_option, card_RedPts]) ans h

end NF

end EllQuad
