import RischTragerBronstein.Algebraic.NumField
import RischTragerBronstein.Computable.IntegrateExpExpZ

/-!
# Rational elements of a number field, and exponents independent over `ℤ`

`NFC.ratTest c`: is `c ∈ ℚ[θ]/(M)` the image of a rational number? It accepts every rational
number (`ratTest_ratCast`), which is what `Tower.expIndZCheck` needs: over `K = ℚ[θ]/(M)`,
`Tower.expIndZNF a₁ a = true` certifies that `a₁′` and `a′` have no non-trivial integer relation
(`expIndZNF_sound`), e.g. `a₁ = x`, `a = i x` over `ℚ(i)`. With `integrateExpExp_decidesZ` this
decides `ℚ(i)(x)(eˣ)(e^{ix})`, the field of the rational expressions in `x`, `eˣ`, `sin x`,
`cos x`.
-/

open Polynomial CPoly

namespace NFC

variable (M : CPoly ℚ) [hM : Fact (Irreducible (toPoly M))]

/-- Is `c` a rational number? -/
def ratTest (c : NF M) : Bool := decide (c = ((c.1.getD 0 0 : ℚ) : NF M))

lemma ratTest_ratCast (q : ℚ) : ratTest M ((q : ℚ) : NF M) = true := by
  have hdeg : (toPoly ([q] : CPoly ℚ)).degree < (toPoly M).degree := by
    have h1 : (toPoly ([q] : CPoly ℚ)).degree ≤ 0 := by
      simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero]
      exact degree_C_le
    have h2 : 0 < (toPoly M).degree := Polynomial.degree_pos_of_irreducible hM.out
    exact lt_of_le_of_lt h1 h2
  have hval : ((q : ℚ) : NF M).1.getD 0 0 = q := by
    change (norm M [q]).getD 0 0 = q
    rw [← coeff_toPoly, toPoly_norm_of_lt M _ hdeg]
    simp [toPoly_cons]
  rw [ratTest, hval]
  exact decide_eq_true rfl

end NFC

namespace Tower

variable (M : CPoly ℚ) [Fact (Irreducible (toPoly M))]

/-- **The certificate of `ℤ`-independence** over the number field `ℚ[θ]/(M)`. -/
def expIndZNF (a₁ a : CPoly (NFC.NF M)) : Bool := expIndZCheck (NFC.ratTest M) a₁ a

theorem expIndZNF_sound {a₁ a : CPoly (NFC.NF M)} (h : expIndZNF M a₁ a = true) :
    ExpIndZ a₁ a :=
  expIndZCheck_sound (NFC.ratTest M) (NFC.ratTest_ratCast M) h

end Tower
