import RischTragerBronstein.Mixed.MonoModels
import RischTragerBronstein.Elementary.Rescale

/-!
# Checked antiderivatives for a rescaled derivation

`rad1_elementary_rescale`: `rad1_elementary` in the differential field `(L, c · ∂)`, followed by
`hasElementaryIntegral_rescale_iff`. The hypotheses are those of `rad1_elementary` for the
derivation `c · ∂`; the candidate is checked against `c · e`.

With `c = x` (`∂ = d/dx`): `u = log x` has `c u′ = 1`, `x` has `c x′ = x` (it is `exp u`), so a
radical `yⁿ = p(log x)` lives in the model `ℚ(u)(t)(y)`, `t = x`, `t′ = t`, whose derivation
polynomial has no denominator. `∫ dx/(x √(log² x + 1))`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace GenAnti

open CPoly Curves.LT

universe u

variable {L : Type u} [Field L] [dL : Differential L] [CharZero L]

/-- **A radical over one generator, for the derivation `c · ∂`.** -/
theorem rad1_elementary_rescale (c : L) (hc : c ≠ 0) :
    letI : Differential L := rescale dL c
    ∀ (x t y : L) (hx : x′ = 1) (w : GPoly (GFrac ℚ))
      (ht : t′ = (GPoly.toPoly (xMod x hx) w).eval t)
      (htr : ∀ p : GPoly (GFrac ℚ), (GPoly.toPoly (xMod x hx) p).eval t = 0 →
        GPoly.toPoly (xMod x hx) p = 0)
      (n : ℕ) (_ : 0 < n) (c' : GFrac (GFrac ℚ))
      (_ : y ^ n = (stepMod (xMod x hx) w t ht htr).sem c')
      (_ : ∀ p : GPoly (GFrac (GFrac ℚ)),
        (GPoly.toPoly (stepMod (xMod x hx) w t ht htr) p).natDegree < n →
        (GPoly.toPoly (stepMod (xMod x hx) w t ht htr) p).eval y = 0 →
        GPoly.toPoly (stepMod (xMod x hx) w t ht htr) p = 0)
      (A : GAnti) (e ec : ME), ec.ev (gR x t y) = c →
      gCheck ((O1.monomial w).algExt (radP (O1.monomial w) n c')) atomR A (.mul ec e) = true →
      @HasElementaryIntegral L _ dL (e.ev (gR x t y)) := by
  intro x t y hx w ht htr n hn c' hy hmin A e ec hec h
  have key := @rad1_elementary L _ (rescale dL c) _ x t y hx w ht htr n hn c' hy hmin A
    (.mul ec e) h
  rw [ME.ev, hec] at key
  exact (hasElementaryIntegral_rescale_iff dL c _ hc).mp key

end GenAnti
