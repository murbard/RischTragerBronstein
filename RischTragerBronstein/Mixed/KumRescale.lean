import RischTragerBronstein.Mixed.KumPoles
import RischTragerBronstein.Mixed.KumFast
import RischTragerBronstein.Mixed.KumAnti
import RischTragerBronstein.Elementary.Rescale

/-!
# Decisions on a radical curve for a rescaled derivation

Let `(L, ∂)` be a differential field and `c ≠ 0`. A realization `T` of the curve `yⁿ = p(u)` in
`(L, c ∂)` is a pair `u`, `y` with `c ∂u = 1`, `yⁿ = p(u)`. If `e'`, `e`, `ec` are expressions in
`u`, `y` with `e' = ec · e` on the curve (the zero test `zeroE`) and `⟦ec⟧ = c`, then a decision
for `⟦e'⟧` in `(L, c ∂)` is a decision for `⟦e⟧` in `(L, ∂)` (`kum_rescale`,
`hasElementaryIntegral_rescale_iff`).

`kumFast_rescale_spec`, `kumSupPts_rescale_spec`, `kumSupMob_rescale_spec`,
`kumHypPts_rescale_spec`, `kumHypMob_rescale_spec`: the decisions on the expression tree,
composed with it.

With `u = tan(x/2)`, `c = 2/(1 + u²)` (`∂ = d/dx`), `sin x = 2u/(1 + u²)`,
`cos x = (1 − u²)/(1 + u²)`: `√(sin x)` is `y/(1 + u²)` with `y² = 2u(1 + u²)`, and
`∫ √(sin x) dx`, `∫ dx/√(1 + cos² x)` are decided in the field `C(tan(x/2), y)`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [CharZero Cc] [CharZero L] (dL : Differential L)

/-- **A decision for the derivation `c ∂` is a decision for `∂`.** -/
theorem kum_rescale (n : ℕ) (p : CPoly ℚ) (e' e ec : EE)
    (hchk : zeroE n p (ksOf (kumC n p) e') (EE.sub e' (EE.mul ec e)) = true)
    (c : L) (hc : c ≠ 0) :
    letI : Differential L := rescale dL c
    ∀ [DifferentialAlgebra Cc L] (T : MTower (kumC n p) (ksOf (kumC n p) e') Cc L),
      evE (kumC n p) T e'.nodesOf ec = c → ∀ ans : Bool,
      (ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e'.nodesOf e')) →
      (ans = true ↔ @HasElementaryIntegral L _ dL (evE (kumC n p) T e'.nodesOf e)) := by
  intro _ T hec ans h
  letI : Differential L := rescale dL c
  have hz := zeroE_spec n p _ hchk T e'.nodesOf
  simp only [EE.sub, evE] at hz
  have h2 : evE (kumC n p) T e'.nodesOf e' = c * evE (kumC n p) T e'.nodesOf e := by
    linear_combination hz + evE (kumC n p) T e'.nodesOf e * hec
  rw [h2] at h
  exact h.trans (hasElementaryIntegral_rescale_iff dL c _ hc)

/-- The residue-free class, for a rescaled derivation. -/
theorem kumFast_rescale_spec (n : ℕ) (p : CPoly ℚ) (e' e ec : EE) (ans : Bool)
    (h : kumFast n p e' = some ans)
    (hchk : zeroE n p (ksOf (kumC n p) e') (EE.sub e' (EE.mul ec e)) = true)
    (c : L) (hc : c ≠ 0) :
    letI : Differential L := rescale dL c
    ∀ [DifferentialAlgebra Cc L] (T : MTower (kumC n p) (ksOf (kumC n p) e') Cc L),
      (∀ z : L, z ∈ T.F 0) → evE (kumC n p) T e'.nodesOf ec = c →
      (ans = true ↔ @HasElementaryIntegral L _ dL (evE (kumC n p) T e'.nodesOf e)) := by
  intro _ T hgen hec
  letI : Differential L := rescale dL c
  exact kum_rescale dL n p e' e ec hchk c hc T hec ans (kumFast_spec n p e' ans h T hgen).symm

/-- Poles at points over a number field, for a rescaled derivation. -/
theorem kumSupPts_rescale_spec (M p : CPoly ℚ) (n : ℕ) (e' e ec : EE) (B : ℕ) (ans : Bool)
    (h : kumSupPts M p n e' B = some ans)
    (hchk : zeroE n p (ksOf (kumC n p) e') (EE.sub e' (EE.mul ec e)) = true)
    (c : L) (hc : c ≠ 0) :
    letI : Differential L := rescale dL c
    ∀ [DifferentialAlgebra Cc L] (T : MTower (kumC n p) (ksOf (kumC n p) e') Cc L),
      T.n = 0 → (∀ z : L, z ∈ T.F 0) → evE (kumC n p) T e'.nodesOf ec = c →
      (ans = true ↔ @HasElementaryIntegral L _ dL (evE (kumC n p) T e'.nodesOf e)) := by
  intro _ T hn hgen hec
  letI : Differential L := rescale dL c
  exact kum_rescale dL n p e' e ec hchk c hc T hec ans (kumSupPts_spec M p n e' B ans h T hn hgen)

/-- The same after a Möbius change of variable, for a rescaled derivation. -/
theorem kumSupMob_rescale_spec (M e₀ p : CPoly ℚ) (n : ℕ) (e' e ec : EE) (B : ℕ) (ans : Bool)
    (h : kumSupMob M e₀ p n e' B = some ans)
    (hchk : zeroE n p (ksOf (kumC n p) e') (EE.sub e' (EE.mul ec e)) = true)
    (c : L) (hc : c ≠ 0) :
    letI : Differential L := rescale dL c
    ∀ [DifferentialAlgebra Cc L] (T : MTower (kumC n p) (ksOf (kumC n p) e') Cc L),
      T.n = 0 → (∀ z : L, z ∈ T.F 0) → evE (kumC n p) T e'.nodesOf ec = c →
      (ans = true ↔ @HasElementaryIntegral L _ dL (evE (kumC n p) T e'.nodesOf e)) := by
  intro _ T hn hgen hec
  letI : Differential L := rescale dL c
  exact kum_rescale dL n p e' e ec hchk c hc T hec ans
    (kumSupMob_spec M e₀ p n e' B ans h T hn hgen)

/-- `y² = p(u)` of odd degree, for a rescaled derivation. -/
theorem kumHypPts_rescale_spec (M p : CPoly ℚ) (e' e ec : EE) (B : ℕ) (ans : Bool)
    (h : kumHypPts M p e' B = some ans)
    (hchk : zeroE 2 p (ksOf (kumC 2 p) e') (EE.sub e' (EE.mul ec e)) = true)
    (c : L) (hc : c ≠ 0) :
    letI : Differential L := rescale dL c
    ∀ [DifferentialAlgebra Cc L] (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e') Cc L),
      T.n = 0 → (∀ z : L, z ∈ T.F 0) → evE (kumC 2 p) T e'.nodesOf ec = c →
      (ans = true ↔ @HasElementaryIntegral L _ dL (evE (kumC 2 p) T e'.nodesOf e)) := by
  intro _ T hn hgen hec
  letI : Differential L := rescale dL c
  exact kum_rescale dL 2 p e' e ec hchk c hc T hec ans (kumHypPts_spec M p e' B ans h T hn hgen)

/-- `y² = p(u)` of even degree, for a rescaled derivation. -/
theorem kumHypMob_rescale_spec (M e₀ p : CPoly ℚ) (e' e ec : EE) (B : ℕ) (ans : Bool)
    (h : kumHypMob M e₀ p e' B = some ans)
    (hchk : zeroE 2 p (ksOf (kumC 2 p) e') (EE.sub e' (EE.mul ec e)) = true)
    (c : L) (hc : c ≠ 0) :
    letI : Differential L := rescale dL c
    ∀ [DifferentialAlgebra Cc L] (T : MTower (kumC 2 p) (ksOf (kumC 2 p) e') Cc L),
      T.n = 0 → (∀ z : L, z ∈ T.F 0) → evE (kumC 2 p) T e'.nodesOf ec = c →
      (ans = true ↔ @HasElementaryIntegral L _ dL (evE (kumC 2 p) T e'.nodesOf e)) := by
  intro _ T hn hgen hec
  letI : Differential L := rescale dL c
  exact kum_rescale dL 2 p e' e ec hchk c hc T hec ans
    (kumHypMob_spec M e₀ p e' B ans h T hn hgen)

end Curves.MT.Front
