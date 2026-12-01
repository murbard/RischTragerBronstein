import RischTragerBronstein.Mixed.KXMWExample
import RischTragerBronstein.Mixed.KXPellDecide

/-!
# Example: the Mordell–Weil exception in genus 2, decided by the algebraic Manin certificate

Tower `x`, `t = eˣ`; `θ² = A(t) = t⁵ − t + x²` (genus 2 over `ℚ(x)`), and the integrand
`θ / (x (t − 1))`, i.e.

  `∫ √(e⁵ˣ − eˣ + x²) / (x (eˣ − 1)) dx`.

`kxDecide` does not answer: the pole `t = 1` gives the point `(1, x)`, `A(0) = x²` gives
`P₊ = (0, x)`, and neither class is torsion. The certificate `w = (1,1,1,1,1,1−x²,…,1−x²)`,
`ν₁ = 2x` (`hchk5`; `cert5`: the certificate in every realization of the tower) excludes every
relation `N · Δ + μ · δ₀ ~ 0`, `N > 0`, `μ ∈ ℤ`. Hence **the integral is not elementary**
(`not_elementary_pell5`), on every realization of the tower. Every check is `decide +kernel`.
-/

namespace Curves.MT.KXEx

open Curves Curves.LT Curves.MT CPoly Sup Polynomial Differential Tower.NestM PellManin

/-- `A(t) = t⁵ − t + x²`. -/
def A5 : GPoly (LC 0) := [x2, cm1, c0, c0, c0, c1]

-- The Mordell–Weil case: `kxDecide` does not answer.
#guard kxDecide Fc ks lv 0 xc A5 Bmw 0 0 [c1] [17, 19, 23] 30 (fun _ ↦ 2) = none
-- The certificate found by the search.
#guard (pellSearch (MO Fc ks 0) (normC Fc 0) A5 2 c1).isSome
-- The whole check, as run by `kxDecidePell`.
#guard kxPellOK Fc ks lv 0 xc A5 Bmw 0 0 [c1]

set_option maxRecDepth 200000 in
lemma hsqc5 : GPoly.squarefreeCheck (MO Fc ks 0) A5 = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hdeg5 : degG (MO Fc ks 0) A5 = 5 := by decide +kernel

/-- `1 − x²`. -/
def w1 : GPoly (GFrac ℚ) := [([1, 0, -1], [1])]
/-- `2x`. -/
def nu5 : GPoly (GFrac ℚ) := [([0, 2], [1])]
/-- The weights `(1, 1, 1, 1, 1, 1 − x², 1 − x², 1 − x², 1 − x²)`. -/
def w5 : List (LC 0) := [c1, c1, c1, c1, c1, w1, w1, w1, w1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- **The algebraic Manin certificate**, kernel-checked. -/
lemma hchk5 : pellChk (MO Fc ks 0) A5 2 c1 nu5 w5 = true := by decide +kernel

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **The certificate holds in every realization**: for `A = t⁵ − t + x²` and the abscissa `1`. -/
theorem cert5 (T : MTower Fc ks Cc L) (hTm : T.Tr 0) :
    PellManin.Cert (GPoly.toPoly (T.MP 0 hTm) A5) 2 ((T.MP 0 hTm).sem c1) :=
  pellChk_sound (T.MP 0 hTm) A5 2 c1 nu5 w5 hchk5

set_option maxRecDepth 200000 in
lemma hok5 : kxOK Fc ks 0 A5 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hcst5 : kxConst Fc ks 0 xc A5 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hrep5 : kxRepOK Fc ks 0 xc A5 Bmw 0 0 [c1] = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma hz5 : kxZ Fc ks lv 0 A5 = some zz :=
  @of_decide_eq_true _ ((inferInstance : DecidableEq (Option (GPoly (GFrac ℚ))))
    (kxZ Fc ks lv 0 A5) (some zz)) (by decide +kernel)

/-- **`∫ √(e⁵ˣ − eˣ + x²) / (x (eˣ − 1)) dx` is not elementary** (the Mordell–Weil exception of
`kxDecide` in genus 2, decided by the algebraic Manin certificate `hchk5`). -/
theorem not_elementary_pell5 (T : MTower Fc ks Cc L) (hn : T.n = 1) (θ : L)
    (hθ : θ ^ 2 = T.evP 0 A5) (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F 1) {θ}) :
    ¬ HasElementaryIntegral (T.ev 1 ((Bmw, kxDen Fc ks 0 A5 0 0 [c1]) : LC 1) * θ) :=
  T.kx_not_elementary_pell hmonMW.1 hmonMW.2 0 hn hcertMW rfl A5 hsqc5 (by rw [hdeg5]; norm_num)
    (by rw [hdeg5]; norm_num) θ hθ hgen Bmw 0 0 [c1] hok5 hcst5 hrep5 zz hz5 rfl 2 hdeg5
    (fun E _ _ _ TE _ hTm q ↦ by
      have hq : (q : ℕ) = 0 := Nat.lt_one_iff.mp q.2
      rw [hq]
      exact cert5 TE hTm)

end Curves.MT.KXEx
