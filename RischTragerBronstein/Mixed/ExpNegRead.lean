import RischTragerBronstein.Mixed.RealModel

/-!
# Readings of exponentials for the real functions (a169)

Identities of the real functions `RM.rv` behind two readings of the CLI (`CLI/Parse.lean`), at
every real point:

* `expNeg_rv`: `exp(−a) = 1/exp(a)` (`a169ExpNegText`). The parser writes `tanh u`, `sinh u`,
  `cosh u`, `sech u` with `exp(u)` and `exp(−u)`, two exponential nodes that the deciders of
  sines and cosines (`vDecideX`, `subTXG`) do not relate; with `exp(−u) = 1/exp(u)` the
  expression has the one node `exp(u)` (`(1 − tanh(sin w)²) cos w`). The counterpart, beside
  sines and cosines, of a155's `a155ExpInvText` (`Uni.expInv_real`).
* `expAddG_rv`: `exp(a + b) = exp(a) exp(b)`, and `rootExpG_rv`: `root(n, exp(b) a) =
  exp(b/n) root(n, a)` where `a ≥ 0` (`a169RootExpText`: `√(eˣ + e^{x/2+1}) =
  e^{x/4+1/2} √(e^{x/2−1} + 1)`, the exponential factor of a radicand taken out; a158's
  `rootExp_rv` for an exponential of any argument).

No axiom: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Uni

namespace RM

open UE

/-- **`exp(−a) = 1/exp(a)`** for the real functions, at every real point. -/
theorem expNeg_rv (a : UE) (t : ℝ) : rv (.exp (.neg a)) t = rv (.inv (.exp a)) t := by
  change Real.exp (-rv a t) = (Real.exp (rv a t))⁻¹
  exact Real.exp_neg _

/-- **`exp(a + b) = exp(a) exp(b)`** for the real functions, at every real point. -/
theorem expAddG_rv (a b : UE) (t : ℝ) :
    rv (.exp (.add a b)) t = rv (.mul (.exp a) (.exp b)) t := by
  change Real.exp (rv a t + rv b t) = Real.exp (rv a t) * Real.exp (rv b t)
  exact Real.exp_add _ _

/-- **`root(n, exp(b) a) = exp(b/n) root(n, a)` where `a ≥ 0`** for the real functions (the
real principal root `rpow`). -/
theorem rootExpG_rv (n : ℕ) (b a : UE) (t : ℝ) (ha : 0 ≤ rv a t) :
    rv (.root n (.mul (.exp b) a)) t = rv (.mul (.exp (.mul (.cst (1 / n)) b)) (.root n a)) t := by
  change (Real.exp (rv b t) * rv a t) ^ ((n : ℝ)⁻¹) =
    Real.exp (((1 / n : ℚ) : ℝ) * rv b t) * rv a t ^ ((n : ℝ)⁻¹)
  rw [Real.mul_rpow (Real.exp_pos _).le ha, ← Real.exp_mul]
  congr 2
  push_cast
  ring

end RM

end Uni
