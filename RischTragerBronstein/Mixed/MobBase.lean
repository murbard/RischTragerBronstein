import RischTragerBronstein.Algebraic.SupMobComplete

/-!
# The quintic model of a sextic at a root, as a list (a118)

`mobC f e = rev((trim (f(x + e))).drop 1)`: for `f(e) = 0`, the curve `w² = t^{deg f} f(e + 1/t)`
(`t = 1/(x − e)`, `w = y t^{deg f/2}`) of a91's `mobData`. Its coefficients are those of the
Taylor expansion of `f` at `e`, read backwards (`mobC_coeff`), which is how the reduction of the
model at a `p`-adic root is computed from the reduction of `f` at a root modulo `p`.

* `mobC`, `toPoly_mapK`, **`mobC_coeff`**.
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac

namespace Sup

section Model

variable {F₀ : Type*} [Field F₀] [DecidableEq F₀]

/-- The quintic model of `f` at a root `e` (a91's `mobData` curve). -/
def mobC (f : CPoly F₀) (e : F₀) : CPoly F₀ := ((trim (shiftPoly f e)).drop 1).reverse

lemma toPoly_mapK {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : CPoly R) :
    toPoly (p.map φ) = (toPoly p).map φ := by
  ext k
  rw [coeff_toPoly, coeff_map, coeff_toPoly]
  induction p generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ n =>
      have := ih n
      simp only [List.map_cons, List.getD_cons_succ]
      exact this


lemma toPoly_reverse' (L : CPoly F₀) : toPoly L.reverse = reflect (L.length - 1) (toPoly L) := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · simp [List.length_eq_zero_iff.mp h0]
  ext i
  rw [coeff_toPoly, coeff_reflect, coeff_toPoly]
  by_cases hi : i < L.length
  · rw [revAt_le (N := L.length - 1) (i := i) (by omega),
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse,
      List.getD_eq_getElem _ _ (by omega)]
  · rw [revAt_eq_self_of_lt (N := L.length - 1) (i := i) (by omega),
      List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

/-- **The coefficients of the model** (any characteristic): the Taylor coefficients of `f` at
`e`, backwards. -/
lemma mobC_coeff' (f : CPoly F₀) (e : F₀) {d : ℕ} (hfd : (toPoly f).natDegree = d) (hd : 1 ≤ d)
    {j : ℕ} (hj : j < d) :
    (toPoly (mobC f e)).coeff j = ((toPoly f).comp (X + Polynomial.C e)).coeff (d - j) := by
  have hs : toPoly (trim (shiftPoly f e)) = (toPoly f).comp (X + Polynomial.C e) := by
    rw [toPoly_trim, toPoly_shiftPoly]
  have hcd : ((toPoly f).comp (X + Polynomial.C e)).natDegree = d := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hfd]
  have hne : trim (shiftPoly f e) ≠ [] := by
    intro h0
    have := congrArg toPoly h0
    rw [hs, toPoly_nil] at this
    rw [this, natDegree_zero] at hcd
    omega
  have hlen : (trim (shiftPoly f e)).length = d + 1 := by
    rw [length_trim hne, toPoly_shiftPoly, hcd]
  rw [mobC, toPoly_reverse', List.length_drop, hlen, coeff_reflect,
    revAt_le (by omega), coeff_toPoly, ← hs, coeff_toPoly, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  omega

variable [CharZero F₀]

/-- **The coefficients of the model**: the Taylor coefficients of `f` at `e`, backwards. -/
lemma mobC_coeff (f : CPoly F₀) (e : F₀) {d : ℕ} (hfd : (toPoly f).natDegree = d) (hd : 1 ≤ d)
    (he : (toPoly f).eval e = 0) {j : ℕ} (hj : j < d) :
    (toPoly (mobC f e)).coeff j = ((toPoly f).comp (X + Polynomial.C e)).coeff (d - j) := by
  have h1 := toPoly_shift_eq_X_mul f e hfd hd he
  rw [mobC, toPoly_reverseK, length_R f e hfd hd he, coeff_reflect, revAt_le (by omega), h1]
  rw [show d - j = (d - 1 - j) + 1 by omega, coeff_X_mul]

lemma mobC_length (f : CPoly F₀) (e : F₀) {d : ℕ} (hfd : (toPoly f).natDegree = d) (hd : 1 ≤ d)
    (he : (toPoly f).eval e = 0) : (mobC f e).length = d := by
  rw [mobC, List.length_reverse, length_R f e hfd hd he]

end Model

end Sup
