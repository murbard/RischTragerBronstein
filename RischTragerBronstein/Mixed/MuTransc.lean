import RischTragerBronstein.Mixed.RealModel

/-!
# The single constant `μ = exp(i h)` of the `UOKS` readings, transcendence proved (a165)

a136 (`TrigNestMu`), a142 (`TrigShiftAlg`) and a144 (`TrigExpMu`) read sines, cosines and
exponentials whose arguments carry a constant offset `h` with one constant node `μ = US.mu η`
standing for `exp(i h)` (or `exp h`). Their deciders are proved `UOKS η`: correct in every
realization in which `μ` is transcendental over `ℚ`. a150's `RM.uoks_real` turns this into a
decision for the functions, with the transcendence of `μ` as a hypothesis; the tool printed it as
such ("under the hypothesis that mu = exp(i*h) is transcendental").

Here the hypothesis is discharged by Hermite–Lindemann (`RM.transc_mu`, a consequence of the
project's admitted Schanuel theorem) for the offsets the tool reads:

* **`RM.uoks_real_rat`**: `μ = exp(i h)`, `h ≠ 0` rational;
* **`RM.uoks_real_expRat`**: `μ = exp h`, `h ≠ 0` rational;
* **`RM.uoks_real_sqrt`**: `μ = exp(i (a + b √m))`, `a`, `b`, `m` rational, `m ≥ 0` not the
  square of a rational, `(a, b) ≠ 0` (then `a + b √m` is algebraic and nonzero).

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`, `RTB.Schanuel.schanuel`.
-/

open Polynomial Differential

noncomputable section

namespace Uni

namespace RM

/-- **`UOKS` with `μ = exp(i h)`, `h` a nonzero rational**: the decision for the functions,
`μ` transcendental by Hermite–Lindemann. -/
theorem uoks_real_rat {η : ℚ} {D : UE → Option Bool} (hD : UOKS η D) {e : UE} {ans : Bool}
    (h : D e = some ans) (z₀ : ℂ) (ov : UE → Option ℂ) (hg : Good z₀ ov e)
    (hm : US.mu η ∈ e.nodes) {h₀ : ℚ} (h0 : h₀ ≠ 0)
    (hμ : ov (US.mu η) = some (Complex.exp (Complex.I * (h₀ : ℂ)))) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov e) :=
  uoks_real hD h z₀ ov hg hm hμ
    (transc_mu (isAlgebraic_algebraMap (h₀ : ℚ)) (by simpa using h0)).1

/-- **`UOKS` with `μ = exp h`, `h` a nonzero rational** (Hermite–Lindemann). -/
theorem uoks_real_expRat {η : ℚ} {D : UE → Option Bool} (hD : UOKS η D) {e : UE} {ans : Bool}
    (h : D e = some ans) (z₀ : ℂ) (ov : UE → Option ℂ) (hg : Good z₀ ov e)
    (hm : US.mu η ∈ e.nodes) {h₀ : ℚ} (h0 : h₀ ≠ 0)
    (hμ : ov (US.mu η) = some (Complex.exp (h₀ : ℂ))) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov e) :=
  uoks_real hD h z₀ ov hg hm hμ
    (transc_mu (isAlgebraic_algebraMap (h₀ : ℚ)) (by simpa using h0)).2

/-- `a + b √m` is algebraic over `ℚ`. -/
lemma isAlgebraic_add_sqrt (a b m : ℚ) :
    IsAlgebraic ℚ ((a : ℂ) + (b : ℂ) * (Real.sqrt m : ℂ)) := by
  have hs : IsAlgebraic ℚ (Real.sqrt m : ℂ) := by
    by_cases hm : 0 ≤ m
    · refine ⟨X ^ 2 - C m, X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      have : (Real.sqrt m : ℂ) ^ 2 = (m : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast hm)]; push_cast; rfl
      rw [this]; simp
    · rw [Real.sqrt_eq_zero'.mpr (by push Not at hm; exact_mod_cast hm.le)]
      simpa using isAlgebraic_zero
  exact (isAlgebraic_algebraMap (a : ℚ)).add ((isAlgebraic_algebraMap (b : ℚ)).mul hs)

/-- `a + b √m ≠ 0` when `√m` is irrational and `(a, b) ≠ 0`. -/
lemma add_sqrt_ne {a b m : ℚ} (hm : ¬ IsSquare m) (hm0 : 0 ≤ m) (hab : a ≠ 0 ∨ b ≠ 0) :
    ((a : ℂ) + (b : ℂ) * (Real.sqrt m : ℂ)) ≠ 0 := by
  have hirr : Irrational (Real.sqrt m) := irrational_sqrt_ratCast_iff.mpr ⟨hm, hm0⟩
  intro h0
  have hR : (a : ℝ) + (b : ℝ) * Real.sqrt m = 0 := by
    have := congrArg Complex.re h0
    simpa using this
  rcases eq_or_ne b 0 with hb | hb
  · rcases hab with ha | hb'
    · apply ha; subst hb; simpa using hR
    · exact hb' hb
  · apply hirr
    refine ⟨-a / b, ?_⟩
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linarith

/-- A rational that is not a square, from the integer square roots of its numerator and
denominator (the check printed by the tool). -/
lemma not_isSquare_rat {m : ℚ}
    (h : Nat.sqrt m.num.natAbs * Nat.sqrt m.num.natAbs ≠ m.num.natAbs ∨
      Nat.sqrt m.den * Nat.sqrt m.den ≠ m.den) (hm0 : 0 ≤ m) : ¬ IsSquare m := by
  rintro ⟨r, hr⟩
  have hn : m.num.natAbs = r.num.natAbs * r.num.natAbs ∧ m.den = r.den * r.den := by
    rw [hr, Rat.mul_self_num, Rat.mul_self_den, Int.natAbs_mul]
    exact ⟨rfl, rfl⟩
  rcases h with h | h
  · exact h (by rw [hn.1, Nat.sqrt_eq])
  · exact h (by rw [hn.2, Nat.sqrt_eq])

/-- **`UOKS` with `μ = exp(i (a + b √m))`**: `m ≥ 0` rational and not a square (checked by the
integer square roots of its numerator and denominator), `(a, b) ≠ 0`; `a + b √m` is algebraic
and nonzero, so `μ` is transcendental by Hermite–Lindemann. -/
theorem uoks_real_sqrt {η : ℚ} {D : UE → Option Bool} (hD : UOKS η D) {e : UE} {ans : Bool}
    (h : D e = some ans) (z₀ : ℂ) (ov : UE → Option ℂ) (hg : Good z₀ ov e)
    (hm : US.mu η ∈ e.nodes) {a b m : ℚ} (hm0 : 0 ≤ m)
    (hsq : Nat.sqrt m.num.natAbs * Nat.sqrt m.num.natAbs ≠ m.num.natAbs ∨
      Nat.sqrt m.den * Nat.sqrt m.den ≠ m.den) (hab : a ≠ 0 ∨ b ≠ 0)
    (hμ : ov (US.mu η) =
      some (Complex.exp (Complex.I * ((a : ℂ) + (b : ℂ) * (Real.sqrt m : ℂ))))) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov e) :=
  uoks_real hD h z₀ ov hg hm hμ
    (transc_mu (isAlgebraic_add_sqrt a b m)
      (add_sqrt_ne (not_isSquare_rat hsq hm0) hm0 hab)).1

end RM

end Uni
