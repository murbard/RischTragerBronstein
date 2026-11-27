import RischTragerBronstein.Computable.ExpExpBasics

/-!
# Exponents independent over `ℤ`

`Tower.ExpIndZ a b`: `k b′ + z a′ ≠ 0` for all integers `k ≠ 0`, `z`. This is what the proofs about
two exponentials `exp a`, `exp b` use; it is weaker than the certificate `expIndep` (`b′ ∉ R a′`)
when the constants `R` are larger than `ℚ`.

* `ExpIndZ.of_expIndep`: the certificate implies it;
* `expIndZCheck`, `expIndZCheck_sound`: a certificate that also accepts `b′ = c a′` with `c` not
  rational (`ratTest c = false`, for a test `ratTest` that accepts every rational number).
-/

open Polynomial

namespace Tower

variable {R : Type*} [Field R] [DecidableEq R] [CharZero R]

/-- No non-trivial integer relation between `a′` and `b′`. -/
def ExpIndZ (a b : CPoly R) : Prop :=
  ∀ k : ℤ, k ≠ 0 → ∀ z : ℤ,
    CPoly.toPoly (CPoly.add (CPoly.smul (k : R) (CPoly.deriv b))
      (CPoly.smul (z : R) (CPoly.deriv a))) ≠ 0

theorem ExpIndZ.of_expIndep {a b : CPoly R} (h : expIndep a b = true) : ExpIndZ a b :=
  fun k hk z ↦ expIndep_comb h _ (Int.cast_ne_zero.mpr hk) z

theorem ExpIndZ.intCast {a b : CPoly R} (h : ExpIndZ a b) (k : ℤ) (hk : (k : R) ≠ 0) (z : ℤ) :
    CPoly.toPoly (CPoly.add (CPoly.smul (k : R) (CPoly.deriv b))
      (CPoly.smul (z : R) (CPoly.deriv a))) ≠ 0 :=
  h k (fun h0 ↦ hk (by rw [h0, Int.cast_zero])) z

theorem ExpIndZ.negNat {a b : CPoly R} (h : ExpIndZ a b) {m : ℕ} (hm : m ≠ 0) (z : ℤ) :
    CPoly.toPoly (CPoly.add (CPoly.smul (-(m : R)) (CPoly.deriv b))
      (CPoly.smul (z : R) (CPoly.deriv a))) ≠ 0 := by
  have := h (-(m : ℤ)) (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hm)) z
  rwa [Int.cast_neg, Int.cast_natCast] at this

/-- **A certificate for `ExpIndZ`**: `a′ ≠ 0`, and `b′` is not an `R`-multiple of `a′` or is
`c a′` with `c` not rational. -/
def expIndZCheck (ratTest : R → Bool) (a b : CPoly R) : Bool :=
  !CPoly.isZero (CPoly.deriv a) &&
    match CPoly.linSolve [CPoly.deriv a] (CPoly.deriv b) with
    | none => true
    | some [c] => !ratTest c
    | some _ => false

theorem expIndZCheck_sound (ratTest : R → Bool) (hrat : ∀ q : ℚ, ratTest (q : R) = true)
    {a b : CPoly R} (h : expIndZCheck ratTest a b = true) : ExpIndZ a b := by
  unfold expIndZCheck at h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨ha, hm⟩ := h
  have ha0 : CPoly.toPoly (CPoly.deriv a) ≠ 0 := fun h0 ↦ by
    rw [(CPoly.isZero_iff _).mpr h0] at ha; cases ha
  split at hm
  · rename_i hnone
    exact ExpIndZ.of_expIndep (by
      rw [expIndep, hnone, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨rfl, ha⟩)
  · rename_i c hsome
    rw [Bool.not_eq_true'] at hm
    obtain ⟨-, hlc⟩ := CPoly.linSolve_sound _ _ _ hsome
    simp only [CPoly.lcomb, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
      List.sum_nil, add_zero] at hlc
    intro k hk z h0
    rw [CPoly.toPoly_add, CPoly.toPoly_smul, CPoly.toPoly_smul, ← hlc] at h0
    have hkR : (k : R) ≠ 0 := Int.cast_ne_zero.mpr hk
    have h1 : (C ((k : R) * c + (z : R)) : R[X]) * CPoly.toPoly (CPoly.deriv a) = 0 := by
      rw [C_add, C_mul]; linear_combination h0
    have h2 : (k : R) * c + (z : R) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact C_eq_zero.mp h
      · exact absurd h ha0
    have hc : c = ((-(z : ℚ) / (k : ℚ) : ℚ) : R) := by
      push_cast
      field_simp
      linear_combination h2
    rw [hc, hrat] at hm
    cases hm
  · cases hm

end Tower
