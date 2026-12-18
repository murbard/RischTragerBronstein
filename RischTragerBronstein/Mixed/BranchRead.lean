import RischTragerBronstein.Mixed.RealModel

/-!
# Branch readings of perfect-power radicands and of `exp(asinh L)` (a162)

Identities of the real functions (`RM.rv`: the real principal roots `t ↦ a(t)^(1/n)`, the real
logarithm `log |·|`, `Real.exp`) behind the readings `a162PowText`, `a162ExpAsinhText` and
`a162ExpConstText` of the CLI:

* `rootPow_rv`: `root(n, b) = a` where `b = aⁿ` and `a ≥ 0` (Rubi's `(x⁷)^(3/7) = x³` for
  `x > 0`);
* `rootPowAbs_rv`: `root(n, b) = |a|` for even `n` where `b = aⁿ` (`√(9x⁴ + 12x² + 4) = 3x² + 2`,
  `√(x² + 2x + 1) = |x + 1|`, `√(x⁻⁴) = 1/x²`); with the sign of `a` on an interval,
  `rootPowNeg_rv`: `root(n, b) = −a` where `a ≤ 0`;
* `expAsinh_rv`: `exp(log(L + root(2, R))) = L + root(2, R)` for every real `L` when `R = 1 + L²`
  (the parser's `exp(asinh L)`; `L + √(1 + L²) > 0` always);
* `expAff_real`: `exp(k t + c) = e^c · exp(t/m)^j` for `k = j/m` (the exponentials of affine
  arguments over one base `exp(x/m)`, the constants `e^c` constant nodes).

No axiom: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Uni

namespace RM

open UE

/-- **`root(n, aⁿ) = a` where `a ≥ 0`** (`b = aⁿ` at `t`). -/
theorem rootPow_rv (n : ℕ) (hn : n ≠ 0) (a b : UE) (t : ℝ) (hb : rv b t = rv a t ^ n)
    (ha : 0 ≤ rv a t) : rv (.root n b) t = rv a t := by
  change rv b t ^ ((n : ℝ)⁻¹) = rv a t
  rw [hb, Real.pow_rpow_inv_natCast ha hn]

/-- **`root(n, aⁿ) = |a|` for even `n`** (`b = aⁿ` at `t`). -/
theorem rootPowAbs_rv (n : ℕ) (hn : n ≠ 0) (he : Even n) (a b : UE) (t : ℝ)
    (hb : rv b t = rv a t ^ n) : rv (.root n b) t = |rv a t| := by
  change rv b t ^ ((n : ℝ)⁻¹) = |rv a t|
  rw [hb, ← he.pow_abs, Real.pow_rpow_inv_natCast (abs_nonneg _) hn]

/-- **`root(n, aⁿ) = −a` for even `n` where `a ≤ 0`.** -/
theorem rootPowNeg_rv (n : ℕ) (hn : n ≠ 0) (he : Even n) (a b : UE) (t : ℝ)
    (hb : rv b t = rv a t ^ n) (ha : rv a t ≤ 0) : rv (.root n b) t = rv (.neg a) t := by
  rw [rootPowAbs_rv n hn he a b t hb, abs_of_nonpos ha]
  rfl

/-- `L + √(1 + L²) > 0`. -/
lemma asinhArg_pos (l : ℝ) : 0 < l + (1 + l ^ 2) ^ (((2 : ℕ) : ℝ)⁻¹) := by
  have h1 : (1 + l ^ 2) ^ (((2 : ℕ) : ℝ)⁻¹) = Real.sqrt (1 + l ^ 2) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [h1]
  have h2 : |l| < Real.sqrt (1 + l ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [neg_abs_le l]

/-- **`exp(asinh L) = L + √(1 + L²)`** for the real functions, at every real point: the
parser's `asinh L` is `log(L + root(2, R))` with `R = 1 + L²`. -/
theorem expAsinh_rv (L R : UE) (t : ℝ) (hR : rv R t = 1 + rv L t ^ 2) :
    rv (.exp (.log (.add L (.root 2 R)))) t = rv (.add L (.root 2 R)) t := by
  have hpos : 0 < rv (.add L (.root 2 R)) t := by
    change 0 < rv L t + rv R t ^ (((2 : ℕ) : ℝ)⁻¹)
    rw [hR]
    exact asinhArg_pos _
  change Real.exp (Real.log (rv (.add L (.root 2 R)) t)) = _
  exact Real.exp_log hpos

/-- **`exp(k t + c) = e^c · exp(t/m)^j`** for `k = j/m` (`m ≠ 0`). -/
theorem expAff_real (k c : ℚ) (m : ℕ) (j : ℤ) (hm : m ≠ 0) (hj : (j : ℚ) = k * m) (t : ℝ) :
    Real.exp ((k : ℝ) * t + c) = Real.exp (c : ℝ) * Real.exp (((1 / m : ℚ) : ℝ) * t) ^ j := by
  rw [← Real.rpow_intCast, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hk : (k : ℝ) = (j : ℝ) / m := by
    have : ((j : ℚ) : ℝ) = ((k * m : ℚ) : ℝ) := by rw [hj]
    push_cast at this
    field_simp
    linarith
  rw [hk]
  push_cast
  field_simp
  ring

end RM

end Uni
