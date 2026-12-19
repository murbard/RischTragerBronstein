import RischTragerBronstein.Mixed.RealModel

/-!
# Cheap readings of logarithms and radicals, for the real functions (a179)

Survey a174, cause 7: inputs that the deciders answer at once in a normalized form and not as
typed. Each reading is an identity of the real functions (`rv`: the real logarithm, the principal
real roots) at every real point where the arguments named in the hypotheses are positive (the
domain of the real functions of the input):

* `logRoot_rv`: `log(a^{1/n}) = (1/n) log a` (`√x · log(√(3x + 2))`); `logRoot_cpx`: the same for
  the principal complex branches, every `a ≠ 0` (`√x · log(√(−3x − 2))`, whose real domain is
  empty);
* `logMul_rv`: `log p = log a + log b` when `p = a b` (`log(x² + x)` beside `log x`, `log(x + 1)`);
* `rootMul_rv`: `p^{1/n} = a^{1/n} b^{1/n}` when `p = a b` (`√(x⁴ − 1)` beside `√(x² − 1)`,
  `√(x² + 1)`; `√(x + 1) √(x + 3)` in the other direction);
* `rootDiv_rv`: `p^{1/n} = a^{1/n} / b^{1/n}` when `p = a / b` (`(1 + 3/x)^{1/6}`);
* `rootCst_rv`: `(dⁿ)^{1/n} = d` for a rational `d ≥ 0` (the content of a radicand:
  `√(x²/4 + 1) = √(x² + 4)/2` with `rootMul_rv`);
* `rootPow_rv`: `(a^{1/n})ⁿ = a` (`sinh^{2/3}/cosh^{8/3} = tanh^{2/3}/cosh²` with `rootDiv_rv`);
* `radCurve_root`, `sqCurve_root`: a root `y` of `c yⁿ + a = 0` is a value of `root(−a/c, n)`, a
  root of `y² + b y + c₀ = 0` is `w − b/2` with `w² = b²/4 − c₀` (the `where` curves with
  exponentials or logarithms: any field, any root);
* `replU_rv`: a subterm replaced by a term with the same value at `t` leaves the value at `t`
  unchanged (the reading of a subterm is a reading of the expression).

The decision of the read expression is then a decision for the input as a real function, as for
a163's readings (`Mixed/InvCompRead.lean`). The equalities `p = a b`, `p = a / b` of the arguments
are hypotheses on the values (polynomial identities, checked by the tool in normal forms and at
sample points).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace Uni

namespace CR179

open UE RM

/-- **The logarithm of a root**: `log(a^{1/n}) = (1/n) log a` where `a > 0`. -/
theorem logRoot_rv (n : ℕ) (a : UE) (t : ℝ) (h : 0 < rv a t) :
    rv (.log (.root n a)) t = rv (.mul (.cst (1 / (n : ℚ))) (.log a)) t := by
  change Real.log (rv a t ^ ((n : ℝ)⁻¹)) = ((1 / (n : ℚ) : ℚ) : ℝ) * Real.log (rv a t)
  rw [Real.log_rpow h]
  push_cast
  ring

/-- **The logarithm of a root, principal complex branches**: `Log(a^{1/n}) = Log(a)/n` for every
complex `a ≠ 0`, `n ≠ 0` (the imaginary part of `Log(a)/n` lies in `(−π, π]`). The reading
`log(root(a, n)) = log(a)/n` therefore also holds for the complex functions of the input where its
real domain is empty (`√x · log(√(−3x − 2))`). -/
theorem logRoot_cpx (n : ℕ) (hn : n ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    Complex.log (a ^ ((n : ℂ)⁻¹)) = Complex.log a / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpos : (0 : ℝ) < n := by linarith
  have h1 := Complex.neg_pi_lt_log_im a
  have h2 := Complex.log_im_le_pi a
  rw [Complex.cpow_def_of_ne_zero ha, ← div_eq_mul_inv, Complex.log_exp]
  · rw [Complex.div_natCast_im, lt_div_iff₀ hpos]
    nlinarith [Real.pi_pos]
  · rw [Complex.div_natCast_im, div_le_iff₀ hpos]
    nlinarith [Real.pi_pos]

/-- **The logarithm of a product**: `log p = log a + log b` where `p = a b`, `a, b ≠ 0`. -/
theorem logMul_rv (p a b : UE) (t : ℝ) (ha : rv a t ≠ 0) (hb : rv b t ≠ 0)
    (h : rv p t = rv a t * rv b t) :
    rv (.log p) t = rv (.add (.log a) (.log b)) t := by
  change Real.log (rv p t) = Real.log (rv a t) + Real.log (rv b t)
  rw [h, Real.log_mul ha hb]

/-- **The root of a product**: `p^{1/n} = a^{1/n} b^{1/n}` where `p = a b`, `a, b ≥ 0`. -/
theorem rootMul_rv (n : ℕ) (p a b : UE) (t : ℝ) (ha : 0 ≤ rv a t) (hb : 0 ≤ rv b t)
    (h : rv p t = rv a t * rv b t) :
    rv (.root n p) t = rv (.mul (.root n a) (.root n b)) t := by
  change rv p t ^ ((n : ℝ)⁻¹) = rv a t ^ ((n : ℝ)⁻¹) * rv b t ^ ((n : ℝ)⁻¹)
  rw [h, Real.mul_rpow ha hb]

/-- **The root of a quotient**: `p^{1/n} = a^{1/n} / b^{1/n}` where `p = a / b`, `a, b ≥ 0`. -/
theorem rootDiv_rv (n : ℕ) (p a b : UE) (t : ℝ) (ha : 0 ≤ rv a t) (hb : 0 ≤ rv b t)
    (h : rv p t = rv a t * (rv b t)⁻¹) :
    rv (.root n p) t = rv (.mul (.root n a) (.inv (.root n b))) t := by
  change rv p t ^ ((n : ℝ)⁻¹) = rv a t ^ ((n : ℝ)⁻¹) * (rv b t ^ ((n : ℝ)⁻¹))⁻¹
  rw [h, Real.mul_rpow ha (inv_nonneg.mpr hb), Real.inv_rpow hb]

/-- **The root of a perfect power**: `(dⁿ)^{1/n} = d` for a rational `d ≥ 0`, `n ≠ 0`. -/
theorem rootCst_rv (n : ℕ) (c d : ℚ) (t : ℝ) (hn : n ≠ 0) (hd : 0 ≤ d) (h : d ^ n = c) :
    rv (.root n (.cst c)) t = rv (.cst d) t := by
  change ((c : ℚ) : ℝ) ^ ((n : ℝ)⁻¹) = ((d : ℚ) : ℝ)
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [← h]
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd', mul_inv_cancel₀ (by exact_mod_cast hn),
    Real.rpow_one]

/-- **A power of a root**: `(a^{1/n})ⁿ = a` where `a ≥ 0`, `n ≠ 0`
(`root(b, n)^(j + k n) = root(b, n)ʲ bᵏ`). -/
theorem rootPow_rv (n : ℕ) (a : UE) (t : ℝ) (hn : n ≠ 0) (ha : 0 ≤ rv a t) :
    rv (.root n a) t ^ n = rv a t := by
  change (rv a t ^ ((n : ℝ)⁻¹)) ^ n = rv a t
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, inv_mul_cancel₀ (by exact_mod_cast hn),
    Real.rpow_one]

/-- **A radical curve**: every root `y` of `c yⁿ + a = 0`, `c ≠ 0`, satisfies `yⁿ = −a/c`: it is
a value of the node `root(−a/c, n)` (`Realizes` asks nothing else of a root node). -/
theorem radCurve_root {E : Type*} [Field E] (n : ℕ) (y a c : E) (hc : c ≠ 0)
    (h : c * y ^ n + a = 0) : y ^ n = -a / c := by
  rw [eq_div_iff hc]
  linear_combination h

/-- **Completing the square**: every root `y` of `y² + b y + c₀ = 0` satisfies
`(y + b/2)² = b²/4 − c₀`: `y = w − b/2` with `w` a value of the node `root(b²/4 − c₀, 2)`. -/
theorem sqCurve_root {E : Type*} [Field E] [CharZero E] (y b c₀ : E)
    (h : y ^ 2 + b * y + c₀ = 0) : (y + b / 2) ^ 2 = b ^ 2 / 4 - c₀ := by
  linear_combination h

/-- A subterm replaced by another (every occurrence, outermost first). -/
def replU (o n : UE) : UE → UE
  | .x => if UE.x = o then n else .x
  | .cst q => if UE.cst q = o then n else .cst q
  | .add a b => if UE.add a b = o then n else .add (replU o n a) (replU o n b)
  | .mul a b => if UE.mul a b = o then n else .mul (replU o n a) (replU o n b)
  | .neg a => if UE.neg a = o then n else .neg (replU o n a)
  | .inv a => if UE.inv a = o then n else .inv (replU o n a)
  | .root k a => if UE.root k a = o then n else .root k (replU o n a)
  | .exp a => if UE.exp a = o then n else .exp (replU o n a)
  | .log a => if UE.log a = o then n else .log (replU o n a)
  | .atan a => if UE.atan a = o then n else .atan (replU o n a)

/-- **A reading of a subterm is a reading of the expression**: if `o` and `n` have the same
value at `t`, so have `e` and `e` with `o` replaced by `n`. -/
theorem replU_rv (o n : UE) (t : ℝ) (h : rv o t = rv n t) :
    ∀ e : UE, rv (replU o n e) t = rv e t
  | .x => by
    unfold replU; split
    · next he => rw [← h, ← he]
    · rfl
  | .cst q => by
    unfold replU; split
    · next he => rw [← h, ← he]
    · rfl
  | .add a b => by
    unfold replU; split
    · next he => rw [← h, ← he]
    · change rv (replU o n a) t + rv (replU o n b) t = rv a t + rv b t
      rw [replU_rv o n t h a, replU_rv o n t h b]
  | .mul a b => by
    unfold replU; split
    · next he => rw [← h, ← he]
    · change rv (replU o n a) t * rv (replU o n b) t = rv a t * rv b t
      rw [replU_rv o n t h a, replU_rv o n t h b]
  | .neg a => by
    unfold replU; split
    · next he => rw [← h, ← he]
    · change -rv (replU o n a) t = -rv a t
      rw [replU_rv o n t h a]
  | .inv a => by
    unfold replU; split
    · next he => rw [← h, ← he]
    · change (rv (replU o n a) t)⁻¹ = (rv a t)⁻¹
      rw [replU_rv o n t h a]
  | .root k a => by
    unfold replU; split
    · next he => rw [← h, ← he]
    · change rv (replU o n a) t ^ ((k : ℝ)⁻¹) = rv a t ^ ((k : ℝ)⁻¹)
      rw [replU_rv o n t h a]
  | .exp a => by
    unfold replU; split
    · next he => rw [← h, ← he]
    · change Real.exp (rv (replU o n a) t) = Real.exp (rv a t)
      rw [replU_rv o n t h a]
  | .log a => by
    unfold replU; split
    · next he => rw [← h, ← he]
    · change Real.log (rv (replU o n a) t) = Real.log (rv a t)
      rw [replU_rv o n t h a]
  | .atan a => by
    unfold replU; split
    · next he => rw [← h, ← he]
    · change Real.arctan (rv (replU o n a) t) = Real.arctan (rv a t)
      rw [replU_rv o n t h a]

end CR179

end Uni
