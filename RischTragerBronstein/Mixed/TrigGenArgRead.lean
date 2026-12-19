import RischTragerBronstein.Mixed.LogConstRw

/-!
# Two readings of the real functions used beside sines and cosines (a178)

The reference chain reads an input with sines and cosines through deciders that take the nodes
as they are written. Two identities of the real functions, used by the tool to read an input
before the chain (`a178LogRootText`, `a178ExpPowText` in `CLI/Parse.lean`; the reading is printed
and checked at sample points):

* `logRoot_rv`: `log(root(a, k)) = log(a)/k` wherever `a > 0`
  (`log(x^(1/3)) cos(log(log(log² x + 1)))` beside `log x`);
* `expMul_rv`, `expNegMul_rv`: `exp(k b) = exp(b)ᵏ`, `exp(−k b) = 1/exp(b)ᵏ`
  (`exp(2x)` beside `atan(exp x)` and `cos(log x)`).
-/

namespace Uni

namespace RM

/-- **`log(a^(1/k)) = log(a)/k`** for `a > 0`. -/
theorem logRoot_rv (k : ℕ) (a : UE) (t : ℝ) (ha : 0 < rv a t) :
    rv (.log (.root k a)) t = rv (.mul (.cst (1 / (k : ℚ))) (.log a)) t := by
  change Real.log (rv a t ^ ((k : ℝ)⁻¹)) = ((1 / (k : ℚ) : ℚ) : ℝ) * Real.log (rv a t)
  rw [Real.log_rpow ha]
  push_cast
  ring

/-- **`exp(k b) = exp(b)^k`**. -/
theorem expMul_rv (k : ℕ) (b : UE) (t : ℝ) :
    rv (.exp (.mul (.cst (k : ℚ)) b)) t = rv (.exp b) t ^ k := by
  change Real.exp (((k : ℚ) : ℝ) * rv b t) = Real.exp (rv b t) ^ k
  rw [← Real.exp_nat_mul]
  push_cast
  rfl

/-- **`exp(−k b) = 1/exp(b)^k`**. -/
theorem expNegMul_rv (k : ℕ) (b : UE) (t : ℝ) :
    rv (.exp (.mul (.cst (-(k : ℚ))) b)) t = (rv (.exp b) t ^ k)⁻¹ := by
  change Real.exp (((-(k : ℚ) : ℚ) : ℝ) * rv b t) = (Real.exp (rv b t) ^ k)⁻¹
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  push_cast
  ring_nf

end RM

end Uni
