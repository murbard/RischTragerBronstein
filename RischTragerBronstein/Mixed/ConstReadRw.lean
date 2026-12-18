import RischTragerBronstein.Mixed.RealModel

/-!
# Readings of constant factors under radicals and of `exp(a x + c)` (a158)

Identities of the real functions (`RM.rv`: real principal roots `t ↦ a(t)^(1/n)`, `Real.exp`),
behind two readings of the CLI (`a158RadText`, `a158ExpShiftText` in `CLI/Parse.lean`):

* `rootMul_rv`: `root(n, k a) = root(n, k) · root(n, a)` for a rational `k ≥ 0` where `a ≥ 0`
  (`(35x² + 21x + 14)^(3/2) = 7 √7 (5x² + 3x + 2)^(3/2)`: the constant `√7` is an algebraic
  number of the constant field of the chain);
* `rootExp_rv`: `root(n, e^d a) = e^(d/n) · root(n, a)` where `a ≥ 0`;
* `expAdd_rv`: `exp(a + c) = e^c · exp(a)`;
* `shiftX`, `shiftX_rv`: the translation `x ↦ x + σ`, `rv (shiftX σ e) t = rv e (t + σ)`;
* `logMono_rv`: `log(c Bᵏ) = (k/k₁) log(c₁ B^k₁) + (1/k₁) log(c^k₁/c₁ᵏ)` (`a158Lam2Text`: the
  logarithms of powers of one polynomial `B` over one of them, one constant logarithm left).

`√(eˣ + e^{x/2+1})` at `x = y + 2` is `e · √(e^y + e^{y/2})`: a nonzero constant times a
function of `y` without constant exponentials (`exp(k x + c)` read as `e^{c + kσ} exp(k y)`).
No axiom: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Uni

namespace RM

open UE

/-- **`root(n, k a) = root(n, k) root(n, a)`** for `k ≥ 0` rational where `a ≥ 0`. -/
theorem rootMul_rv (n : ℕ) (k : ℚ) (a : UE) (t : ℝ) (hk : 0 ≤ k) (ha : 0 ≤ rv a t) :
    rv (.root n (.mul (.cst k) a)) t = rv (.mul (.root n (.cst k)) (.root n a)) t := by
  change (((k : ℚ) : ℝ) * rv a t) ^ ((n : ℝ)⁻¹) =
    ((k : ℚ) : ℝ) ^ ((n : ℝ)⁻¹) * rv a t ^ ((n : ℝ)⁻¹)
  exact Real.mul_rpow (by exact_mod_cast hk) ha

/-- **`root(n, e^d a) = e^(d/n) root(n, a)`** where `a ≥ 0`. -/
theorem rootExp_rv (n : ℕ) (d : ℚ) (a : UE) (t : ℝ) (ha : 0 ≤ rv a t) :
    rv (.root n (.mul (.exp (.cst d)) a)) t =
      rv (.mul (.exp (.cst (d / n))) (.root n a)) t := by
  change (Real.exp ((d : ℚ) : ℝ) * rv a t) ^ ((n : ℝ)⁻¹) =
    Real.exp (((d / n : ℚ)) : ℝ) * rv a t ^ ((n : ℝ)⁻¹)
  rw [Real.mul_rpow (Real.exp_pos _).le ha, ← Real.exp_mul]
  congr 2
  push_cast
  ring

/-- **`exp(a + c) = e^c exp(a)`**. -/
theorem expAdd_rv (a : UE) (c : ℚ) (t : ℝ) :
    rv (.exp (.add a (.cst c))) t = rv (.mul (.exp (.cst c)) (.exp a)) t := by
  change Real.exp (rv a t + ((c : ℚ) : ℝ)) = Real.exp ((c : ℚ) : ℝ) * Real.exp (rv a t)
  rw [Real.exp_add, mul_comm]

/-- The translation `x ↦ x + σ`. -/
def shiftX (σ : ℚ) : UE → UE
  | .x => .add .x (.cst σ)
  | .cst q => .cst q
  | .add a b => .add (shiftX σ a) (shiftX σ b)
  | .mul a b => .mul (shiftX σ a) (shiftX σ b)
  | .neg a => .neg (shiftX σ a)
  | .inv a => .inv (shiftX σ a)
  | .root n a => .root n (shiftX σ a)
  | .exp a => .exp (shiftX σ a)
  | .log a => .log (shiftX σ a)
  | .atan a => .atan (shiftX σ a)

/-- **The translation**: `rv (shiftX σ e) t = rv e (t + σ)`. -/
theorem shiftX_rv (σ : ℚ) : ∀ (e : UE) (t : ℝ), rv (shiftX σ e) t = rv e (t + σ)
  | .x, t => rfl
  | .cst q, t => rfl
  | .add a b, t => by
    change rv (shiftX σ a) t + rv (shiftX σ b) t = rv a (t + σ) + rv b (t + σ)
    rw [shiftX_rv σ a, shiftX_rv σ b]
  | .mul a b, t => by
    change rv (shiftX σ a) t * rv (shiftX σ b) t = rv a (t + σ) * rv b (t + σ)
    rw [shiftX_rv σ a, shiftX_rv σ b]
  | .neg a, t => by
    change -rv (shiftX σ a) t = -rv a (t + σ)
    rw [shiftX_rv σ a]
  | .inv a, t => by
    change (rv (shiftX σ a) t)⁻¹ = (rv a (t + σ))⁻¹
    rw [shiftX_rv σ a]
  | .root n a, t => by
    change rv (shiftX σ a) t ^ ((n : ℝ)⁻¹) = rv a (t + σ) ^ ((n : ℝ)⁻¹)
    rw [shiftX_rv σ a]
  | .exp a, t => by
    change Real.exp (rv (shiftX σ a) t) = Real.exp (rv a (t + σ))
    rw [shiftX_rv σ a]
  | .log a, t => by
    change Real.log (rv (shiftX σ a) t) = Real.log (rv a (t + σ))
    rw [shiftX_rv σ a]
  | .atan a, t => by
    change Real.arctan (rv (shiftX σ a) t) = Real.arctan (rv a (t + σ))
    rw [shiftX_rv σ a]

/-- **The logarithm of a power over another**: `log(c Bᵏ) = (k/k₁) log(c₁ B^k₁) +
(1/k₁) log(c^k₁/c₁ᵏ)` for the real logarithm (`log |·|`), `c, c₁ > 0`, `B ≠ 0` (`B = v`, the
value at `t` of a function of `x`)
(`log(13x¹⁷) = (17/19) log(5x¹⁹) + (1/19) log(13¹⁹/5¹⁷)`: two constant logarithms beside
`log x` become one). -/
theorem logMono_rv (a₁ a : UE) (t v : ℝ) (c₁ c : ℚ) (k₁ k : ℤ) (hk₁ : k₁ ≠ 0) (hc₁ : 0 < c₁)
    (hc : 0 < c) (hv : v ≠ 0) (h₁ : rv a₁ t = c₁ * v ^ k₁) (h : rv a t = c * v ^ k) :
    rv (.log a) t = rv (.add (.mul (.cst ((k : ℚ) / k₁)) (.log a₁))
      (.mul (.cst (1 / (k₁ : ℚ))) (.log (.cst (c ^ k₁ / c₁ ^ k))))) t := by
  change Real.log (rv a t) = (((k : ℚ) / k₁ : ℚ) : ℝ) * Real.log (rv a₁ t) +
    ((1 / (k₁ : ℚ) : ℚ) : ℝ) * Real.log (((c ^ k₁ / c₁ ^ k : ℚ)) : ℝ)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc₁' : (0 : ℝ) < c₁ := by exact_mod_cast hc₁
  have hk' : (k₁ : ℝ) ≠ 0 := by exact_mod_cast hk₁
  rw [h, h₁, Real.log_mul hc'.ne' (zpow_ne_zero _ hv),
    Real.log_mul hc₁'.ne' (zpow_ne_zero _ hv), Real.log_zpow, Real.log_zpow]
  push_cast
  rw [Real.log_div (zpow_ne_zero _ hc'.ne') (zpow_ne_zero _ hc₁'.ne'), Real.log_zpow,
    Real.log_zpow]
  field_simp
  ring

end RM

end Uni
