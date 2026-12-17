import RischTragerBronstein.Mixed.RealModel
import RischTragerBronstein.Mixed.LamTower

/-!
# Constant offsets of logarithms, read as a constant node (a154)

`log(3x)/(log x + 1)`, `log(4x²)/(x (log x + 2))`, `(log(2x) − log x) e^{x²}`: the logarithms of
products are split, `log(u v) = log u + log v`, `log(1/u) = −log u`, `log(c)` for a rational
`c` kept as the constant node `log(cst c)` (`log 1 = 0`), and the constant logarithms are then
written over one base, `log(b^k) = k log b` (`log 4 = 2 log 2`, `log(1/8) = −3 log 2`). The
expression read this way has the same real values (`RM.rv`, the real logarithm `Real.log`, which
is `log |·|`) wherever the arguments of its logarithms are nonzero:

* `lspl` (`lspl_rv`): the logarithm of a product of factors, split;
* `lcRw` (`lcRw_rv`): every logarithm of the expression split;
* `cbRw b` (`cbRw_rv`): every `log(cst q)` with `q = b^k` (checked: `b ^ k = q`) read as
  `k · log(cst b)` — unconditional;
* **`lcRead b e = cbRw b (lcRw e)`**, **`lcRead_rv`**: `rv (lcRead b e) t = rv e t` when the
  arguments of the logarithms of `e` are nonzero at `t` (`LogNZ t e`);
* **`lamRead_real`**: the answer of `lamDecide` on the reading is the truth about the function of
  the reading (`uok_real`; `log c` transcendental by Schanuel's theorem, `realizes_R`), whose real
  values are those of the input (`lcRead_rv`);
* `expLog_rv`: `exp(k log u) = u^k` for `u > 0` (the reading of `sinh(log x) = (x − 1/x)/2`
  beside sines and cosines, `PE.powRead`).

The deciders then see `log c` as the constant node of `Realizes` (transcendental: `realizes_R`,
by Schanuel's theorem in the real model; `LamTower.lean` decides over `ℚ(log c)`).
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- **The logarithm of a product, split**: `log(u v) = log u + log v`, `log(1/u) = −log u`,
`log 1 = 0`, the other factors kept. -/
def lspl : UE → UE
  | .mul a b => .add (lspl a) (lspl b)
  | .inv a => .neg (lspl a)
  | .cst q => if q = 1 then .cst 0 else .log (.cst q)
  | .x => .log .x
  | .add a b => .log (.add a b)
  | .neg a => .log (.neg a)
  | .root n a => .log (.root n a)
  | .exp a => .log (.exp a)
  | .log a => .log (.log a)
  | .atan a => .log (.atan a)

/-- **Every logarithm of the expression split** (`lspl`, inside out). -/
def lcRw : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (lcRw a) (lcRw b)
  | .mul a b => .mul (lcRw a) (lcRw b)
  | .neg a => .neg (lcRw a)
  | .inv a => .inv (lcRw a)
  | .root n a => .root n (lcRw a)
  | .exp a => .exp (lcRw a)
  | .log a => lspl (lcRw a)
  | .atan a => .atan (lcRw a)

/-- The exponent `k` with `b ^ k = q` (untrusted search, `|k| ≤ 64`; checked by `cbRw`). -/
def cbK (b q : ℚ) : Option ℤ :=
  (List.range 65).findSome? fun n ↦
    if b ^ n = q then some (n : ℤ) else if b ^ n = q⁻¹ then some (-(n : ℤ)) else none

/-- The constant logarithm `log q` over the base `b`: `k · log b` when `b ^ k = q`. -/
def cbLog (b q : ℚ) : UE :=
  match cbK b q with
  | some k =>
    if b ^ k = q then (if k = 1 then .log (.cst b) else .mul (.cst k) (.log (.cst b)))
    else .log (.cst q)
  | none => .log (.cst q)

/-- **The constant logarithms over the base `b`.** -/
def cbRw (b : ℚ) : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b' => .add (cbRw b a) (cbRw b b')
  | .mul a b' => .mul (cbRw b a) (cbRw b b')
  | .neg a => .neg (cbRw b a)
  | .inv a => .inv (cbRw b a)
  | .root n a => .root n (cbRw b a)
  | .exp a => .exp (cbRw b a)
  | .log a =>
    match a with
    | .cst q => cbLog b q
    | _ => .log (cbRw b a)
  | .atan a => .atan (cbRw b a)

/-- **The reading of the constant offsets of the logarithms**: split, then over the base `b`. -/
def lcRead (b : ℚ) (e : UE) : UE := cbRw b (lcRw e)

namespace RM

/-- The arguments of the logarithms of `e` are nonzero at `t`. -/
def LogNZ (t : ℝ) : UE → Prop
  | .x => True
  | .cst _ => True
  | .add a b => LogNZ t a ∧ LogNZ t b
  | .mul a b => LogNZ t a ∧ LogNZ t b
  | .neg a => LogNZ t a
  | .inv a => LogNZ t a
  | .root _ a => LogNZ t a
  | .exp a => LogNZ t a
  | .log a => LogNZ t a ∧ rv a t ≠ 0
  | .atan a => LogNZ t a

/-- **`lspl` has the value of the logarithm** where the argument is nonzero. -/
theorem lspl_rv (t : ℝ) : ∀ a : UE, rv a t ≠ 0 → rv (lspl a) t = Real.log (rv a t)
  | .mul a b, h => by
    have h' : rv a t * rv b t ≠ 0 := h
    rw [lspl, rv, Pi.add_apply, lspl_rv t a (left_ne_zero_of_mul h'),
      lspl_rv t b (right_ne_zero_of_mul h')]
    exact (Real.log_mul (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')).symm
  | .inv a, h => by
    have h' : (rv a t)⁻¹ ≠ 0 := h
    have ha : rv a t ≠ 0 := fun h0 ↦ h' (by rw [h0, inv_zero])
    rw [lspl, rv, Pi.neg_apply, lspl_rv t a ha]
    change -Real.log (rv a t) = Real.log ((rv a t)⁻¹)
    rw [Real.log_inv]
  | .cst q, _ => by
    unfold lspl
    split_ifs with hq
    · subst hq; simp [rv]
    · rfl
  | .x, _ => rfl
  | .add _ _, _ => rfl
  | .neg _, _ => rfl
  | .root _ _, _ => rfl
  | .exp _, _ => rfl
  | .log _, _ => rfl
  | .atan _, _ => rfl

/-- **`lcRw` keeps the real values** where the arguments of the logarithms are nonzero. -/
theorem lcRw_rv (t : ℝ) : ∀ e : UE, LogNZ t e → rv (lcRw e) t = rv e t
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [lcRw, rv, Pi.add_apply, lcRw_rv t a h.1, lcRw_rv t b h.2]
  | .mul a b, h => by
    simp only [lcRw, rv, Pi.mul_apply, lcRw_rv t a h.1, lcRw_rv t b h.2]
  | .neg a, h => by simp only [lcRw, rv, Pi.neg_apply, lcRw_rv t a h]
  | .inv a, h => by simp only [lcRw, rv, Pi.inv_apply, lcRw_rv t a h]
  | .root n a, h => by simp only [lcRw, rv, lcRw_rv t a h]
  | .exp a, h => by simp only [lcRw, rv, lcRw_rv t a h]
  | .log a, h => by
    have ha := lcRw_rv t a h.1
    rw [lcRw, lspl_rv t _ (by rw [ha]; exact h.2), ha]
    rfl
  | .atan a, h => by simp only [lcRw, rv, lcRw_rv t a h]

/-- `cbLog` has the value of the logarithm. -/
lemma cbLog_rv (b q : ℚ) (t : ℝ) : rv (cbLog b q) t = Real.log (q : ℝ) := by
  unfold cbLog
  split
  · rename_i k _
    split_ifs with hk hk1
    · subst hk1
      rw [← hk, zpow_one]
      rfl
    · change (k : ℚ) * Real.log (b : ℝ) = Real.log (q : ℝ)
      rw [← hk, Rat.cast_zpow, Real.log_zpow]
      push_cast; ring
    · rfl
  · rfl

/-- **`cbRw` keeps the real values** (no hypothesis: `log(b^k) = k log b` for the real
logarithm). -/
theorem cbRw_rv (b : ℚ) (t : ℝ) : ∀ e : UE, rv (cbRw b e) t = rv e t
  | .x => rfl
  | .cst _ => rfl
  | .add a c => by simp only [cbRw, rv, Pi.add_apply, cbRw_rv b t a, cbRw_rv b t c]
  | .mul a c => by simp only [cbRw, rv, Pi.mul_apply, cbRw_rv b t a, cbRw_rv b t c]
  | .neg a => by simp only [cbRw, rv, Pi.neg_apply, cbRw_rv b t a]
  | .inv a => by simp only [cbRw, rv, Pi.inv_apply, cbRw_rv b t a]
  | .root n a => by simp only [cbRw, rv, cbRw_rv b t a]
  | .exp a => by simp only [cbRw, rv, cbRw_rv b t a]
  | .log a => by
    cases a with
    | cst q => exact cbLog_rv b q t
    | x => rfl
    | add a₁ a₂ =>
      change Real.log (rv (cbRw b (.add a₁ a₂)) t) = Real.log (rv (.add a₁ a₂) t)
      rw [cbRw_rv b t (.add a₁ a₂)]
    | mul a₁ a₂ =>
      change Real.log (rv (cbRw b (.mul a₁ a₂)) t) = Real.log (rv (.mul a₁ a₂) t)
      rw [cbRw_rv b t (.mul a₁ a₂)]
    | neg a₁ =>
      change Real.log (rv (cbRw b (.neg a₁)) t) = Real.log (rv (.neg a₁) t)
      rw [cbRw_rv b t (.neg a₁)]
    | inv a₁ =>
      change Real.log (rv (cbRw b (.inv a₁)) t) = Real.log (rv (.inv a₁) t)
      rw [cbRw_rv b t (.inv a₁)]
    | root n a₁ =>
      change Real.log (rv (cbRw b (.root n a₁)) t) = Real.log (rv (.root n a₁) t)
      rw [cbRw_rv b t (.root n a₁)]
    | exp a₁ =>
      change Real.log (rv (cbRw b (.exp a₁)) t) = Real.log (rv (.exp a₁) t)
      rw [cbRw_rv b t (.exp a₁)]
    | log a₁ =>
      change Real.log (rv (cbRw b (.log a₁)) t) = Real.log (rv (.log a₁) t)
      rw [cbRw_rv b t (.log a₁)]
    | atan a₁ =>
      change Real.log (rv (cbRw b (.atan a₁)) t) = Real.log (rv (.atan a₁) t)
      rw [cbRw_rv b t (.atan a₁)]
  | .atan a => by simp only [cbRw, rv, cbRw_rv b t a]

/-- **The reading of the constant offsets keeps the real values** wherever the arguments of the
logarithms of the input are nonzero. -/
theorem lcRead_rv (b : ℚ) (t : ℝ) (e : UE) (h : LogNZ t e) : rv (lcRead b e) t = rv e t := by
  rw [lcRead, cbRw_rv, lcRw_rv t e h]

/-- **`lamDecide` on the reading decides the function of the reading** (germs at `z₀` of the
complex functions, `Good z₀ ov`; `uok_real`): with `lcRead_rv`, whose real values are those of the
input wherever the arguments of its logarithms are nonzero. -/
theorem lamRead_real (b : ℚ) (e : UE) {ans : Bool} (h : lamDecide (lcRead b e) = some ans)
    (z₀ : ℂ) (ov : UE → Option ℂ) (hg : Good z₀ ov (lcRead b e)) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov (lcRead b e)) :=
  uok_real lamDecide_ok h z₀ ov hg

/-- **`exp(k log u) = u^k`** for `u > 0` (the reading `sinh(log x) = (x − 1/x)/2`). -/
theorem expLog_rv (k : ℤ) (u : UE) (t : ℝ) (hu : 0 < rv u t) :
    rv (.exp (.mul (.cst k) (.log u))) t = rv u t ^ k := by
  change Real.exp ((k : ℚ) * Real.log (rv u t)) = rv u t ^ k
  rw [show ((k : ℚ) : ℝ) = (k : ℝ) by push_cast; rfl, ← Real.log_zpow, Real.exp_log (zpow_pos hu k)]

end RM

end Uni
