import RischTragerBronstein.Mixed.RealModel

/-!
# Real odd roots, and denominators taken out of radicals (a168)

Identities of the real functions behind two readings of the CLI:

* **Odd roots** (a162's `a162PowText`, odd `n`). `RM.rv` reads `root(n, b)` as `rpow`, which for
  `b < 0` is not a real root (`(−8)^(1/3)` is `2 cos(π/3)` there), so a162 stated
  `root(n, aⁿ) = a` only where `a ≥ 0`. Here the real odd root `oddRt n b` (the real `y` with
  `yⁿ = b`: `oddRt_pow_self`) has its own semantics `rvO` (every `root(n, ·)` with `n` odd read
  as `oddRt n`), and
  - `oddRt_pow`, `rootPowOdd_rvO`: `root(n, aⁿ) = a` at every real point, any sign;
  - `rvO_eq_rv`: `rvO = rv` where the radicands are positive (`PosAt`): the principal root;
  - `replR`, `rvO_replR`: replacing the node `root(n, b)` by `a` in any expression keeps its real
    function when `b = aⁿ` (odd `n`).
* **Denominators out of radicals** (asech, acsch beside radicals: the parser reads
  `asech u = log(1/u + √(1/u² − 1))`, `acsch u = log(1/u + √(1/u² + 1))`):
  - `rootDen_rv`: `root(n, P / K^{n m}) = root(n, P) / |K|^m` for even `n` where `P ≥ 0`
    (`√(16/x⁴ − 1) = √(16 − x⁴)/x²`, `√(1 + L⁻²) = √(1 + L²)/|L|`);
  - `rootDenPos_rv`, `rootDenNeg_rv`: `|K|^m = K^m` where `K > 0`, `(−K)^m` where `K < 0`.

No axiom: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Uni

namespace RM

open UE

/-- The node `root(n, b)` replaced by `a`. -/
def replR (n : ℕ) (b a : UE) : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add u v => .add (replR n b a u) (replR n b a v)
  | .mul u v => .mul (replR n b a u) (replR n b a v)
  | .neg u => .neg (replR n b a u)
  | .inv u => .inv (replR n b a u)
  | .root m u => if m = n ∧ u = b then a else .root m (replR n b a u)
  | .exp u => .exp (replR n b a u)
  | .log u => .log (replR n b a u)
  | .atan u => .atan (replR n b a u)

noncomputable section

/-! ### The real odd root -/

/-- **The real odd root**: `b^(1/n)` for `b ≥ 0`, `−(−b)^(1/n)` for `b < 0`. -/
def oddRt (n : ℕ) (b : ℝ) : ℝ := if 0 ≤ b then b ^ ((n : ℝ)⁻¹) else -((-b) ^ ((n : ℝ)⁻¹))

lemma oddRt_of_nonneg (n : ℕ) {b : ℝ} (hb : 0 ≤ b) : oddRt n b = b ^ ((n : ℝ)⁻¹) := if_pos hb

/-- **`oddRt n (aⁿ) = a`** for odd `n`, at every real `a`. -/
theorem oddRt_pow {n : ℕ} (hn : Odd n) (a : ℝ) : oddRt n (a ^ n) = a := by
  have hn0 : n ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hn)
  by_cases ha : 0 ≤ a
  · rw [oddRt_of_nonneg n (pow_nonneg ha n), Real.pow_rpow_inv_natCast ha hn0]
  · have ha' : a < 0 := lt_of_not_ge ha
    have hneg : a ^ n < 0 := hn.pow_neg ha'
    unfold oddRt
    rw [if_neg (not_le.mpr hneg), ← hn.neg_pow,
      Real.pow_rpow_inv_natCast (neg_nonneg.mpr ha'.le) hn0, neg_neg]

/-- **`oddRt n b` is a real `n`-th root of `b`** (odd `n`). -/
theorem oddRt_pow_self {n : ℕ} (hn : Odd n) (b : ℝ) : oddRt n b ^ n = b := by
  have hn0 : n ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hn)
  by_cases hb : 0 ≤ b
  · rw [oddRt_of_nonneg n hb, Real.rpow_inv_natCast_pow hb hn0]
  · unfold oddRt
    rw [if_neg hb, hn.neg_pow, Real.rpow_inv_natCast_pow (by linarith) hn0, neg_neg]

/-- **The real functions with real odd roots**: as `rv`, with `root(n, ·)` for odd `n` the real
odd root. -/
def rvO : UE → ℝ → ℝ
  | .x => id
  | .cst q => fun _ ↦ (q : ℝ)
  | .add a b => rvO a + rvO b
  | .mul a b => rvO a * rvO b
  | .neg a => -rvO a
  | .inv a => (rvO a)⁻¹
  | .root n a => fun t ↦ if n % 2 = 1 then oddRt n (rvO a t) else rvO a t ^ ((n : ℝ)⁻¹)
  | .exp a => fun t ↦ Real.exp (rvO a t)
  | .log a => fun t ↦ Real.log (rvO a t)
  | .atan a => fun t ↦ Real.arctan (rvO a t)

/-- **Where the radicands are positive, `rvO` is `rv`** (the principal roots). -/
theorem rvO_eq_rv (t : ℝ) : ∀ e : UE, PosAt t e → rvO e t = rv e t
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    change rvO a t + rvO b t = rv a t + rv b t
    rw [rvO_eq_rv t a h.1, rvO_eq_rv t b h.2]
  | .mul a b, h => by
    change rvO a t * rvO b t = rv a t * rv b t
    rw [rvO_eq_rv t a h.1, rvO_eq_rv t b h.2]
  | .neg a, h => by
    change -rvO a t = -rv a t
    rw [rvO_eq_rv t a h]
  | .inv a, h => by
    change (rvO a t)⁻¹ = (rv a t)⁻¹
    rw [rvO_eq_rv t a h]
  | .root n a, h => by
    have ha := rvO_eq_rv t a h.1
    change (if n % 2 = 1 then oddRt n (rvO a t) else rvO a t ^ ((n : ℝ)⁻¹)) =
      rv a t ^ ((n : ℝ)⁻¹)
    rw [ha]
    split_ifs
    · exact oddRt_of_nonneg n h.2.le
    · rfl
  | .exp a, h => by
    change Real.exp (rvO a t) = Real.exp (rv a t)
    rw [rvO_eq_rv t a h]
  | .log a, h => by
    change Real.log (rvO a t) = Real.log (rv a t)
    rw [rvO_eq_rv t a h.1]
  | .atan a, h => by
    change Real.arctan (rvO a t) = Real.arctan (rv a t)
    rw [rvO_eq_rv t a h]

/-- **`root(n, aⁿ) = a` for odd `n` at every real point**, with the real odd root. -/
theorem rootPowOdd_rvO {n : ℕ} (hn : Odd n) (a b : UE) (t : ℝ) (hb : rvO b t = rvO a t ^ n) :
    rvO (.root n b) t = rvO a t := by
  have h1 : n % 2 = 1 := Nat.odd_iff.mp hn
  change (if n % 2 = 1 then oddRt n (rvO b t) else rvO b t ^ ((n : ℝ)⁻¹)) = rvO a t
  rw [if_pos h1, hb, oddRt_pow hn]

/-- **The reading of `root(n, b)` as `a`** (`b = aⁿ`, odd `n`) keeps the real function of any
expression, at every real point. -/
theorem rvO_replR {n : ℕ} (hn : Odd n) {a b : UE} (hb : ∀ t, rvO b t = rvO a t ^ n) :
    ∀ (e : UE) (t : ℝ), rvO (replR n b a e) t = rvO e t
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add u v, t => by
    change rvO (replR n b a u) t + rvO (replR n b a v) t = rvO u t + rvO v t
    rw [rvO_replR hn hb u t, rvO_replR hn hb v t]
  | .mul u v, t => by
    change rvO (replR n b a u) t * rvO (replR n b a v) t = rvO u t * rvO v t
    rw [rvO_replR hn hb u t, rvO_replR hn hb v t]
  | .neg u, t => by
    change -rvO (replR n b a u) t = -rvO u t
    rw [rvO_replR hn hb u t]
  | .inv u, t => by
    change (rvO (replR n b a u) t)⁻¹ = (rvO u t)⁻¹
    rw [rvO_replR hn hb u t]
  | .root m u, t => by
    unfold replR
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact (rootPowOdd_rvO hn a u t (hb t)).symm
    · change (if m % 2 = 1 then oddRt m (rvO (replR n b a u) t)
          else rvO (replR n b a u) t ^ ((m : ℝ)⁻¹)) =
        (if m % 2 = 1 then oddRt m (rvO u t) else rvO u t ^ ((m : ℝ)⁻¹))
      rw [rvO_replR hn hb u t]
  | .exp u, t => by
    change Real.exp (rvO (replR n b a u) t) = Real.exp (rvO u t)
    rw [rvO_replR hn hb u t]
  | .log u, t => by
    change Real.log (rvO (replR n b a u) t) = Real.log (rvO u t)
    rw [rvO_replR hn hb u t]
  | .atan u, t => by
    change Real.arctan (rvO (replR n b a u) t) = Real.arctan (rvO u t)
    rw [rvO_replR hn hb u t]

/-! ### Denominators out of radicals -/

/-- **`root(n, P / K^{n m}) = root(n, P) / |K|^m`** for even `n`, where `P ≥ 0`. -/
theorem rootDen_rv (n m : ℕ) (hn : n ≠ 0) (he : Even n) (P K b : UE) (t : ℝ)
    (hb : rv b t = rv P t / rv K t ^ (n * m)) (hP : 0 ≤ rv P t) :
    rv (.root n b) t = rv (.root n P) t / |rv K t| ^ m := by
  change rv b t ^ ((n : ℝ)⁻¹) = rv P t ^ ((n : ℝ)⁻¹) / |rv K t| ^ m
  have hk : rv K t ^ (n * m) = (|rv K t| ^ m) ^ n := by
    rw [← pow_mul, mul_comm m n, ← (he.mul_right m).pow_abs]
  rw [hb, hk, Real.div_rpow hP (pow_nonneg (pow_nonneg (abs_nonneg _) _) _),
    Real.pow_rpow_inv_natCast (pow_nonneg (abs_nonneg _) _) hn]

/-- The same where `K > 0`: `root(n, P) / K^m`. -/
theorem rootDenPos_rv (n m : ℕ) (hn : n ≠ 0) (he : Even n) (P K b : UE) (t : ℝ)
    (hb : rv b t = rv P t / rv K t ^ (n * m)) (hP : 0 ≤ rv P t) (hK : 0 < rv K t) :
    rv (.root n b) t = rv (.root n P) t / rv K t ^ m := by
  rw [rootDen_rv n m hn he P K b t hb hP, abs_of_pos hK]

/-- The same where `K < 0`: `root(n, P) / (−K)^m`. -/
theorem rootDenNeg_rv (n m : ℕ) (hn : n ≠ 0) (he : Even n) (P K b : UE) (t : ℝ)
    (hb : rv b t = rv P t / rv K t ^ (n * m)) (hP : 0 ≤ rv P t) (hK : rv K t < 0) :
    rv (.root n b) t = rv (.root n P) t / (-rv K t) ^ m := by
  rw [rootDen_rv n m hn he P K b t hb hP, abs_of_neg hK]

end

end RM

end Uni
