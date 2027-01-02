import RischTragerBronstein.Mixed.GoodPoint

/-!
# Balls with Gaussian rational centres (a296)

`Uni.RM.gk` encloses the value of an expression at a rational point in a rational interval, so
it knows nothing of a value that is not real: `exp(i/2)`, or anything at a point off the real
line. Here a value is enclosed in a disc `Bl`: centre `re + im·i` with `re`, `im` rational,
radius `r` rational; `Bl.mem B v : ‖v − c‖ ≤ r`.

* `Bl.add`, `neg`, `mul`, `mulI`, `inv` (for a disc that excludes `0`, `Bl.nz`), `rnd` (centre
  rounded to `2⁻⁶⁰`), with `mem_add`, `mem_neg`, `mem_mul`, `mem_mulI`, `mem_inv`, `mem_rnd`;
* `Bl.exp?`: the exponential, by the Taylor polynomial of degree 13 at the centre
  (`Complex.exp_bound`) after halving the argument at most 7 times; `mem_exp`;
* `Bl.slit`: the disc is in the slit plane (`mem_slit`).
-/

open Complex

namespace Uni.C296

open Uni.RM

/-- A disc: centre `re + im·i`, radius `r`. -/
structure Bl where
  re : ℚ
  im : ℚ
  r : ℚ

/-- `a + b·i`. -/
noncomputable def toC (a b : ℚ) : ℂ := (a : ℂ) + (b : ℂ) * I

/-- The centre. -/
noncomputable def Bl.c (B : Bl) : ℂ := toC B.re B.im

/-- The value `v` is in the disc. -/
def Bl.mem (B : Bl) (v : ℂ) : Prop := ‖v - B.c‖ ≤ (B.r : ℝ)

lemma Bl.r_nonneg {B : Bl} {v : ℂ} (h : B.mem v) : (0 : ℝ) ≤ B.r := (norm_nonneg _).trans h

lemma toC_re (a b : ℚ) : (toC a b).re = a := by simp [toC]

lemma toC_im (a b : ℚ) : (toC a b).im = b := by simp [toC]

lemma toC_add (a b c d : ℚ) : toC a b + toC c d = toC (a + c) (b + d) := by
  simp only [toC]; push_cast; ring

lemma toC_neg (a b : ℚ) : -toC a b = toC (-a) (-b) := by
  simp only [toC]; push_cast; ring

lemma toC_mul (a b c d : ℚ) : toC a b * toC c d = toC (a * c - b * d) (a * d + b * c) := by
  simp only [toC]; push_cast
  linear_combination ((b : ℂ) * d) * I_sq

lemma norm_toC_le (a b : ℚ) : ‖toC a b‖ ≤ ((|a| + |b| : ℚ) : ℝ) := by
  have h := Complex.norm_le_abs_re_add_abs_im (toC a b)
  rw [toC_re, toC_im] at h
  push_cast
  exact h

lemma le_norm_toC (a b : ℚ) : ((max |a| |b| : ℚ) : ℝ) ≤ ‖toC a b‖ := by
  have h1 := Complex.abs_re_le_norm (toC a b)
  have h2 := Complex.abs_im_le_norm (toC a b)
  rw [toC_re] at h1
  rw [toC_im] at h2
  push_cast
  exact max_le h1 h2

/-- An upper bound of the norm of the centre. -/
def Bl.U (B : Bl) : ℚ := |B.re| + |B.im|

/-- A lower bound of the norm of the centre. -/
def Bl.L (B : Bl) : ℚ := max |B.re| |B.im|

lemma Bl.norm_c_le (B : Bl) : ‖B.c‖ ≤ (B.U : ℝ) := norm_toC_le _ _

lemma Bl.le_norm_c (B : Bl) : (B.L : ℝ) ≤ ‖B.c‖ := le_norm_toC _ _

/-- The disc of a rational number. -/
def Bl.ofQ (q : ℚ) : Bl := ⟨q, 0, 0⟩

lemma mem_ofQ (q : ℚ) : (Bl.ofQ q).mem (q : ℂ) := by
  simp [Bl.mem, Bl.ofQ, Bl.c, toC]

def Bl.add (A B : Bl) : Bl := ⟨A.re + B.re, A.im + B.im, A.r + B.r⟩

lemma mem_add {A B : Bl} {v w : ℂ} (hv : A.mem v) (hw : B.mem w) : (A.add B).mem (v + w) := by
  unfold Bl.mem at *
  have e : v + w - (A.add B).c = (v - A.c) + (w - B.c) := by
    simp only [Bl.add, Bl.c, ← toC_add]; ring
  rw [e]
  push_cast [Bl.add]
  exact (norm_add_le _ _).trans (add_le_add hv hw)

def Bl.neg (A : Bl) : Bl := ⟨-A.re, -A.im, A.r⟩

lemma mem_neg {A : Bl} {v : ℂ} (hv : A.mem v) : A.neg.mem (-v) := by
  unfold Bl.mem at *
  have e : -v - A.neg.c = -(v - A.c) := by
    simp only [Bl.neg, Bl.c, ← toC_neg]; ring
  rw [e, norm_neg]
  exact hv

def Bl.mul (A B : Bl) : Bl :=
  ⟨A.re * B.re - A.im * B.im, A.re * B.im + A.im * B.re, A.U * B.r + A.r * B.U + A.r * B.r⟩

lemma mem_mul {A B : Bl} {v w : ℂ} (hv : A.mem v) (hw : B.mem w) : (A.mul B).mem (v * w) := by
  have hA := Bl.r_nonneg hv
  have hB := Bl.r_nonneg hw
  unfold Bl.mem at *
  have e : v * w - (A.mul B).c = A.c * (w - B.c) + (v - A.c) * B.c + (v - A.c) * (w - B.c) := by
    simp only [Bl.mul, Bl.c, ← toC_mul]; ring
  rw [e]
  have h1 : ‖A.c * (w - B.c)‖ ≤ (A.U : ℝ) * B.r := by
    rw [norm_mul]; exact mul_le_mul A.norm_c_le hw (norm_nonneg _) ((norm_nonneg _).trans A.norm_c_le)
  have h2 : ‖(v - A.c) * B.c‖ ≤ (A.r : ℝ) * B.U := by
    rw [norm_mul]; exact mul_le_mul hv B.norm_c_le (norm_nonneg _) hA
  have h3 : ‖(v - A.c) * (w - B.c)‖ ≤ (A.r : ℝ) * B.r := by
    rw [norm_mul]; exact mul_le_mul hv hw (norm_nonneg _) hA
  push_cast [Bl.mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- Multiplication by `i`. -/
def Bl.mulI (A : Bl) : Bl := ⟨-A.im, A.re, A.r⟩

lemma mem_mulI {A : Bl} {v : ℂ} (hv : A.mem v) : A.mulI.mem (v * I) := by
  unfold Bl.mem at *
  have e : v * I - A.mulI.c = (v - A.c) * I := by
    simp only [Bl.mulI, Bl.c, toC]; push_cast
    linear_combination (A.im : ℂ) * I_sq
  rw [e, norm_mul, Complex.norm_I, mul_one]
  exact hv

lemma sub_rdD_le (q : ℚ) : q - rdD q ≤ 1 / 2 ^ 60 := by
  unfold rdD
  have h := Int.lt_floor_add_one (q * 2 ^ 60)
  have h2 : (0 : ℚ) < 2 ^ 60 := by positivity
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
  linarith

/-- The centre rounded to the grid `2⁻⁶⁰`, the radius enlarged. -/
def Bl.rnd (A : Bl) : Bl := ⟨rdD A.re, rdD A.im, rdU (A.r + 2 / 2 ^ 60)⟩

lemma mem_rnd {A : Bl} {v : ℂ} (hv : A.mem v) : A.rnd.mem v := by
  unfold Bl.mem at *
  have e : v - A.rnd.c = (v - A.c) + toC (A.re - rdD A.re) (A.im - rdD A.im) := by
    simp only [Bl.rnd, Bl.c, toC]; push_cast; ring
  have h1 := norm_toC_le (A.re - rdD A.re) (A.im - rdD A.im)
  have h2 : (|A.re - rdD A.re| + |A.im - rdD A.im| : ℚ) ≤ 2 / 2 ^ 60 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (rdD_le _)), abs_of_nonneg (sub_nonneg.mpr (rdD_le _))]
    have := sub_rdD_le A.re
    have := sub_rdD_le A.im
    linarith
  have h3 : ((|A.re - rdD A.re| + |A.im - rdD A.im| : ℚ) : ℝ) ≤ ((2 / 2 ^ 60 : ℚ) : ℝ) := by
    exact_mod_cast h2
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h4 : ((A.r + 2 / 2 ^ 60 : ℚ) : ℝ) ≤ (rdU (A.r + 2 / 2 ^ 60) : ℝ) := le_rdU' _
  have h5 : ((A.r + 2 / 2 ^ 60 : ℚ) : ℝ) = (A.r : ℝ) + ((2 / 2 ^ 60 : ℚ) : ℝ) := by push_cast; ring
  show _ ≤ ((rdU (A.r + 2 / 2 ^ 60) : ℚ) : ℝ)
  linarith

/-- The disc excludes `0`. -/
def Bl.nz (A : Bl) : Bool := decide (A.r < A.L)

lemma mem_nz {A : Bl} {v : ℂ} (hv : A.mem v) (h : A.nz = true) :
    (0 : ℝ) < (A.L : ℝ) - A.r ∧ (A.L : ℝ) - A.r ≤ ‖v‖ := by
  simp only [Bl.nz, decide_eq_true_eq] at h
  have h' : (A.r : ℝ) < A.L := by exact_mod_cast h
  refine ⟨by linarith, ?_⟩
  unfold Bl.mem at hv
  have h1 := A.le_norm_c
  have h2 : ‖A.c‖ ≤ ‖v‖ + ‖v - A.c‖ := by
    have := norm_sub_le v (v - A.c)
    simpa using this
  linarith

/-- The reciprocal of a disc that excludes `0`. -/
def Bl.inv (A : Bl) : Bl :=
  ⟨A.re / (A.re ^ 2 + A.im ^ 2), -A.im / (A.re ^ 2 + A.im ^ 2), A.r / (A.L * (A.L - A.r))⟩

lemma mem_inv {A : Bl} {v : ℂ} (hv : A.mem v) (h : A.nz = true) : A.inv.mem v⁻¹ := by
  obtain ⟨hpos, hlv⟩ := mem_nz hv h
  have hr := Bl.r_nonneg hv
  have hL : (0 : ℝ) < A.L := by linarith
  have hc : (0 : ℝ) < ‖A.c‖ := hL.trans_le A.le_norm_c
  have hc0 : A.c ≠ 0 := norm_pos_iff.mp hc
  have hv0 : v ≠ 0 := norm_pos_iff.mp (hpos.trans_le hlv)
  have hN : (A.re ^ 2 + A.im ^ 2 : ℚ) ≠ 0 := by
    intro h0
    have h1 : A.re = 0 := by nlinarith [sq_nonneg A.re, sq_nonneg A.im]
    have h2 : A.im = 0 := by nlinarith [sq_nonneg A.re, sq_nonneg A.im]
    apply hc0
    simp [Bl.c, toC, h1, h2]
  have hNc : ((A.re : ℂ) ^ 2 + (A.im : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hN
  have hinv : A.inv.c = A.c⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simp only [Bl.inv, Bl.c, toC]
    push_cast
    field_simp
    linear_combination (-(A.im : ℂ) ^ 2) * I_sq
  unfold Bl.mem at *
  rw [hinv, inv_sub_inv hv0 hc0, norm_div, norm_mul, norm_sub_rev]
  have hden : (A.L : ℝ) * (A.L - A.r) ≤ ‖v‖ * ‖A.c‖ := by
    rw [mul_comm]
    exact mul_le_mul hlv A.le_norm_c hL.le (hpos.le.trans hlv)
  have hcast : ((A.inv.r : ℚ) : ℝ) = (A.r : ℝ) / ((A.L : ℝ) * (A.L - A.r)) := by
    simp only [Bl.inv]; push_cast; ring
  rw [hcast]
  exact div_le_div₀ hr hv (mul_pos hL hpos) hden

/-- The disc is in the slit plane: its real parts are positive, or its imaginary parts are not
zero. -/
def Bl.slit (A : Bl) : Bool := decide (A.r < A.re) || decide (A.r < |A.im|)

lemma mem_slit {A : Bl} {v : ℂ} (hv : A.mem v) (h : A.slit = true) : v ∈ Complex.slitPlane := by
  unfold Bl.mem at hv
  have h1 := (Complex.abs_re_le_norm (v - A.c)).trans hv
  have h2 := (Complex.abs_im_le_norm (v - A.c)).trans hv
  rw [Complex.sub_re, Bl.c, toC_re] at h1
  rw [Complex.sub_im, Bl.c, toC_im] at h2
  rw [Complex.mem_slitPlane_iff]
  simp only [Bl.slit, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · left
    have h' : (A.r : ℝ) < A.re := by exact_mod_cast h
    have := (abs_le.mp h1).1
    linarith
  · right
    intro h0
    have h' : (A.r : ℝ) < |(A.im : ℝ)| := by exact_mod_cast h
    rw [h0, zero_sub, abs_neg] at h2
    linarith

/-! ### The exponential -/

/-- The product of two Gaussian rationals. -/
def gmul (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- `(∑_{m<n} cᵐ/m!, cⁿ/n!)`. -/
def tay (c : ℚ × ℚ) : ℕ → (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((0, 0), (1, 0))
  | n + 1 =>
    let st := tay c n
    ((st.1.1 + st.2.1, st.1.2 + st.2.2), gmul st.2 (c.1 / (n + 1), c.2 / (n + 1)))

lemma tay_spec (c : ℚ × ℚ) : ∀ n : ℕ,
    toC (tay c n).1.1 (tay c n).1.2 =
        ∑ m ∈ Finset.range n, toC c.1 c.2 ^ m / (m.factorial : ℂ) ∧
      toC (tay c n).2.1 (tay c n).2.2 = toC c.1 c.2 ^ n / (n.factorial : ℂ)
  | 0 => by simp [tay, toC]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := tay_spec c n
    constructor
    · rw [Finset.sum_range_succ, ← h1, ← h2]
      simp only [tay, toC_add]
    · have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have e : toC (c.1 / (n + 1)) (c.2 / (n + 1)) = toC c.1 c.2 / ((n : ℂ) + 1) := by
        simp only [toC]; push_cast; field_simp
      simp only [tay, gmul, ← toC_mul]
      rw [h2, e, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp

/-- The bound of `Complex.exp_bound` for 14 terms and an argument of norm at most `1`. -/
def eps14 : ℚ := 15 / (87178291200 * 14)

/-- The exponential of a disc of centre of norm at most `1` and radius at most `1`. -/
def Bl.exp1 (B : Bl) : Bl :=
  let S := (tay (B.re, B.im) 14).1
  ⟨S.1, S.2, eps14 + (|S.1| + |S.2| + eps14) * (2 * B.r)⟩

lemma mem_exp1 {B : Bl} {v : ℂ} (hv : B.mem v) (hU : B.U ≤ 1) (hr : B.r ≤ 1) :
    B.exp1.mem (Complex.exp v) := by
  have hr0 := Bl.r_nonneg hv
  have hc1 : ‖B.c‖ ≤ 1 := B.norm_c_le.trans (by exact_mod_cast hU)
  have hS := (tay_spec (B.re, B.im) 14).1
  set S := (tay (B.re, B.im) 14).1 with hSdef
  have hb := Complex.exp_bound hc1 (n := 14) (by norm_num)
  have he : ‖B.c‖ ^ 14 * (((14 : ℕ).succ : ℝ) * (((14 : ℕ).factorial : ℝ) * ((14 : ℕ) : ℝ))⁻¹) ≤
      (eps14 : ℝ) := by
    have h1 : ‖B.c‖ ^ 14 ≤ 1 := pow_le_one₀ (norm_nonneg _) hc1
    have h2 : (((14 : ℕ).succ : ℝ) * (((14 : ℕ).factorial : ℝ) * ((14 : ℕ) : ℝ))⁻¹) =
        (eps14 : ℝ) := by
      have hf : (14 : ℕ).factorial = 87178291200 := by decide
      rw [hf]; simp only [eps14]; push_cast; ring
    rw [h2]
    have h3 : (0 : ℝ) ≤ (eps14 : ℝ) := by simp only [eps14]; positivity
    calc ‖B.c‖ ^ 14 * (eps14 : ℝ) ≤ 1 * (eps14 : ℝ) := mul_le_mul_of_nonneg_right h1 h3
      _ = _ := one_mul _
  have hcS : ‖Complex.exp B.c - toC S.1 S.2‖ ≤ (eps14 : ℝ) := by
    rw [hS]; exact hb.trans he
  have hexpc : ‖Complex.exp B.c‖ ≤ ((|S.1| + |S.2| : ℚ) : ℝ) + eps14 := by
    have h1 : ‖Complex.exp B.c‖ ≤ ‖toC S.1 S.2‖ + ‖Complex.exp B.c - toC S.1 S.2‖ := by
      have := norm_add_le (toC S.1 S.2) (Complex.exp B.c - toC S.1 S.2)
      simpa using this
    have := norm_toC_le S.1 S.2
    linarith
  have hvc : ‖v - B.c‖ ≤ 1 := hv.trans (by exact_mod_cast hr)
  have h2 : ‖Complex.exp (v - B.c) - 1‖ ≤ 2 * (B.r : ℝ) :=
    (Complex.norm_exp_sub_one_le hvc).trans (by unfold Bl.mem at hv; linarith)
  have e : Complex.exp v - B.exp1.c =
      Complex.exp B.c * (Complex.exp (v - B.c) - 1) + (Complex.exp B.c - toC S.1 S.2) := by
    have : Complex.exp v = Complex.exp B.c * Complex.exp (v - B.c) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]
    simp only [Bl.exp1, Bl.c, ← hSdef]
    ring
  unfold Bl.mem
  rw [e]
  have h3 : ‖Complex.exp B.c * (Complex.exp (v - B.c) - 1)‖ ≤
      (((|S.1| + |S.2| : ℚ) : ℝ) + eps14) * (2 * (B.r : ℝ)) := by
    rw [norm_mul]
    exact mul_le_mul hexpc h2 (norm_nonneg _) ((norm_nonneg _).trans hexpc)
  have hcast : ((B.exp1.r : ℚ) : ℝ) =
      (eps14 : ℝ) + (((|S.1| + |S.2| : ℚ) : ℝ) + eps14) * (2 * (B.r : ℝ)) := by
    simp only [Bl.exp1, ← hSdef]; push_cast; ring
  rw [hcast]
  have := norm_add_le (Complex.exp B.c * (Complex.exp (v - B.c) - 1))
    (Complex.exp B.c - toC S.1 S.2)
  linarith

/-- Half of a disc. -/
def Bl.half (B : Bl) : Bl := ⟨B.re / 2, B.im / 2, B.r / 2⟩

lemma mem_half {B : Bl} {v : ℂ} (hv : B.mem v) : B.half.mem (v / 2) := by
  unfold Bl.mem at *
  have e : v / 2 - B.half.c = (v - B.c) / 2 := by
    simp only [Bl.half, Bl.c, toC]; push_cast; ring
  rw [e, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  simp only [Bl.half]
  push_cast
  linarith

/-- The exponential of a disc: the argument halved at most `k` times, the result squared as
many times. -/
def Bl.expK : ℕ → Bl → Option Bl
  | 0, B => if B.U ≤ 1 ∧ B.r ≤ 1 then some B.exp1.rnd else none
  | k + 1, B =>
    if B.U ≤ 1 ∧ B.r ≤ 1 then some B.exp1.rnd
    else (Bl.expK k B.half).map fun E ↦ (E.mul E).rnd

lemma mem_expK : ∀ (k : ℕ) (B E : Bl) (v : ℂ), B.mem v → Bl.expK k B = some E →
    E.mem (Complex.exp v)
  | 0, B, E, v, hv, h => by
    simp only [Bl.expK] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact mem_rnd (mem_exp1 hv hc.1 hc.2)
  | k + 1, B, E, v, hv, h => by
    simp only [Bl.expK] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact mem_rnd (mem_exp1 hv hc.1 hc.2)
    · obtain ⟨E', hE', rfl⟩ := Option.map_eq_some_iff.mp h
      have h1 := mem_expK k B.half E' (v / 2) (mem_half hv) hE'
      have e : Complex.exp v = Complex.exp (v / 2) * Complex.exp (v / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [e]
      exact mem_rnd (mem_mul h1 h1)

/-- The exponential of a disc (`none` for a large argument). -/
def Bl.exp? (B : Bl) : Option Bl := Bl.expK 7 B

lemma mem_exp {B E : Bl} {v : ℂ} (hv : B.mem v) (h : B.exp? = some E) :
    E.mem (Complex.exp v) := mem_expK 7 B E v hv h

end Uni.C296
