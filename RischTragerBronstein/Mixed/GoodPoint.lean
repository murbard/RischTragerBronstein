import RischTragerBronstein.Mixed.RealModel

/-!
# A checked good point for the real-model theorems (a159)

The theorems of `Mixed/RealModel.lean` and their descendants (`uok_real`, `uoks_real`,
`daDecideH_real`, `lamRead_real`, `tokn_realG`, `trigLinK_realG`, `trigDepK_realG`, …) decide the
germs of the functions at any point `z₀` with `Good z₀ ov e`: the arguments of the nodes
analytic at `z₀`, in the slit plane for a logarithm or a root, an overridden exponential with a
constant argument. This file gives a **checker** `gk ovs t e` at a rational point `t`, with
rational interval enclosures of the real values (rounded outward to `2⁻⁶⁰`; `exp` by its Taylor
polynomial with the remainder of `Real.exp_bound` after `k` halvings; roots by checked
bisection; `log v ∈ [1 − 1/v, v − 1]`, tightened by a165 to `64 (1 − 1/a) ≤ log v ≤ 64 (b − 1)`
with checked `a ≤ v^{1/64} ≤ b`; `arctan v ∈ [−2, 2]`; (a165) the inverse of an expression that
cannot vanish, `nzE`: exponentials, nonzero constants, their products and roots), and its theorem:

* `gk_good`: `gk ovs t e = some r` ⇒ `Good t ov e` (and the function is analytic at `t`), for
  every `ov` whose overridden nodes are in `ovs` with nonzero values;
* `goodPt ovs e`: the first `t` of a fixed list of rationals passing the check; `goodPt_spec`.
-/

open Filter Topology Set

set_option linter.unusedSectionVars false

namespace Uni.RM

/-! ### Outward rounding -/

/-- Rounding down to `2⁻⁶⁰`. -/
def rdD (q : ℚ) : ℚ := (⌊q * 2 ^ 60⌋ : ℚ) / 2 ^ 60

/-- Rounding up to `2⁻⁶⁰`. -/
def rdU (q : ℚ) : ℚ := (⌈q * 2 ^ 60⌉ : ℚ) / 2 ^ 60

lemma rdD_le (q : ℚ) : rdD q ≤ q := by
  unfold rdD; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

lemma le_rdU (q : ℚ) : q ≤ rdU q := by
  unfold rdU; rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _

lemma rdD_nonneg {q : ℚ} (h : 0 ≤ q) : 0 ≤ rdD q := by
  unfold rdD; exact div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
    (by positivity)

lemma rdD_le' (q : ℚ) : (rdD q : ℝ) ≤ q := by exact_mod_cast rdD_le q

lemma le_rdU' (q : ℚ) : (q : ℝ) ≤ rdU q := by exact_mod_cast le_rdU q

/-! ### Bounds for `exp` -/

/-- The Taylor polynomial of `exp` of degree `< 14` and the bound of its remainder (`|s| ≤ 1`). -/
def expS (s : ℚ) : ℚ × ℚ :=
  let S := ∑ m ∈ Finset.range 14, s ^ m / (m.factorial : ℚ)
  let err := |s| ^ 14 * ((15 : ℚ) / ((Nat.factorial 14 : ℚ) * 14))
  (S - err, S + err)

lemma expS_spec {s : ℚ} (hs : |s| ≤ 1) :
    ((expS s).1 : ℝ) ≤ Real.exp s ∧ Real.exp s ≤ (expS s).2 := by
  have hs' : |(s : ℝ)| ≤ 1 := by exact_mod_cast hs
  have hb := Real.exp_bound hs' (n := 14) (by norm_num)
  have hS : ((∑ m ∈ Finset.range 14, s ^ m / (m.factorial : ℚ) : ℚ) : ℝ) =
      ∑ m ∈ Finset.range 14, (s : ℝ) ^ m / (m.factorial : ℝ) := by push_cast; rfl
  have herr : ((|s| ^ 14 * ((15 : ℚ) / ((Nat.factorial 14 : ℚ) * 14)) : ℚ) : ℝ) =
      |(s : ℝ)| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) : ℝ) := by
    push_cast; rfl
  simp only [expS]
  push_cast at hS herr ⊢
  rw [hS, herr]
  constructor <;> linarith [abs_le.mp hb]

/-- `k` squarings with rounding down. -/
def sqItD : ℕ → ℚ → ℚ
  | 0, a => a
  | k + 1, a => sqItD k (rdD (a * a))

/-- `k` squarings with rounding up. -/
def sqItU : ℕ → ℚ → ℚ
  | 0, a => a
  | k + 1, a => sqItU k (rdU (a * a))

lemma sqItD_le : ∀ (k : ℕ) (a : ℚ) (y : ℝ), 0 ≤ a → (a : ℝ) ≤ y → (sqItD k a : ℝ) ≤ y ^ 2 ^ k
  | 0, a, y, _, h => by simpa [sqItD] using h
  | k + 1, a, y, ha, h => by
    have h2 : ((rdD (a * a) : ℚ) : ℝ) ≤ y ^ 2 := by
      refine (rdD_le' _).trans ?_
      push_cast
      have : (0 : ℝ) ≤ a := by exact_mod_cast ha
      nlinarith
    have := sqItD_le k (rdD (a * a)) (y ^ 2) (rdD_nonneg (mul_nonneg ha ha)) h2
    rw [sqItD, pow_succ', pow_mul]
    exact this

lemma le_sqItU : ∀ (k : ℕ) (b : ℚ) (y : ℝ), 0 ≤ y → y ≤ (b : ℝ) → y ^ 2 ^ k ≤ (sqItU k b : ℝ)
  | 0, b, y, _, h => by simpa [sqItU] using h
  | k + 1, b, y, hy, h => by
    have h2 : y ^ 2 ≤ ((rdU (b * b) : ℚ) : ℝ) := by
      refine le_trans ?_ (le_rdU' _)
      push_cast
      nlinarith
    have := le_sqItU k (rdU (b * b)) (y ^ 2) (by positivity) h2
    rw [sqItU, pow_succ', pow_mul]
    exact this

/-- Rational bounds of `exp q`: `q = 2ᵏ s`, `|s| ≤ 1`. -/
def expB (q : ℚ) : Option (ℚ × ℚ) :=
  let k := Nat.log2 (⌈|q|⌉.toNat) + 1
  let s := q / 2 ^ k
  if |s| ≤ 1 then
    let a := rdD (expS s).1
    let b := rdU (expS s).2
    if 0 ≤ a then some (sqItD k a, sqItU k b) else none
  else none

lemma expB_spec {q lo hi : ℚ} (h : expB q = some (lo, hi)) :
    (lo : ℝ) ≤ Real.exp q ∧ Real.exp q ≤ hi := by
  unfold expB at h
  simp only at h
  split_ifs at h with hs ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  set k := Nat.log2 (⌈|q|⌉.toNat) + 1
  set s := q / 2 ^ k
  have hq : (q : ℝ) = (2 ^ k : ℕ) * (s : ℝ) := by
    simp only [s]; push_cast; field_simp
  obtain ⟨h1, h2⟩ := expS_spec hs
  rw [hq, Real.exp_nat_mul]
  constructor
  · exact sqItD_le k _ _ ha ((rdD_le' _).trans h1)
  · exact le_sqItU k _ _ (Real.exp_pos _).le (h2.trans (le_rdU' _))

/-! ### Bounds for the roots: checked bisection -/

/-- Bisection for `v^{1/n}` on `[a, b]` with `aⁿ ≤ v ≤ bⁿ` (untrusted; checked by `rootIv`). -/
def bis (n : ℕ) (v : ℚ) : ℕ → ℚ → ℚ → ℚ × ℚ
  | 0, a, b => (a, b)
  | j + 1, a, b =>
    let m := rdD ((a + b) / 2)
    if m ^ n ≤ v then bis n v j m b else bis n v j a m

/-- Checked bounds of `v^{1/n}` for `v ∈ [lo, hi]`, `0 ≤ lo`. -/
def rootIv (n : ℕ) (lo hi : ℚ) : Option (ℚ × ℚ) :=
  let a := (bis n lo 64 0 (max 1 lo)).1
  let b := (bis n hi 64 0 (max 1 hi)).2
  if 0 ≤ a ∧ a ^ n ≤ lo ∧ 0 ≤ b ∧ hi ≤ b ^ n then some (a, b) else none

lemma le_rpow_inv {n : ℕ} (hn : n ≠ 0) {a v : ℝ} (_ha : 0 ≤ a) (h : a ^ n ≤ v) (hv : 0 ≤ v) :
    a ≤ v ^ ((n : ℝ)⁻¹) := by
  by_contra hlt
  have hlt : v ^ ((n : ℝ)⁻¹) < a := lt_of_not_ge hlt
  have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hv _) hn
  rw [Real.rpow_inv_natCast_pow hv hn] at this
  linarith

lemma rpow_inv_le {n : ℕ} (hn : n ≠ 0) {b v : ℝ} (hb : 0 ≤ b) (h : v ≤ b ^ n) (hv : 0 ≤ v) :
    v ^ ((n : ℝ)⁻¹) ≤ b := by
  by_contra hlt
  have hlt : b < v ^ ((n : ℝ)⁻¹) := lt_of_not_ge hlt
  have := pow_lt_pow_left₀ hlt hb hn
  rw [Real.rpow_inv_natCast_pow hv hn] at this
  linarith

lemma rootIv_spec {n : ℕ} (hn : n ≠ 0) {lo hi a b : ℚ} (h : rootIv n lo hi = some (a, b))
    {v : ℝ} (hv : (lo : ℝ) ≤ v ∧ v ≤ hi) (hv0 : 0 ≤ v) :
    (a : ℝ) ≤ v ^ ((n : ℝ)⁻¹) ∧ v ^ ((n : ℝ)⁻¹) ≤ b := by
  unfold rootIv at h
  simp only at h
  split_ifs at h with hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨ha0, han, hb0, hbn⟩ := hc
  constructor
  · refine le_rpow_inv hn (by exact_mod_cast ha0) ?_ hv0
    exact le_trans (by exact_mod_cast han) hv.1
  · refine rpow_inv_le hn (by exact_mod_cast hb0) ?_ hv0
    exact hv.2.trans (by exact_mod_cast hbn)

/-! ### Interval arithmetic -/

lemma mul_iv {a b c d v w : ℝ} (hv : a ≤ v ∧ v ≤ b) (hw : c ≤ w ∧ w ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ v * w ∧
      v * w ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hw1, hw2⟩ := hw
  have hA : min (a * c) (a * d) ≤ a * w ∧ a * w ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with h | h
    · exact ⟨(min_le_left _ _).trans (by nlinarith), (by nlinarith : a * w ≤ a * d).trans
        (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), (by nlinarith : a * w ≤ a * c).trans
        (le_max_left _ _)⟩
  have hB : min (b * c) (b * d) ≤ b * w ∧ b * w ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with h | h
    · exact ⟨(min_le_left _ _).trans (by nlinarith), (by nlinarith : b * w ≤ b * d).trans
        (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), (by nlinarith : b * w ≤ b * c).trans
        (le_max_left _ _)⟩
  rcases le_total 0 w with h | h
  · constructor
    · exact (min_le_left _ _).trans (hA.1.trans (by nlinarith))
    · exact (by nlinarith : v * w ≤ b * w).trans (hB.2.trans (le_max_right _ _))
  · constructor
    · exact (min_le_right _ _).trans (hB.1.trans (by nlinarith))
    · exact (by nlinarith : v * w ≤ a * w).trans (hA.2.trans (le_max_left _ _))

lemma inv_iv {lo hi v : ℝ} (hv : lo ≤ v ∧ v ≤ hi) (h : 0 < lo ∨ hi < 0) :
    hi⁻¹ ≤ v⁻¹ ∧ v⁻¹ ≤ lo⁻¹ := by
  rcases h with h | h
  · exact ⟨inv_anti₀ (h.trans_le hv.1) hv.2, inv_anti₀ h hv.1⟩
  · have h1 : 0 < -hi := by linarith
    have a1 := inv_anti₀ h1 (by linarith : -hi ≤ -v)
    have a2 := inv_anti₀ (by linarith : 0 < -v) (by linarith : -v ≤ -lo)
    rw [inv_neg, inv_neg] at a1 a2
    exact ⟨by linarith, by linarith⟩

/-! ### The checker -/

/-- No `x` in the expression: its function is constant. -/
def xFree : UE → Bool
  | .x => false
  | .cst _ => true
  | .add a b => xFree a && xFree b
  | .mul a b => xFree a && xFree b
  | .neg a => xFree a
  | .inv a => xFree a
  | .root _ a => xFree a
  | .exp a => xFree a
  | .log a => xFree a
  | .atan a => xFree a

lemma fv_xFree (ov : UE → Option ℂ) : ∀ u : UE, xFree u = true → ∀ z w, fv ov u z = fv ov u w
  | .x, h, _, _ => by simp [xFree] at h
  | .cst _, _, _, _ => rfl
  | .add a b, h, z, w => by
    simp only [xFree, Bool.and_eq_true] at h
    simp only [fv, Pi.add_apply, fv_xFree ov a h.1 z w, fv_xFree ov b h.2 z w]
  | .mul a b, h, z, w => by
    simp only [xFree, Bool.and_eq_true] at h
    simp only [fv, Pi.mul_apply, fv_xFree ov a h.1 z w, fv_xFree ov b h.2 z w]
  | .neg a, h, z, w => by simp only [fv, Pi.neg_apply, fv_xFree ov a h z w]
  | .inv a, h, z, w => by simp only [fv, Pi.inv_apply, fv_xFree ov a h z w]
  | .root _ a, h, z, w => by simp only [fv, fv_xFree ov a h z w]
  | .exp a, h, z, w => by simp only [fv, fv_xFree ov a h z w]
  | .log a, h, z, w => by simp only [fv, fv_xFree ov a h z w]
  | .atan a, h, z, w => by simp only [fv, fv_xFree ov a h z w]

lemma an_xFree (ov : UE → Option ℂ) {u : UE} (h : xFree u = true) (z₀ : ℂ) :
    AnalyticAt ℂ (fv ov u) z₀ := by
  have : fv ov u = fun _ ↦ fv ov u z₀ := funext fun z ↦ fv_xFree ov u h z z₀
  rw [this]; exact analyticAt_const

/-! ### (a165) Nonvanishing expressions and tighter logarithms -/

/-- (a165) **Nonvanishing by its shape**: a nonzero constant, an exponential (an overridden one
has a nonzero value), and products, negatives, inverses and roots of such: its function has no
zero at all (`nzE_ne`). -/
def nzE : UE → Bool
  | .cst q => q != 0
  | .exp _ => true
  | .mul a b => nzE a && nzE b
  | .neg a => nzE a
  | .inv a => nzE a
  | .root _ a => nzE a
  | _ => false

lemma nzE_ne {ov : UE → Option ℂ} {ovs : List UE} (hov : ∀ s c, ov s = some c → s ∈ ovs ∧ c ≠ 0) :
    ∀ (u : UE) (z : ℂ), nzE u = true → fv ov u z ≠ 0
  | .cst q, z, h => by
    simp only [nzE, bne_iff_ne, ne_eq] at h
    simp only [fv]; exact_mod_cast h
  | .exp a, z, _ => by
    simp only [fv]
    rcases hc : ov (.exp a) with _ | c
    · simp [Complex.exp_ne_zero]
    · simpa using (hov _ c hc).2
  | .mul a b, z, h => by
    simp only [nzE, Bool.and_eq_true] at h
    simp only [fv, Pi.mul_apply]
    exact mul_ne_zero (nzE_ne hov a z h.1) (nzE_ne hov b z h.2)
  | .neg a, z, h => by
    simp only [nzE] at h
    simp only [fv, Pi.neg_apply, neg_ne_zero]
    exact nzE_ne hov a z h
  | .inv a, z, h => by
    simp only [nzE] at h
    simp only [fv, Pi.inv_apply]
    exact inv_ne_zero (nzE_ne hov a z h)
  | .root n a, z, h => by
    simp only [nzE] at h
    simp only [fv]
    intro h0
    exact nzE_ne hov a z h ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  | .x, _, h => by simp [nzE] at h
  | .add _ _, _, h => by simp [nzE] at h
  | .log _, _, h => by simp [nzE] at h
  | .atan _, _, h => by simp [nzE] at h

/-- (a165) A lower bound of `log lo` (`0 < lo`): `1 − 1/lo`, or `64 (1 − 1/a)` with a checked
`a ≤ lo^{1/64}` (the bound `log r ≥ 1 − 1/r` at `r = lo^{1/64}`, much closer to `log lo`). -/
def logLo (lo : ℚ) : ℚ :=
  let a := (bis 64 lo 64 0 (max 1 lo)).1
  if 0 < a ∧ a ^ 64 ≤ lo then max (1 - lo⁻¹) (64 * (1 - a⁻¹)) else 1 - lo⁻¹

/-- (a165) An upper bound of `log hi` (`0 < hi`): `hi − 1`, or `64 (b − 1)` with a checked
`hi^{1/64} ≤ b`. -/
def logHi (hi : ℚ) : ℚ :=
  let b := (bis 64 hi 64 0 (max 1 hi)).2
  if 0 ≤ b ∧ hi ≤ b ^ 64 then min (hi - 1) (64 * (b - 1)) else hi - 1

lemma logLo_le {lo : ℚ} (hlo : 0 < lo) : (logLo lo : ℝ) ≤ Real.log lo := by
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have base : (1 : ℝ) - (lo : ℝ)⁻¹ ≤ Real.log lo := Real.one_sub_inv_le_log_of_pos hlo'
  unfold logLo
  simp only
  split_ifs with hc
  · obtain ⟨ha0, han⟩ := hc
    set a := (bis 64 lo 64 0 (max 1 lo)).1
    have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
    set r : ℝ := (lo : ℝ) ^ ((64 : ℕ) : ℝ)⁻¹
    have hr : (a : ℝ) ≤ r :=
      le_rpow_inv (by norm_num) ha0'.le (by exact_mod_cast han) hlo'.le
    have hr0 : 0 < r := ha0'.trans_le hr
    have hrl : r ^ (64 : ℕ) = lo := Real.rpow_inv_natCast_pow hlo'.le (by norm_num)
    have hlog : Real.log lo = 64 * Real.log r := by
      rw [← hrl, Real.log_pow]; push_cast; ring
    have h1 : 1 - r⁻¹ ≤ Real.log r := Real.one_sub_inv_le_log_of_pos hr0
    have h2 : (a : ℝ)⁻¹ ≥ r⁻¹ := inv_anti₀ ha0' hr
    push_cast
    refine max_le base ?_
    rw [hlog]; nlinarith
  · push_cast; exact base

lemma le_logHi {hi : ℚ} (hhi : 0 < hi) : Real.log hi ≤ (logHi hi : ℝ) := by
  have hhi' : (0 : ℝ) < hi := by exact_mod_cast hhi
  have base : Real.log hi ≤ (hi : ℝ) - 1 := Real.log_le_sub_one_of_pos hhi'
  unfold logHi
  simp only
  split_ifs with hc
  · obtain ⟨hb0, hbn⟩ := hc
    set b := (bis 64 hi 64 0 (max 1 hi)).2
    set r : ℝ := (hi : ℝ) ^ ((64 : ℕ) : ℝ)⁻¹
    have hr : r ≤ b :=
      rpow_inv_le (by norm_num) (by exact_mod_cast hb0) (by exact_mod_cast hbn) hhi'.le
    have hr0 : 0 < r := Real.rpow_pos_of_pos hhi' _
    have hrl : r ^ (64 : ℕ) = hi := Real.rpow_inv_natCast_pow hhi'.le (by norm_num)
    have hlog : Real.log hi = 64 * Real.log r := by
      rw [← hrl, Real.log_pow]; push_cast; ring
    have h1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
    push_cast
    refine le_min base ?_
    rw [hlog]; linarith
  · push_cast; exact base

/-- Interval arithmetic on optional enclosures. -/
def ivAdd : Option (ℚ × ℚ) → Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | some (a, b), some (c, d) => some (a + c, b + d)
  | _, _ => none

def ivMul : Option (ℚ × ℚ) → Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | some (a, b), some (c, d) =>
    some (rdD (min (min (a * c) (a * d)) (min (b * c) (b * d))),
      rdU (max (max (a * c) (a * d)) (max (b * c) (b * d))))
  | _, _ => none

def ivNeg : Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | some (a, b) => some (-b, -a)
  | none => none

def ivExp : Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | some (a, b) => match expB a, expB b with
    | some (l, _), some (_, h) => some (l, h)
    | _, _ => none
  | none => none

/-- **The checker** at the rational point `t`: `some r` when the expression is good at `t`, its
function analytic there, with the real enclosure `r` of its value when `r = some (lo, hi)`;
`ovs` the overridden exponential nodes. -/
def gk (ovs : List UE) (t : ℚ) : UE → Option (Option (ℚ × ℚ))
  | .x => some (some (t, t))
  | .cst q => some (some (q, q))
  | .add a b => do let ra ← gk ovs t a; let rb ← gk ovs t b; pure (ivAdd ra rb)
  | .mul a b => do let ra ← gk ovs t a; let rb ← gk ovs t b; pure (ivMul ra rb)
  | .neg a => do let ra ← gk ovs t a; pure (ivNeg ra)
  | .inv a => do
    let ra ← gk ovs t a
    match ra with
    | some (lo, hi) =>
      if 0 < lo ∨ hi < 0 then some (some (rdD hi⁻¹, rdU lo⁻¹))
      else if xFree a || nzE a then some none else none
    | none => if xFree a || nzE a then some none else none
  | .root n a =>
    if n = 0 then none else
    match a with
    | .cst c => some (if 0 ≤ c then rootIv n c c else none)
    | a' => (gk ovs t a').bind fun ra ↦
      match ra with
      | some (lo, hi) => if 0 < lo then some (rootIv n lo hi) else none
      | none => none
  | .exp a => do
    let ra ← gk ovs t a
    if ovs.contains (.exp a) then
      if xFree a then some none else none
    else some (ivExp ra)
  | .log a =>
    match a with
    | .cst c =>
      if c = 0 then none else
      some (if 0 < c then some (rdD (logLo c), rdU (logHi c)) else none)
    | a' => (gk ovs t a').bind fun ra ↦
      match ra with
      | some (lo, hi) => if 0 < lo then some (some (rdD (logLo lo), rdU (logHi hi))) else none
      | none => none
  | .atan a => do
    let ra ← gk ovs t a
    match ra with
    | some (lo, _) => some (some (if 0 < lo then min (lo / 2) (1 / 2) else -2, 2))
    | none => none

/-- The enclosure of a value at `t`. -/
def IvOK (f : ℂ → ℂ) (t : ℚ) : Option (ℚ × ℚ) → Prop
  | none => True
  | some (lo, hi) => ∃ v : ℝ, f (t : ℂ) = v ∧ (lo : ℝ) ≤ v ∧ v ≤ hi

lemma slit_of_real {v : ℝ} (h : 0 < v) : ((v : ℂ)) ∈ Complex.slitPlane :=
  Complex.ofReal_mem_slitPlane.mpr h

/-- (a228) A positive lower bound of the arctangent of a value bounded below by `lo > 0`:
`c = min(lo/2, 1/2)` has `tan c ≤ c/(1 − c²/2) ≤ lo`. -/
lemma arctan_lb {lo : ℚ} {v : ℝ} (hlo : 0 < lo) (h1 : (lo : ℝ) ≤ v) :
    ((min (lo / 2) (1 / 2) : ℚ) : ℝ) ≤ Real.arctan v := by
  set c : ℝ := ((min (lo / 2) (1 / 2) : ℚ) : ℝ) with hc
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hc1 : c ≤ lo / 2 := by rw [hc]; push_cast; exact min_le_left _ _
  have hc2 : c ≤ 1 / 2 := by rw [hc]; push_cast; exact min_le_right _ _
  have hc0 : 0 < c := by rw [hc]; push_cast; exact lt_min (by positivity) (by norm_num)
  have hpi := Real.pi_gt_three
  have hcos : 7 / 8 ≤ Real.cos c := by
    have := Real.one_sub_sq_div_two_le_cos (x := c)
    nlinarith
  have hsin : Real.sin c ≤ c := Real.sin_le hc0.le
  have htan : Real.tan c ≤ v := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (hlo'.le.trans h1) (sub_nonneg.mpr hcos)]
  calc c = Real.arctan (Real.tan c) := (Real.arctan_tan (by linarith) (by linarith)).symm
    _ ≤ Real.arctan v := Real.arctan_strictMono.monotone htan

lemma atan_slit (v : ℝ) :
    (1 + (v : ℂ) * Complex.I) / (1 - (v : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  have hd : (1 - (v : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  set w := (1 + (v : ℂ) * Complex.I) / (1 - (v : ℂ) * Complex.I) with hw
  have hmul : w * (1 - (v : ℂ) * Complex.I) = 1 + (v : ℂ) * Complex.I := by
    rw [hw, div_mul_cancel₀ _ hd]
  have h1 := congrArg Complex.re hmul
  have h2 := congrArg Complex.im hmul
  simp at h1 h2
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_ne w.im 0 with h | h
  · left; rw [h] at h1; linarith
  · right; exact h

variable {ov : UE → Option ℂ} {ovs : List UE} {t : ℚ}

lemma ivAdd_ok {f g : ℂ → ℂ} {ra rb : Option (ℚ × ℚ)} (ha : IvOK f t ra) (hb : IvOK g t rb) :
    IvOK (f + g) t (ivAdd ra rb) := by
  rcases ra with _ | ⟨a, b⟩ <;> rcases rb with _ | ⟨c, d⟩ <;> simp only [ivAdd, IvOK]
  obtain ⟨v, hv, h1, h2⟩ := ha
  obtain ⟨w, hw, h3, h4⟩ := hb
  exact ⟨v + w, by simp [hv, hw], by push_cast; linarith, by push_cast; linarith⟩

lemma ivMul_ok {f g : ℂ → ℂ} {ra rb : Option (ℚ × ℚ)} (ha : IvOK f t ra) (hb : IvOK g t rb) :
    IvOK (f * g) t (ivMul ra rb) := by
  rcases ra with _ | ⟨a, b⟩ <;> rcases rb with _ | ⟨c, d⟩ <;> simp only [ivMul, IvOK]
  obtain ⟨v, hv, h1, h2⟩ := ha
  obtain ⟨w, hw, h3, h4⟩ := hb
  obtain ⟨m1, m2⟩ := mul_iv ⟨h1, h2⟩ ⟨h3, h4⟩
  refine ⟨v * w, by simp [hv, hw], (rdD_le' _).trans ?_, le_trans ?_ (le_rdU' _)⟩
  · push_cast; exact m1
  · push_cast; exact m2

lemma ivNeg_ok {f : ℂ → ℂ} {ra : Option (ℚ × ℚ)} (ha : IvOK f t ra) :
    IvOK (-f) t (ivNeg ra) := by
  rcases ra with _ | ⟨a, b⟩ <;> simp only [ivNeg, IvOK]
  obtain ⟨v, hv, h1, h2⟩ := ha
  exact ⟨-v, by simp [hv], by push_cast; linarith, by push_cast; linarith⟩

lemma ivExp_ok {f : ℂ → ℂ} {ra : Option (ℚ × ℚ)} (ha : IvOK f t ra) :
    IvOK (fun z ↦ Complex.exp (f z)) t (ivExp ra) := by
  rcases ra with _ | ⟨a, b⟩
  · simp only [ivExp, IvOK]
  simp only [ivExp]
  rcases hA : expB a with _ | ⟨l, l'⟩ <;> rcases hB : expB b with _ | ⟨h, h'⟩ <;>
    simp only [IvOK]
  obtain ⟨v, hv, h1, h2⟩ := ha
  refine ⟨Real.exp v, by rw [hv, Complex.ofReal_exp], ?_, ?_⟩
  · exact (expB_spec hA).1.trans (Real.exp_le_exp.mpr h1)
  · exact (Real.exp_le_exp.mpr h2).trans (expB_spec hB).2

lemma gk_root_ne {ovs : List UE} {t : ℚ} {n : ℕ} {a : UE} (ha : ∀ c, a ≠ .cst c) :
    gk ovs t (.root n a) = if n = 0 then none else (gk ovs t a).bind fun ra ↦
      match ra with
      | some (lo, hi) => if 0 < lo then some (rootIv n lo hi) else none
      | none => none := by
  cases a with
  | cst c => exact absurd rfl (ha c)
  | _ => rfl

lemma gk_log_ne {ovs : List UE} {t : ℚ} {a : UE} (ha : ∀ c, a ≠ .cst c) :
    gk ovs t (.log a) = (gk ovs t a).bind fun ra ↦
      match ra with
      | some (lo, hi) => if 0 < lo then some (some (rdD (logLo lo), rdU (logHi hi))) else none
      | none => none := by
  cases a with
  | cst c => exact absurd rfl (ha c)
  | _ => rfl

/-- **The checker is sound**: `gk ovs t e = some r` gives `Good t ov e`, the function analytic at
`t` and the enclosure `r`, for every `ov` overriding only nodes of `ovs`, by nonzero values. -/
theorem gk_good (hov : ∀ s c, ov s = some c → s ∈ ovs ∧ c ≠ 0) :
    ∀ (u : UE) (r : Option (ℚ × ℚ)), gk ovs t u = some r →
      Good (t : ℂ) ov u ∧ AnalyticAt ℂ (fv ov u) (t : ℂ) ∧ IvOK (fv ov u) t r
  | .x, r, h => by
    simp only [gk, Option.some.injEq] at h; subst h
    exact ⟨trivial, analyticAt_id, ⟨t, by simp [fv], le_rfl, le_rfl⟩⟩
  | .cst q, r, h => by
    simp only [gk, Option.some.injEq] at h; subst h
    exact ⟨trivial, analyticAt_const, ⟨q, by simp [fv], le_rfl, le_rfl⟩⟩
  | .add a b, r, h => by
    simp only [gk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rfl⟩ := h
    obtain ⟨g1, a1, i1⟩ := gk_good hov a ra ha
    obtain ⟨g2, a2, i2⟩ := gk_good hov b rb hb
    exact ⟨⟨g1, g2⟩, a1.add a2, ivAdd_ok i1 i2⟩
  | .mul a b, r, h => by
    simp only [gk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ra, ha, rb, hb, rfl⟩ := h
    obtain ⟨g1, a1, i1⟩ := gk_good hov a ra ha
    obtain ⟨g2, a2, i2⟩ := gk_good hov b rb hb
    exact ⟨⟨g1, g2⟩, a1.mul a2, ivMul_ok i1 i2⟩
  | .neg a, r, h => by
    simp only [gk, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ra, ha, rfl⟩ := h
    obtain ⟨g1, a1, i1⟩ := gk_good hov a ra ha
    exact ⟨g1, a1.neg, ivNeg_ok i1⟩
  | .inv a, r, h => by
    simp only [gk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ra, ha, h⟩ := h
    obtain ⟨g1, a1, i1⟩ := gk_good hov a ra ha
    refine ⟨g1, ?_⟩
    have hx : (xFree a || nzE a) = true → AnalyticAt ℂ (fv ov (.inv a)) (t : ℂ) ∧
        IvOK (fv ov (.inv a)) t none := by
      intro hx
      refine ⟨?_, trivial⟩
      rcases Bool.or_eq_true_iff.mp hx with hx | hx
      · exact an_xFree ov (u := .inv a) hx _
      · exact a1.inv (nzE_ne hov a _ hx)
    rcases ra with _ | ⟨lo, hi⟩
    · simp only at h
      split_ifs at h with hxa
      cases h; exact hx hxa
    · simp only at h
      split_ifs at h with hs hxa
      · cases h
        obtain ⟨v, hv, h1, h2⟩ := i1
        have hs' : (0 : ℝ) < lo ∨ (hi : ℝ) < 0 := by
          rcases hs with hs | hs
          · left; exact_mod_cast hs
          · right; exact_mod_cast hs
        have hv0 : v ≠ 0 := by
          rcases hs' with hs' | hs'
          · exact (hs'.trans_le h1).ne'
          · exact (h2.trans_lt hs').ne
        obtain ⟨b1, b2⟩ := inv_iv ⟨h1, h2⟩ hs'
        refine ⟨a1.inv (by rw [hv]; exact_mod_cast hv0), v⁻¹, by simp [fv, hv],
          (rdD_le' _).trans (by push_cast; exact b1), le_trans (by push_cast; exact b2)
            (le_rdU' _)⟩
      · cases h; exact hx hxa
  | .root n a, r, h => by
    have hn : n ≠ 0 := by
      rintro rfl; rcases a <;> simp [gk] at h
    have hfv : ∀ v : ℝ, 0 ≤ v → fv ov a (t : ℂ) = v →
        fv ov (.root n a) (t : ℂ) = ((v ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) := by
      intro v hv0 hv
      simp only [fv]
      rw [hv, Complex.ofReal_cpow hv0]
      push_cast; rfl
    have hiv : ∀ (lo hi : ℚ) (v : ℝ), 0 ≤ v → fv ov a (t : ℂ) = v → (lo : ℝ) ≤ v → v ≤ hi →
        IvOK (fv ov (.root n a)) t (rootIv n lo hi) := by
      intro lo hi v hv0 hv h1 h2
      rcases hR : rootIv n lo hi with _ | ⟨c, d⟩
      · trivial
      · obtain ⟨b1, b2⟩ := rootIv_spec hn hR ⟨h1, h2⟩ hv0
        exact ⟨_, hfv v hv0 hv, b1, b2⟩
    by_cases hca : ∃ c, a = .cst c
    · obtain ⟨c, rfl⟩ := hca
      simp only [gk, hn, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨⟨trivial, hn, Or.inr ⟨c, rfl⟩⟩, an_xFree ov (u := .root n (.cst c)) rfl _, ?_⟩
      split_ifs with hc
      · exact hiv c c c (by exact_mod_cast hc) (by simp [fv]) le_rfl le_rfl
      · trivial
    · simp only [not_exists] at hca
      rw [gk_root_ne hca] at h
      simp only [hn, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨ra, ha, h⟩ := h
      obtain ⟨g1, a1, i1⟩ := gk_good hov _ ra ha
      rcases ra with _ | ⟨lo, hi⟩
      · simp at h
      simp only at h
      split_ifs at h with hlo
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨v, hv, h1, h2⟩ := i1
      have hv0 : 0 < v := (by exact_mod_cast hlo : (0 : ℝ) < lo).trans_le h1
      have hs : fv ov a (t : ℂ) ∈ Complex.slitPlane := by rw [hv]; exact slit_of_real hv0
      exact ⟨⟨g1, hn, Or.inl ⟨a1, hs⟩⟩, a1.cpow analyticAt_const hs,
        hiv lo hi v hv0.le hv h1 h2⟩
  | .exp a, r, h => by
    simp only [gk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ra, ha, h⟩ := h
    obtain ⟨g1, a1, i1⟩ := gk_good hov a ra ha
    split_ifs at h with hm hxa
    · cases h
      refine ⟨⟨g1, fun c hc ↦ ⟨(hov _ c hc).2, fun z ↦ fv_xFree ov a hxa z _⟩, fun _ ↦ a1⟩,
        an_xFree ov (u := .exp a) hxa _, trivial⟩
    · cases h
      have hnone : ov (.exp a) = none := by
        rcases hc : ov (.exp a) with _ | c
        · rfl
        · exact absurd (List.elem_iff.mpr (hov _ c hc).1) (by simpa using hm)
      refine ⟨⟨g1, (fun c hc ↦ by rw [hnone] at hc; cases hc), fun _ ↦ a1⟩, ?_, ?_⟩
      · rw [fv_exp_none hnone]; exact a1.cexp
      · rw [fv_exp_none hnone]; exact ivExp_ok i1
  | .log a, r, h => by
    have hiv : ∀ (lo hi : ℚ) (v : ℝ), fv ov a (t : ℂ) = v → (0 : ℝ) < lo → (lo : ℝ) ≤ v →
        v ≤ hi → IvOK (fv ov (.log a)) t (some (rdD (logLo lo), rdU (logHi hi))) := by
      intro lo hi v hv hlo h1 h2
      have hv0 : 0 < v := hlo.trans_le h1
      have hlo' : 0 < lo := by exact_mod_cast hlo
      have hhi' : 0 < hi := by exact_mod_cast hlo.trans_le (h1.trans h2)
      refine ⟨Real.log v, by simp only [fv]; rw [hv, Complex.ofReal_log hv0.le], ?_, ?_⟩
      · refine (rdD_le' _).trans ((logLo_le hlo').trans ?_)
        exact Real.log_le_log hlo h1
      · refine le_trans ?_ (le_rdU' _)
        exact (Real.log_le_log hv0 h2).trans (le_logHi hhi')
    by_cases hca : ∃ c, a = .cst c
    · obtain ⟨c, rfl⟩ := hca
      simp only [gk] at h
      split_ifs at h with hc0 hc
      · simp only [Option.some.injEq] at h
        subst h
        refine ⟨⟨trivial, Or.inr ⟨c, hc0, rfl⟩⟩, an_xFree ov (u := .log (.cst c)) rfl _, ?_⟩
        exact hiv c c c (by simp [fv]) (by exact_mod_cast hc) le_rfl le_rfl
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨⟨trivial, Or.inr ⟨c, hc0, rfl⟩⟩, an_xFree ov (u := .log (.cst c)) rfl _, trivial⟩
    · simp only [not_exists] at hca
      rw [gk_log_ne hca] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨ra, ha, h⟩ := h
      obtain ⟨g1, a1, i1⟩ := gk_good hov _ ra ha
      rcases ra with _ | ⟨lo, hi⟩
      · simp at h
      simp only at h
      split_ifs at h with hlo
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨v, hv, h1, h2⟩ := i1
      have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
      have hs : fv ov a (t : ℂ) ∈ Complex.slitPlane := by
        rw [hv]; exact slit_of_real (hlo'.trans_le h1)
      exact ⟨⟨g1, Or.inl ⟨a1, hs⟩⟩, a1.clog hs, hiv lo hi v hv hlo' h1 h2⟩
  | .atan a, r, h => by
    simp only [gk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ra, ha, h⟩ := h
    obtain ⟨g1, a1, i1⟩ := gk_good hov a ra ha
    rcases ra with _ | ⟨lo, hi⟩
    · simp at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨v, hv, h1, -⟩ := i1
    have hs : (1 + fv ov a (t : ℂ) * Complex.I) / (1 - fv ov a (t : ℂ) * Complex.I) ∈
        Complex.slitPlane := by rw [hv]; exact atan_slit v
    refine ⟨⟨g1, a1, hs⟩, atan_analytic a1 hs, Real.arctan v,
      by simp only [fv]; rw [hv, Complex.ofReal_arctan], ?_, ?_⟩
    · split_ifs with hlo
      · exact arctan_lb hlo h1
      · have := Real.neg_pi_div_two_lt_arctan v
        have := Real.pi_le_four
        push_cast; linarith
    · have := Real.arctan_lt_pi_div_two v
      have := Real.pi_le_four
      push_cast; linarith

/-- The candidate points, in order. -/
def goodPts : List ℚ :=
  [1, 2, 1/2, 3, 1/3, 3/2, 2/3, 5/2, 2/5, 4, 1/4, 5, 1/5, 7/3, 3/7, 7, 1/7, 10, 1/10]

/-- **The search for a good point**: the first candidate passing `gk`. -/
def goodPt (ovs : List UE) (e : UE) : Option ℚ :=
  goodPts.find? fun t ↦ (gk ovs t e).isSome

/-- The check at a given point. -/
def goodChk (ovs : List UE) (t : ℚ) (e : UE) : Bool := (gk ovs t e).isSome

theorem goodChk_spec {ov : UE → Option ℂ} {ovs : List UE}
    (hov : ∀ s c, ov s = some c → s ∈ ovs ∧ c ≠ 0) {t : ℚ} {e : UE}
    (h : goodChk ovs t e = true) : Good (t : ℂ) ov e := by
  unfold goodChk at h
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  exact (gk_good hov e r hr).1

theorem goodPt_spec {ov : UE → Option ℂ} {ovs : List UE}
    (hov : ∀ s c, ov s = some c → s ∈ ovs ∧ c ≠ 0) {t : ℚ} {e : UE}
    (h : goodPt ovs e = some t) : Good (t : ℂ) ov e :=
  goodChk_spec hov (by have h' := List.find?_some h; simpa [goodChk] using h')

/-- The canonical model (no override). -/
theorem goodPt_spec₀ {t : ℚ} {e : UE} (h : goodPt [] e = some t) :
    Good (t : ℂ) (fun _ ↦ none) e :=
  goodPt_spec (fun _ _ h ↦ by cases h) h

end Uni.RM
