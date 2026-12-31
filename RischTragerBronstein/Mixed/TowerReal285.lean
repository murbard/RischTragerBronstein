import RischTragerBronstein.Mixed.TowerRead285
import RischTragerBronstein.Mixed.GoodPoint

/-!
# The antiderivative found in a tower, for the function typed (a285)

`Mixed/TowerRead285.lean` proves that a checked translation `m` of a parsed tree `p` has the
function of `p`. Here the tower itself is checked, and the theorem of a276
(`GenAnti.towerAnti_real`: the candidate accepted by `gCheck` is an antiderivative of the function
of the element of the tower) is transported to the function of the tree typed.

* `Ent`: a generator with the piece of the input it stands for (`cL c`: `log c`; `eT a`:
  `exp(x)` or `exp(L x)`; `uT tb pb qm`: `tan(tb/2)`, `tb` a polynomial; `gen src g`: the subtree
  `src = exp a | log a | atan a` with the translation of its argument);
* `towerOK ds`: the indices increase and every generator is the translation of its piece
  (`rd`); `atoms_ok`: then the functions of the generators have, at every regular point
  (`Reg`), the values of the table `ctxOf ds`;
* `twIv t ds`, `ptChk ds e A t`: the check of a rational point `t` by outward-rounded rational
  intervals (`meIv`; `exp`, `log`, roots by the bounds of `Mixed/GoodPoint.lean`; `tan` by the
  Taylor bounds of `sin`, `cos` on `[-1, 1]`): every generator is good at `t`
  (`GenAnti.TDGood`), every argument real there, no denominator of the generators, of the
  integrand or of the candidate vanishes at `t`;
* **`tower_real`**: if the four checks pass (`towerOK`, `rd`, `ptChk`, `gCheck`), then near `t`
  the function of the tree typed is the function of the element of the tower, on a punctured
  neighbourhood of `t` it is the derivative of the candidate, and its germ at `t` has an
  elementary integral in the field of germs of meromorphic functions.

No sample point, no transcendence hypothesis. Axioms: `propext`, `Classical.choice`,
`Quot.sound`.
-/

open Filter Topology Polynomial Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

noncomputable section

namespace GenAnti.T285

open CPoly Uni Uni.RM Uni.GE

/-- No overridden node. -/
abbrev ovN : UE → Option ℂ := fun _ ↦ none

/-! ### Intervals of an expression over atoms with known intervals -/

/-- The interval of an expression from the intervals of its atoms; `none` when an inverse is
taken of an interval that contains `0`. -/
def meIv (env : ℕ → ℚ × ℚ) : ME → Option (ℚ × ℚ)
  | .atom i => some (env i)
  | .cst q => some (q, q)
  | .add a b => ivAdd (meIv env a) (meIv env b)
  | .mul a b => ivMul (meIv env a) (meIv env b)
  | .neg a => ivNeg (meIv env a)
  | .inv a =>
    match meIv env a with
    | some lh => if 0 < lh.1 ∨ lh.2 < 0 then some (rdD lh.2⁻¹, rdU lh.1⁻¹) else none
    | none => none

/-- The atom functions are analytic at `t`, real there, in their intervals. -/
def EnvOK (f : ℕ → ℂ → ℂ) (t : ℚ) (env : ℕ → ℚ × ℚ) : Prop :=
  ∀ i, AnalyticAt ℂ (f i) (t : ℂ) ∧ IvOK (f i) t (some (env i))

lemma ivAdd_some {x y : Option (ℚ × ℚ)} {r : ℚ × ℚ} (h : ivAdd x y = some r) :
    ∃ ra rb, x = some ra ∧ y = some rb := by
  rcases x with _ | ⟨a, b⟩ <;> rcases y with _ | ⟨c, d⟩ <;> simp [ivAdd] at h ⊢

lemma ivMul_some {x y : Option (ℚ × ℚ)} {r : ℚ × ℚ} (h : ivMul x y = some r) :
    ∃ ra rb, x = some ra ∧ y = some rb := by
  rcases x with _ | ⟨a, b⟩ <;> rcases y with _ | ⟨c, d⟩ <;> simp [ivMul] at h ⊢

lemma ivNeg_some {x : Option (ℚ × ℚ)} {r : ℚ × ℚ} (h : ivNeg x = some r) :
    ∃ ra, x = some ra := by
  rcases x with _ | ⟨a, b⟩ <;> simp [ivNeg] at h ⊢

theorem meIv_spec {f : ℕ → ℂ → ℂ} {t : ℚ} {env : ℕ → ℚ × ℚ} (hf : EnvOK f t env) :
    ∀ (a : ME) (r : ℚ × ℚ), meIv env a = some r →
      AnalyticAt ℂ (a.pv f) (t : ℂ) ∧ IvOK (a.pv f) t (some r) ∧
        ∀ D ∈ a.dens, AnalyticAt ℂ (D.pv f) (t : ℂ) ∧ D.pv f (t : ℂ) ≠ 0
  | .atom i, r, h => by
    simp only [meIv, Option.some.injEq] at h
    subst h
    exact ⟨(hf i).1, (hf i).2, fun D hD ↦ by simp [ME.dens] at hD⟩
  | .cst q, r, h => by
    simp only [meIv, Option.some.injEq] at h
    subst h
    exact ⟨analyticAt_const, ⟨q, by simp [ME.pv], le_rfl, le_rfl⟩,
      fun D hD ↦ by simp [ME.dens] at hD⟩
  | .add a b, r, h => by
    simp only [meIv] at h
    obtain ⟨ra, rb, ha, hb⟩ := ivAdd_some h
    obtain ⟨a1, i1, d1⟩ := meIv_spec hf a ra ha
    obtain ⟨a2, i2, d2⟩ := meIv_spec hf b rb hb
    have i3 := ivAdd_ok i1 i2
    rw [ha, hb] at h
    rw [h] at i3
    refine ⟨a1.add a2, i3, fun D hD ↦ ?_⟩
    rcases List.mem_append.mp hD with hD | hD
    · exact d1 D hD
    · exact d2 D hD
  | .mul a b, r, h => by
    simp only [meIv] at h
    obtain ⟨ra, rb, ha, hb⟩ := ivMul_some h
    obtain ⟨a1, i1, d1⟩ := meIv_spec hf a ra ha
    obtain ⟨a2, i2, d2⟩ := meIv_spec hf b rb hb
    have i3 := ivMul_ok i1 i2
    rw [ha, hb] at h
    rw [h] at i3
    refine ⟨a1.mul a2, i3, fun D hD ↦ ?_⟩
    rcases List.mem_append.mp hD with hD | hD
    · exact d1 D hD
    · exact d2 D hD
  | .neg a, r, h => by
    simp only [meIv] at h
    obtain ⟨ra, ha⟩ := ivNeg_some h
    obtain ⟨a1, i1, d1⟩ := meIv_spec hf a ra ha
    have i3 := ivNeg_ok i1
    rw [ha] at h
    rw [h] at i3
    exact ⟨a1.neg, i3, d1⟩
  | .inv a, r, h => by
    simp only [meIv] at h
    split at h
    · next lh ha =>
      obtain ⟨lo, hi⟩ := lh
      simp only at h
      split_ifs at h with hs
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨a1, ⟨v, hv, h1, h2⟩, d1⟩ := meIv_spec hf a (lo, hi) ha
      have hs' : (0 : ℝ) < lo ∨ (hi : ℝ) < 0 := by
        rcases hs with hs | hs
        · left; exact_mod_cast hs
        · right; exact_mod_cast hs
      have hv0 : v ≠ 0 := by
        rcases hs' with hs' | hs'
        · exact (hs'.trans_le h1).ne'
        · exact (h2.trans_lt hs').ne
      have hv0' : a.pv f (t : ℂ) ≠ 0 := by rw [hv]; exact_mod_cast hv0
      obtain ⟨b1, b2⟩ := inv_iv ⟨h1, h2⟩ hs'
      refine ⟨a1.inv hv0', ⟨v⁻¹, by simp [ME.pv, hv],
        (rdD_le' _).trans (by push_cast; exact b1), le_trans (by push_cast; exact b2)
          (le_rdU' _)⟩, fun D hD ↦ ?_⟩
      rcases List.mem_cons.mp hD with rfl | hD
      · exact ⟨a1, hv0'⟩
      · exact d1 D hD
    · cases h

/-- Is `0` outside the interval? -/
def nzIv : Option (ℚ × ℚ) → Bool
  | some lh => decide (0 < lh.1) || decide (lh.2 < 0)
  | none => false

lemma nzIv_spec {f : ℕ → ℂ → ℂ} {t : ℚ} {env : ℕ → ℚ × ℚ} (hf : EnvOK f t env) {D : ME}
    (h : nzIv (meIv env D) = true) : AnalyticAt ℂ (D.pv f) (t : ℂ) ∧ D.pv f (t : ℂ) ≠ 0 := by
  rcases hm : meIv env D with _ | ⟨lo, hi⟩
  · rw [hm] at h; cases h
  rw [hm] at h
  simp only [nzIv, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨a1, ⟨v, hv, h1, h2⟩, -⟩ := meIv_spec hf D (lo, hi) hm
  refine ⟨a1, ?_⟩
  rw [hv]
  have hv0 : v ≠ 0 := by
    rcases h with h | h
    · have h' : (0 : ℝ) < lo := by exact_mod_cast h
      exact (h'.trans_le h1).ne'
    · have h' : (hi : ℝ) < 0 := by exact_mod_cast h
      exact (h2.trans_lt h').ne
  exact_mod_cast hv0

lemma ev_forall_mem {α : Type*} {F : Filter ℂ} {P : α → ℂ → Prop} :
    ∀ l : List α, (∀ D ∈ l, ∀ᶠ z in F, P D z) → ∀ᶠ z in F, ∀ D ∈ l, P D z
  | [], _ => Eventually.of_forall fun z D hD ↦ by simp at hD
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := ev_forall_mem l fun D hD ↦ h D (List.mem_cons_of_mem _ hD)
    filter_upwards [h1, h2] with z z1 z2 D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · exact z1
    · exact z2 D hD

/-! ### Bounds of the tangent on `[-1, 1]` -/

/-- Bounds of `sin r`, `|r| ≤ 1`. -/
def sinB (r : ℚ) : ℚ × ℚ := (r - r ^ 3 / 6 - r ^ 4 * (5 / 96), r - r ^ 3 / 6 + r ^ 4 * (5 / 96))

/-- Bounds of `cos r`, `|r| ≤ 1`. -/
def cosB (r : ℚ) : ℚ × ℚ := (1 - r ^ 2 / 2 - r ^ 4 * (5 / 96), 1 - r ^ 2 / 2 + r ^ 4 * (5 / 96))

/-- A lower bound of `tan r`, `|r| ≤ 1`. -/
def tanLo (r : ℚ) : ℚ :=
  if 0 ≤ (sinB r).1 then (sinB r).1 / (cosB r).2 else (sinB r).1 / (cosB r).1

/-- An upper bound of `tan r`, `|r| ≤ 1`. -/
def tanHi (r : ℚ) : ℚ :=
  if 0 ≤ (sinB r).2 then (sinB r).2 / (cosB r).1 else (sinB r).2 / (cosB r).2

/-- The interval of `tan w` for `w ∈ [a, b] ⊆ [-1, 1]`. -/
def tanIv (a b : ℚ) : Option (ℚ × ℚ) :=
  if -1 ≤ a ∧ a ≤ b ∧ b ≤ 1 then some (rdD (tanLo a), rdU (tanHi b)) else none

lemma tan_bounds {r : ℚ} (h : |r| ≤ 1) :
    (tanLo r : ℝ) ≤ Real.tan r ∧ Real.tan r ≤ (tanHi r : ℝ) := by
  have hx : |(r : ℝ)| ≤ 1 := by exact_mod_cast h
  set x : ℝ := (r : ℝ) with hxr
  have h4 : |x| ^ 4 = x ^ 4 := (show Even 4 by decide).pow_abs x
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr hx
  have hx4 : x ^ 4 ≤ 1 := by nlinarith [sq_nonneg x]
  have hx4' : 0 ≤ x ^ 4 := by positivity
  have h5 : |x| ^ 5 / 100 ≤ x ^ 4 * (5 / 96) := by
    have h6 : |x| ^ 5 ≤ x ^ 4 := by
      rw [← h4, pow_succ]
      exact mul_le_of_le_one_right (by positivity) hx
    linarith
  have hs := abs_le.mp ((Real.sin_bound hx).trans h5)
  have hc := abs_le.mp (Real.cos_bound hx)
  rw [h4] at hc
  set s := Real.sin x
  set c := Real.cos x
  have hcl : 0 < 1 - x ^ 2 / 2 - x ^ 4 * (5 / 96) := by nlinarith
  have hc0 : 0 < c := by linarith [hc.1]
  have hch : 0 < 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by linarith [hc.2]
  rw [Real.tan_eq_sin_div_cos]
  constructor
  · unfold tanLo
    split_ifs with h0
    · have h0' : (0 : ℝ) ≤ x - x ^ 3 / 6 - x ^ 4 * (5 / 96) := by
        have := (Rat.cast_nonneg (K := ℝ)).mpr h0
        simpa [sinB] using this
      simp only [sinB, cosB]
      push_cast
      rw [div_le_div_iff₀ hch hc0]
      have hs0 : 0 ≤ s := by linarith [hs.1]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith [hs.1] :
        x - x ^ 3 / 6 - x ^ 4 * (5 / 96) ≤ s) hc0.le,
        mul_le_mul_of_nonneg_left (by linarith [hc.2] :
          c ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96)) hs0]
    · have h0' : x - x ^ 3 / 6 - x ^ 4 * (5 / 96) < 0 := by
        have := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp h0)
        simpa [sinB] using this
      simp only [sinB, cosB]
      push_cast
      rw [div_le_div_iff₀ hcl hc0]
      nlinarith [mul_le_mul_of_nonpos_left (by linarith [hc.1] :
        1 - x ^ 2 / 2 - x ^ 4 * (5 / 96) ≤ c) h0'.le,
        mul_le_mul_of_nonneg_right (by linarith [hs.1] :
          x - x ^ 3 / 6 - x ^ 4 * (5 / 96) ≤ s) hcl.le]
  · unfold tanHi
    split_ifs with h0
    · have h0' : (0 : ℝ) ≤ x - x ^ 3 / 6 + x ^ 4 * (5 / 96) := by
        have := (Rat.cast_nonneg (K := ℝ)).mpr h0
        simpa [sinB] using this
      simp only [sinB, cosB]
      push_cast
      rw [div_le_div_iff₀ hc0 hcl]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith [hs.2] :
        s ≤ x - x ^ 3 / 6 + x ^ 4 * (5 / 96)) hcl.le,
        mul_le_mul_of_nonneg_left (by linarith [hc.1] :
          1 - x ^ 2 / 2 - x ^ 4 * (5 / 96) ≤ c) h0']
    · have h0' : x - x ^ 3 / 6 + x ^ 4 * (5 / 96) < 0 := by
        have := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp h0)
        simpa [sinB] using this
      simp only [sinB, cosB]
      push_cast
      rw [div_le_div_iff₀ hc0 hch]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith [hs.2] :
        s ≤ x - x ^ 3 / 6 + x ^ 4 * (5 / 96)) hch.le,
        mul_le_mul_of_nonpos_left (by linarith [hc.2] :
          c ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96)) h0'.le]

lemma tanIv_spec {a b : ℚ} {r : ℚ × ℚ} (h : tanIv a b = some r) {w : ℝ}
    (hw : (a : ℝ) ≤ w ∧ w ≤ b) :
    0 < Real.cos w ∧ (r.1 : ℝ) ≤ Real.tan w ∧ Real.tan w ≤ r.2 := by
  unfold tanIv at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨h1, h2, h3⟩ := hc
  have h1' : (-1 : ℝ) ≤ a := by exact_mod_cast h1
  have h3' : (b : ℝ) ≤ 1 := by exact_mod_cast h3
  have h2' : (a : ℝ) ≤ b := by exact_mod_cast h2
  have hpi := Real.pi_gt_three
  have mem : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun y hy1 hy2 ↦ ⟨by linarith, by linarith⟩
  have hwm := mem w (by linarith [hw.1]) (by linarith [hw.2])
  have ham := mem a h1' (by linarith)
  have hbm := mem b (by linarith) h3'
  refine ⟨Real.cos_pos_of_mem_Ioo hwm, ?_, ?_⟩
  · have ha : |a| ≤ 1 := abs_le.mpr ⟨h1, h2.trans h3⟩
    exact (rdD_le' _).trans ((tan_bounds ha).1.trans
      (Real.strictMonoOn_tan.monotoneOn ham hwm hw.1))
  · have hb : |b| ≤ 1 := abs_le.mpr ⟨h1.trans h2, h3⟩
    exact ((Real.strictMonoOn_tan.monotoneOn hwm hbm hw.2).trans (tan_bounds hb).2).trans
      (le_rdU' _)

/-! ### The node `tan(a/2)` of a276: `(E - 1)/(i (E + 1))`, `E = exp(i a)` -/

lemma uI_val : ((-1 : ℚ) : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹) = Complex.I := by
  have h : ((-1 : ℚ) : ℂ) = -1 := by norm_num
  rw [h, Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  have e : (Real.pi : ℂ) * Complex.I * (((2 : ℕ) : ℂ)⁻¹) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma uI_fv (z : ℂ) : fv ovN uI z = Complex.I := by
  simp only [uI, fv]
  exact uI_val

lemma tan_form {w : ℂ} (hc : Complex.cos w ≠ 0) :
    (Complex.exp (Complex.I * (2 * w)) + -1) *
        (Complex.I * (Complex.exp (Complex.I * (2 * w)) + 1))⁻¹ =
      Complex.sin w / Complex.cos w ∧ Complex.exp (Complex.I * (2 * w)) + 1 ≠ 0 := by
  have he0 : Complex.exp (Complex.I * w) ≠ 0 := Complex.exp_ne_zero _
  have hE : Complex.exp (Complex.I * (2 * w)) =
      Complex.exp (Complex.I * w) * Complex.exp (Complex.I * w) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hinv : Complex.exp (-(Complex.I * w)) = (Complex.exp (Complex.I * w))⁻¹ :=
    Complex.exp_neg _
  have hcos : Complex.cos w =
      (Complex.exp (Complex.I * w) + (Complex.exp (Complex.I * w))⁻¹) / 2 := by
    rw [Complex.cos, show w * Complex.I = Complex.I * w from mul_comm _ _,
      show -w * Complex.I = -(Complex.I * w) by ring, hinv]
  have hsin : Complex.sin w =
      ((Complex.exp (Complex.I * w))⁻¹ - Complex.exp (Complex.I * w)) * Complex.I / 2 := by
    rw [Complex.sin, show w * Complex.I = Complex.I * w from mul_comm _ _,
      show -w * Complex.I = -(Complex.I * w) by ring, hinv]
  generalize Complex.exp (Complex.I * w) = e at he0 hE hcos hsin
  have h1 : e * e + 1 ≠ 0 := by
    intro h
    apply hc
    rw [hcos]
    have : e + e⁻¹ = (e * e + 1) / e := by field_simp
    rw [this, h]
    simp
  refine ⟨?_, by rw [hE]; exact h1⟩
  rw [hE, hcos, hsin, mul_inv, Complex.inv_I]
  field_simp
  ring

lemma fv_tan (σ : ℕ → UE) (a : ME) (z : ℂ) :
    fv ovN ((TG.tan a).node σ) z =
      (Complex.exp (Complex.I * fv ovN (a.toUE σ) z) + -1) *
        (Complex.I * (Complex.exp (Complex.I * fv ovN (a.toUE σ) z) + 1))⁻¹ := by
  have hI := uI_fv
  simp only [TG.node, tanE, fv, Pi.add_apply, Pi.mul_apply, Pi.inv_apply, Option.getD_none, hI]
  norm_num

/-! ### The check of a generator at a rational point -/

/-- The interval of the node of a generator from the intervals of the atoms; `none` when the
argument is not shown real, in the domain (positive for `log`; in `[-2, 2]` for `tan(a/2)`;
in `[-64, 64]` for `exp`, a bound on the size of the computation),
with non-zero denominators. -/
def entIv (env : ℕ → ℚ × ℚ) : TG → Option (ℚ × ℚ)
  | .const c => if 0 < c then some (rdD (logLo c), rdU (logHi c)) else none
  | .exp a =>
    match meIv env a with
    | some lh => if -64 ≤ lh.1 ∧ lh.2 ≤ 64 then ivExp (some lh) else none
    | none => none
  | .log a =>
    match meIv env a with
    | some lh => if 0 < lh.1 then some (rdD (logLo lh.1), rdU (logHi lh.2)) else none
    | none => none
  | .atan a =>
    match meIv env a with
    | some lh => some (if 0 < lh.1 then min (lh.1 / 2) (1 / 2) else -2, 2)
    | none => none
  | .tan a =>
    match meIv env a with
    | some lh => tanIv (lh.1 / 2) (lh.2 / 2)
    | none => none

/-- The conditions on a point `z` under which the reading of a generator holds there: the
denominators of its argument are not zero, and `cos(a/2) ≠ 0` for `tan(a/2)`. -/
def tgReg (f : ℕ → ℂ → ℂ) : TG → ℂ → Prop
  | .const _, _ => True
  | .exp a, z => ∀ D ∈ a.dens, D.pv f z ≠ 0
  | .log a, z => ∀ D ∈ a.dens, D.pv f z ≠ 0
  | .atan a, z => ∀ D ∈ a.dens, D.pv f z ≠ 0
  | .tan a, z => (∀ D ∈ a.dens, D.pv f z ≠ 0) ∧ Complex.cos (a.pv f z / 2) ≠ 0

/-- The expressions of the atoms are good at `t`, analytic, real, in their intervals. -/
def SigOK (t : ℚ) (σ : ℕ → UE) (env : ℕ → ℚ × ℚ) : Prop :=
  ∀ i, Good (t : ℂ) ovN (σ i) ∧ AnalyticAt ℂ (fv ovN (σ i)) (t : ℂ) ∧
    IvOK (fv ovN (σ i)) t (some (env i))

lemma arg_ok {t : ℚ} {σ : ℕ → UE} {env : ℕ → ℚ × ℚ} (hσ : SigOK t σ env) (a : ME)
    (r : ℚ × ℚ) (h : meIv env a = some r) :
    Good (t : ℂ) ovN (a.toUE σ) ∧ AnalyticAt ℂ (fv ovN (a.toUE σ)) (t : ℂ) ∧
      IvOK (fv ovN (a.toUE σ)) t (some r) ∧
      (∀ D ∈ a.dens.map (ME.toUE σ), ¬ fv ovN D =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      ∀ᶠ z in 𝓝 (t : ℂ), ∀ D ∈ a.dens, D.pv (fun i ↦ fv ovN (σ i)) z ≠ 0 := by
  have hf : EnvOK (fun i ↦ fv ovN (σ i)) t env := fun i ↦ ⟨(hσ i).2.1, (hσ i).2.2⟩
  obtain ⟨a1, i1, d1⟩ := meIv_spec hf a r h
  rw [pv_toUE] at a1 i1
  refine ⟨good_toUE (fun i ↦ (hσ i).1) a, a1, i1, ?_, ?_⟩
  · intro D hD
    obtain ⟨D', hD', rfl⟩ := List.mem_map.mp hD
    rw [← pv_toUE]
    exact not_eventually_zero_of_ne (d1 D' hD').1.continuousAt (d1 D' hD').2
  · exact ev_forall_mem _ fun D hD ↦ (d1 D hD).1.continuousAt.eventually_ne (d1 D hD).2

theorem node_ok {t : ℚ} {σ : ℕ → UE} {env : ℕ → ℚ × ℚ} (hσ : SigOK t σ env) :
    ∀ (g : TG) (r : ℚ × ℚ), entIv env g = some r →
      Good (t : ℂ) ovN (g.node σ) ∧ AnalyticAt ℂ (fv ovN (g.node σ)) (t : ℂ) ∧
        IvOK (fv ovN (g.node σ)) t (some r) ∧
        (∀ D ∈ g.densU σ, ¬ fv ovN D =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
        ∀ᶠ z in 𝓝 (t : ℂ), tgReg (fun i ↦ fv ovN (σ i)) g z
  | .const c, r, h => by
    simp only [entIv] at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    refine ⟨⟨trivial, Or.inr ⟨c, hc.ne', rfl⟩⟩, an_xFree ovN (u := .log (.cst c)) rfl _,
      ⟨Real.log c, ?_, ?_, ?_⟩, fun D hD ↦ by simp [TG.densU] at hD,
      Eventually.of_forall fun z ↦ trivial⟩
    · simp only [TG.node, fv]
      rw [Complex.ofReal_log hc'.le, Complex.ofReal_ratCast]
    · exact (rdD_le' _).trans (logLo_le hc)
    · exact (le_logHi hc).trans (le_rdU' _)
  | .exp a, r, h => by
    simp only [entIv] at h
    split at h
    · next lh ha =>
      split_ifs at h with hbd
      obtain ⟨g1, a1, i1, dn, ev⟩ := arg_ok hσ a lh ha
      have i2 := ivExp_ok i1
      rw [h] at i2
      refine ⟨⟨g1, (fun c hc ↦ by cases hc), fun _ ↦ a1⟩, ?_, ?_, dn, ev⟩
      · change AnalyticAt ℂ (fv ovN (.exp (a.toUE σ))) (t : ℂ)
        rw [fv_exp_none (ov := ovN) rfl]; exact a1.cexp
      · change IvOK (fv ovN (.exp (a.toUE σ))) t (some r)
        rw [fv_exp_none (ov := ovN) rfl]; exact i2
    · cases h
  | .log a, r, h => by
    simp only [entIv] at h
    split at h
    · next lh ha =>
      obtain ⟨lo, hi⟩ := lh
      simp only at h
      split_ifs at h with hlo
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨g1, a1, ⟨v, hv, h1, h2⟩, dn, ev⟩ := arg_ok hσ a (lo, hi) ha
      have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
      have hv0 : 0 < v := hlo'.trans_le h1
      have hhi : 0 < hi := by exact_mod_cast hlo'.trans_le (h1.trans h2)
      have hs : fv ovN (a.toUE σ) (t : ℂ) ∈ Complex.slitPlane := by
        rw [hv]; exact slit_of_real hv0
      refine ⟨⟨g1, Or.inl ⟨a1, hs⟩⟩, a1.clog hs, ⟨Real.log v, ?_, ?_, ?_⟩, dn, ev⟩
      · simp only [TG.node, fv]
        rw [hv, Complex.ofReal_log hv0.le]
      · exact (rdD_le' _).trans ((logLo_le hlo).trans (Real.log_le_log hlo' h1))
      · exact ((Real.log_le_log hv0 h2).trans (le_logHi hhi)).trans (le_rdU' _)
    · cases h
  | .atan a, r, h => by
    simp only [entIv] at h
    split at h
    · next lh ha =>
      obtain ⟨lo, hi⟩ := lh
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨g1, a1, ⟨v, hv, h1, -⟩, dn, ev⟩ := arg_ok hσ a (lo, hi) ha
      have hs : (1 + fv ovN (a.toUE σ) (t : ℂ) * Complex.I) /
          (1 - fv ovN (a.toUE σ) (t : ℂ) * Complex.I) ∈ Complex.slitPlane := by
        rw [hv]; exact atan_slit v
      refine ⟨⟨g1, a1, hs⟩, atan_analytic a1 hs, ⟨Real.arctan v, ?_, ?_, ?_⟩, dn, ev⟩
      · simp only [TG.node, fv]
        rw [hv, Complex.ofReal_arctan]
      · split_ifs with hlo
        · exact arctan_lb hlo h1
        · have := Real.neg_pi_div_two_lt_arctan v
          have := Real.pi_le_four
          push_cast; linarith
      · have := Real.arctan_lt_pi_div_two v
        have := Real.pi_le_four
        push_cast; linarith
    · cases h
  | .tan a, r, h => by
    simp only [entIv] at h
    split at h
    · next lh ha =>
      obtain ⟨lo, hi⟩ := lh
      simp only at h
      obtain ⟨g1, a1, ⟨v, hv, h1, h2⟩, dn, ev⟩ := arg_ok hσ a (lo, hi) ha
      obtain ⟨hcos, t1, t2⟩ := tanIv_spec h (w := v / 2)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hI : fv ovN uI = fun _ ↦ Complex.I := funext uI_fv
      have GuI : Good (t : ℂ) ovN uI := ⟨trivial, by norm_num, Or.inr ⟨-1, rfl⟩⟩
      have aIu : AnalyticAt ℂ (fv ovN (.mul uI (a.toUE σ))) (t : ℂ) := by
        change AnalyticAt ℂ (fv ovN uI * fv ovN (a.toUE σ)) (t : ℂ)
        rw [hI]
        exact analyticAt_const.mul a1
      have GE : Good (t : ℂ) ovN (tanE σ a) :=
        ⟨⟨GuI, g1⟩, (fun c hc ↦ by cases hc), fun _ ↦ aIu⟩
      have hfun : fv ovN ((TG.tan a).node σ) = fun z ↦
          (Complex.exp (Complex.I * fv ovN (a.toUE σ) z) + -1) *
            (Complex.I * (Complex.exp (Complex.I * fv ovN (a.toUE σ) z) + 1))⁻¹ :=
        funext (fv_tan σ a)
      have hw : fv ovN (a.toUE σ) (t : ℂ) = 2 * ((v / 2 : ℝ) : ℂ) := by
        rw [hv]; push_cast; ring
      have hcc : Complex.cos ((v / 2 : ℝ) : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_cos]
        exact_mod_cast hcos.ne'
      obtain ⟨f1, f2⟩ := tan_form hcc
      have aE : AnalyticAt ℂ (fun z ↦ Complex.exp (Complex.I * fv ovN (a.toUE σ) z)) (t : ℂ) :=
        (analyticAt_const.mul a1).cexp
      have hne : Complex.I * (Complex.exp (Complex.I * fv ovN (a.toUE σ) (t : ℂ)) + 1) ≠ 0 := by
        rw [hw]
        exact mul_ne_zero Complex.I_ne_zero f2
      have hadd1 : fv ovN (.add (tanE σ a) (.cst 1)) = fun z ↦
          Complex.exp (Complex.I * fv ovN (a.toUE σ) z) + 1 := by
        funext z
        simp only [tanE, fv, Pi.add_apply, Pi.mul_apply, Option.getD_none, uI_fv]
        norm_num
      refine ⟨⟨⟨GE, trivial⟩, GuI, GE, trivial⟩, ?_, ⟨Real.tan (v / 2), ?_, t1, t2⟩, ?_, ?_⟩
      · rw [hfun]
        exact (aE.add analyticAt_const).mul
          ((analyticAt_const.mul (aE.add analyticAt_const)).inv hne)
      · rw [fv_tan, hw, f1, Complex.ofReal_tan, Complex.tan_eq_sin_div_cos]
      · intro D hD
        simp only [TG.densU, List.mem_append, List.mem_singleton] at hD
        rcases hD with hD | rfl
        · exact dn D hD
        · rw [hadd1]
          refine not_eventually_zero_of_ne (aE.add analyticAt_const).continuousAt ?_
          rw [hw]
          exact f2
      · have hcont : ContinuousAt
            (fun z ↦ Complex.cos (a.pv (fun i ↦ fv ovN (σ i)) z / 2)) (t : ℂ) := by
          rw [pv_toUE]
          exact (Complex.continuous_cos.continuousAt).comp
            (a1.continuousAt.div_const 2)
        have hne' : Complex.cos (a.pv (fun i ↦ fv ovN (σ i)) (t : ℂ) / 2) ≠ 0 := by
          rw [pv_toUE, hw]
          have : (2 * ((v / 2 : ℝ) : ℂ)) / 2 = ((v / 2 : ℝ) : ℂ) := by ring
          rw [this]
          exact hcc
        filter_upwards [ev, hcont.eventually_ne hne'] with z z1 z2
        exact ⟨z1, z2⟩
    · cases h

/-! ### A tower with the pieces of the input its generators stand for -/

/-- A generator with the piece of the input it stands for. -/
inductive Ent where
  | cL (c : ℚ)
  | eT (a : ME)
  | uT (tb : PX) (pb : CPoly ℚ) (qm : ME)
  | gen (src : PX) (g : TG)
  deriving Inhabited

/-- The generator. -/
def Ent.tg : Ent → TG
  | .cL c => .const c
  | .eT a => .exp a
  | .uT _ _ qm => .tan qm
  | .gen _ g => g

/-- The tower of a276 (head = the last generator added). -/
def dOf (ds : List (ℕ × Ent)) : List (ℕ × TG) := ds.map fun ke ↦ (ke.1, ke.2.tg)

/-- The functions of the atoms. -/
def Fn (ds : List (ℕ × Ent)) : ℕ → ℂ → ℂ := fun i ↦ fv ovN (tdσ (dOf ds) i)

/-- The table of a tower. -/
def ctxOf : List (ℕ × Ent) → Ctx
  | [] => ⟨none, none, none, []⟩
  | (k, e) :: ds =>
    match e with
    | .cL c => ⟨some (k, c), (ctxOf ds).eT, (ctxOf ds).uT, (ctxOf ds).tab⟩
    | .eT _ => ⟨(ctxOf ds).cL, some k, (ctxOf ds).uT, (ctxOf ds).tab⟩
    | .uT _ pb _ => ⟨(ctxOf ds).cL, (ctxOf ds).eT, some (k, pb), (ctxOf ds).tab⟩
    | .gen src _ => ⟨(ctxOf ds).cL, (ctxOf ds).eT, (ctxOf ds).uT, (ctxOf ds).tab ++ [(src, k)]⟩

/-- The index of the last generator. -/
def topK : List (ℕ × Ent) → ℕ
  | [] => 0
  | ke :: _ => ke.1

/-- The argument of a subtree that is a generator, with its translation. -/
def srcArg : PX → TG → Option (PX × ME)
  | .exp a, .exp ga => some (a, ga)
  | .log a, .log ga => some (a, ga)
  | .atan a, .atan ga => some (a, ga)
  | _, _ => none

set_option linter.flexible false in
lemma srcArg_some {src : PX} {g : TG} {ag : PX × ME} (h : srcArg src g = some ag) :
    (src = .exp ag.1 ∧ g = .exp ag.2) ∨ (src = .log ag.1 ∧ g = .log ag.2) ∨
      (src = .atan ag.1 ∧ g = .atan ag.2) := by
  cases src <;> cases g <;> simp [srcArg] at h <;> subst h <;> simp

/-- The check of one generator against the table of the generators before it. -/
def entOK (C : Ctx) : Ent → Bool
  | .cL _ => C.eT.isNone
  | .eT a =>
    match C.cL with
    | none => decide (a = .atom 0)
    | some kc => decide (a = .mul (.atom kc.1) (.atom 0))
  | .uT tb pb qm => decide (polyOf tb = some pb) && rd C tb qm
  | .gen src g =>
    match srcArg src g with
    | some ag => rd C ag.1 ag.2
    | none => false

/-- **The check of a tower**: increasing indices, every generator the translation of its piece
of the input. -/
def towerOK : List (ℕ × Ent) → Bool
  | [] => true
  | (k, e) :: ds => towerOK ds && decide (topK ds < k) && entOK (ctxOf ds) e

/-- **The regular points** of a tower. -/
def Reg : List (ℕ × Ent) → ℂ → Prop
  | [], _ => True
  | (_, e) :: ds, z => Reg ds z ∧ tgReg (Fn ds) e.tg z

/-- The atoms of a table are below `k`. -/
def Below (C : Ctx) (k : ℕ) : Prop :=
  (∀ kc, C.cL = some kc → kc.1 < k) ∧ (∀ kT, C.eT = some kT → kT < k) ∧
    (∀ kp, C.uT = some kp → kp.1 < k) ∧ ∀ e ∈ C.tab, e.2 < k

lemma Below.mono {C : Ctx} {k k' : ℕ} (h : Below C k) (hk : k ≤ k') : Below C k' :=
  ⟨fun kc hc ↦ (h.1 kc hc).trans_le hk, fun kT hT ↦ (h.2.1 kT hT).trans_le hk,
    fun kp hp ↦ (h.2.2.1 kp hp).trans_le hk, fun e he ↦ (h.2.2.2 e he).trans_le hk⟩

lemma ctx_below : ∀ ds : List (ℕ × Ent), towerOK ds = true → Below (ctxOf ds) (topK ds + 1)
  | [], _ => ⟨(fun kc h ↦ by cases h), (fun kT h ↦ by cases h), (fun kp h ↦ by cases h),
      fun e he ↦ by simp [ctxOf] at he⟩
  | (k, e) :: ds, h => by
    simp only [towerOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, hk⟩, -⟩ := h
    have ih := (ctx_below ds h1).mono (show topK ds + 1 ≤ k + 1 by omega)
    cases e with
    | cL c =>
      refine ⟨fun kc hc ↦ ?_, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      simp only [ctxOf, Option.some.injEq] at hc
      subst hc
      simp [topK]
    | eT a =>
      refine ⟨ih.1, fun kT hT ↦ ?_, ih.2.2.1, ih.2.2.2⟩
      simp only [ctxOf, Option.some.injEq] at hT
      subst hT
      simp [topK]
    | uT tb pb qm =>
      refine ⟨ih.1, ih.2.1, fun kp hp ↦ ?_, ih.2.2.2⟩
      simp only [ctxOf, Option.some.injEq] at hp
      subst hp
      simp [topK]
    | gen src g =>
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun e he ↦ ?_⟩
      simp only [ctxOf, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ih.2.2.2 e he
      · simp [topK]

lemma Fn_cons (k : ℕ) (e : Ent) (ds : List (ℕ × Ent)) (i : ℕ) (z : ℂ) :
    Fn ((k, e) :: ds) i z =
      if i = k then fv ovN (e.tg.node (tdσ (dOf ds))) z else Fn ds i z := by
  simp only [Fn, dOf, List.map_cons, tdσ]
  split_ifs <;> rfl

lemma atoms_mono {C : Ctx} {f f' : ℕ → ℂ → ℂ} {z : ℂ} {k : ℕ} (h : AtomsOK C f z)
    (hb : Below C k) (hk : 0 < k) (hm : ∀ i, i < k → f' i z = f i z) : AtomsOK C f' z :=
  ⟨by rw [hm 0 hk]; exact h.hx,
    fun kc hc ↦ by rw [hm _ (hb.1 kc hc)]; exact h.hL kc hc,
    fun kT hT ↦ by rw [hm _ (hb.2.1 kT hT)]; exact h.hT kT hT,
    fun kp hp ↦ by rw [hm _ (hb.2.2.1 kp hp)]; exact h.hU kp hp,
    fun e he ↦ by rw [hm _ (hb.2.2.2 e he)]; exact h.hTab e he⟩

lemma pvFn (ds : List (ℕ × Ent)) (a : ME) (z : ℂ) :
    fv ovN (a.toUE (tdσ (dOf ds))) z = a.pv (Fn ds) z := by
  have := pv_toUE (ov := ovN) (tdσ (dOf ds)) a
  exact (congrFun this z).symm

/-- **At a regular point the functions of the generators have the values of the table.** -/
theorem atoms_ok : ∀ ds : List (ℕ × Ent), towerOK ds = true → ∀ z : ℂ, Reg ds z →
    AtomsOK (ctxOf ds) (Fn ds) z
  | [], _, z, _ => ⟨rfl, (fun kc h ↦ by cases h), (fun kT h ↦ by cases h), (fun kp h ↦ by cases h),
      fun e he ↦ by simp [ctxOf] at he⟩
  | (k, e) :: ds, h, z, hr => by
    simp only [towerOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, hk⟩, he⟩ := h
    have ih := atoms_ok ds h1 z hr.1
    have hb := (ctx_below ds h1).mono (show topK ds + 1 ≤ k by omega)
    have hk0 : 0 < k := by omega
    have hmono : ∀ i, i < k → Fn ((k, e) :: ds) i z = Fn ds i z := fun i hi ↦ by
      rw [Fn_cons, ite_eq_right (ne_of_lt hi)]
    have ih' := atoms_mono ih hb hk0 hmono
    have hself : Fn ((k, e) :: ds) k z = fv ovN (e.tg.node (tdσ (dOf ds))) z := by
      rw [Fn_cons, ite_eq_left rfl]
    have hreg := hr.2
    cases e with
    | cL c =>
      simp only [entOK, Option.isNone_iff_eq_none] at he
      refine ⟨ih'.hx, fun kc hc ↦ ?_, fun kT hT ↦ ?_, ih'.hU, ih'.hTab⟩
      · simp only [ctxOf, Option.some.injEq] at hc
        subst hc
        change Fn ((k, Ent.cL c) :: ds) k z = _
        rw [hself]
        simp [Ent.tg, TG.node, fv]
      · simp only [ctxOf] at hT
        rw [he] at hT
        cases hT
    | eT a =>
      refine ⟨ih'.hx, ih'.hL, fun kT hT ↦ ?_, ih'.hU, ih'.hTab⟩
      simp only [ctxOf, Option.some.injEq] at hT
      subst hT
      rw [hself]
      change Complex.exp (fv ovN (a.toUE (tdσ (dOf ds))) z) = Complex.exp (Ctx.lam _ * z)
      rw [pvFn]
      simp only [entOK] at he
      simp only [Ctx.lam, ctxOf]
      split at he
      · next hL =>
        simp only [decide_eq_true_eq] at he
        subst he
        rw [hL]
        change Complex.exp (Fn ds 0 z) = _
        rw [ih.hx, one_mul]
      · next kc hL =>
        simp only [decide_eq_true_eq] at he
        subst he
        rw [hL]
        change Complex.exp (Fn ds kc.1 z * Fn ds 0 z) = _
        rw [ih.hx, ih.hL kc hL]
    | uT tb pb qm =>
      simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨hpb, hrd⟩ := he
      obtain ⟨hden, hcos⟩ := hreg
      refine ⟨ih'.hx, ih'.hL, ih'.hT, fun kp hp ↦ ?_, ih'.hTab⟩
      simp only [ctxOf, Option.some.injEq] at hp
      subst hp
      refine ⟨qm.pv (Fn ds) z / 2, hcos, ?_, ?_⟩
      · change Fn ((k, Ent.uT tb pb qm) :: ds) k z = _
        rw [hself]
        change fv ovN ((TG.tan qm).node (tdσ (dOf ds))) z = _
        rw [fv_tan, pvFn]
        have e2 : qm.pv (Fn ds) z = 2 * (qm.pv (Fn ds) z / 2) := by ring
        rw [e2]
        have := (tan_form hcos).1
        rw [show 2 * (qm.pv (Fn ds) z / 2) / 2 = qm.pv (Fn ds) z / 2 by ring]
        exact this
      · change aeval z (toPoly pb) = 2 * (qm.pv (Fn ds) z / 2)
        rw [← polyOf_spec tb pb hpb z, rd_spec ih tb qm hrd hden]
        ring
    | gen src g =>
      simp only [entOK] at he
      split at he
      · next ag hag =>
        refine ⟨ih'.hx, ih'.hL, ih'.hT, ih'.hU, fun e' he' ↦ ?_⟩
        simp only [ctxOf, List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact ih'.hTab e' he'
        · change Fn ((k, Ent.gen src g) :: ds) k z = src.fn z
          rw [hself]
          rcases srcArg_some hag with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩
          · simp only [Ent.tg] at hreg ⊢
            rw [hg] at hreg ⊢
            change Complex.exp (fv ovN (ag.2.toUE (tdσ (dOf ds))) z) = Complex.exp (ag.1.fn z)
            rw [pvFn, rd_spec ih ag.1 ag.2 he hreg]
          · simp only [Ent.tg] at hreg ⊢
            rw [hg] at hreg ⊢
            change Complex.log (fv ovN (ag.2.toUE (tdσ (dOf ds))) z) = Complex.log (ag.1.fn z)
            rw [pvFn, rd_spec ih ag.1 ag.2 he hreg]
          · simp only [Ent.tg] at hreg ⊢
            rw [hg] at hreg ⊢
            change Complex.arctan (fv ovN (ag.2.toUE (tdσ (dOf ds))) z) =
              Complex.arctan (ag.1.fn z)
            rw [pvFn, rd_spec ih ag.1 ag.2 he hreg]
      · cases he

/-! ### The check of a rational point -/

/-- The interval of an atom: `[t, t]` (the atom is `x`) until a generator takes the index. -/
def look (t : ℚ) : List (ℕ × ℚ × ℚ) → ℕ → ℚ × ℚ
  | [], _ => (t, t)
  | kr :: env, i => if i = kr.1 then kr.2 else look t env i

/-- The intervals of the generators at `t`; `none` when a generator is not shown good there. -/
def twIv (t : ℚ) : List (ℕ × Ent) → Option (List (ℕ × ℚ × ℚ))
  | [] => some []
  | (k, e) :: ds =>
    match twIv t ds with
    | none => none
    | some env =>
      match entIv (look t env) e.tg with
      | none => none
      | some r => some ((k, r) :: env)

theorem tw_ok (t : ℚ) : ∀ (ds : List (ℕ × Ent)) (env : List (ℕ × ℚ × ℚ)),
    twIv t ds = some env →
      TDGood (t : ℂ) ovN (dOf ds) ∧ SigOK t (tdσ (dOf ds)) (look t env) ∧
        ∀ᶠ z in 𝓝 (t : ℂ), Reg ds z
  | [], env, h => by
    simp only [twIv, Option.some.injEq] at h
    subst h
    refine ⟨trivial, fun i ↦ ⟨trivial, analyticAt_id, ⟨t, by simp [dOf, tdσ, fv], le_rfl,
      le_rfl⟩⟩, Eventually.of_forall fun z ↦ trivial⟩
  | (k, e) :: ds, env, h => by
    simp only [twIv] at h
    split at h
    · cases h
    · next env' henv =>
      split at h
      · cases h
      · next r hr =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hd, hσ, hreg⟩ := tw_ok t ds env' henv
        obtain ⟨g1, a1, i1, dn, ev⟩ := node_ok hσ e.tg r hr
        refine ⟨⟨hd, g1, dn⟩, fun i ↦ ?_, ?_⟩
        · by_cases hi : i = k
          · subst hi
            simp only [dOf, List.map_cons, tdσ, look, ite_true]
            exact ⟨g1, a1, i1⟩
          · simp only [dOf, List.map_cons, tdσ, look, ite_eq_right hi]
            exact hσ i
        · filter_upwards [hreg, ev] with z z1 z2
          exact ⟨z1, z2⟩

/-- **The check of a point**: the generators are good at `t` and no visible denominator of the
integrand or of the candidate (`GAnti.dens`) vanishes there. -/
def ptChk (ds : List (ℕ × Ent)) (e : ME) (A : GAnti) (t : ℚ) : Bool :=
  match twIv t ds with
  | none => false
  | some env => (A.dens e).all fun D ↦ nzIv (meIv (look t env) D)

/-- **The antiderivative found in the tower, for the function typed.** If the tower is the
translation of pieces of the tree `p` (`towerOK`), the integrand `e` of the tower is the
translation of `p` (`rd`), the rational point `t` passes `ptChk` and `gCheck` accepts the
candidate `A`, then:

* near `t`, the function of `p` (principal branches) is the function of `e`;
* on a punctured neighbourhood of `t`, the function of `p` is the derivative of the candidate
  `v + ∑ cᵢ log uᵢ + ∑ₖ mₖ ∑_{sₖ(a) = 0} rₖ(a)/sₖ′(a) log(Uₖ − a)` (written with `u′/u`), the
  `cᵢ`, `mₖ` having derivative zero there;
* the germ of the function of `p` at `t` has an elementary integral in the differential field
  of germs of meromorphic functions at `t`. -/
theorem tower_real {ds : List (ℕ × Ent)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h0 : towerOK ds = true) (h1 : rd (ctxOf ds) p e = true) (h2 : ptChk ds e A t = true)
    (h3 : gCheck (tdClev (dOf ds)).O (tdClev (dOf ds)).atom A e = true) :
    (∀ᶠ z in 𝓝 (t : ℂ), p.fn z = fv ovN (e.toUE (tdσ (dOf ds))) z) ∧
      (∀ᶠ z in 𝓝[≠] (t : ℂ), p.fn z = deriv (fv ovN (A.v.toUE (tdσ (dOf ds)))) z +
        (A.logs.map fun cu ↦ fv ovN (cu.1.toUE (tdσ (dOf ds))) z *
          (deriv (fv ovN (cu.2.toUE (tdσ (dOf ds)))) z /
            fv ovN (cu.2.toUE (tdσ (dOf ds))) z)).sum +
        (A.rs.map fun u ↦ fv ovN (u.1.toUE (tdσ (dOf ds))) z *
          (deriv (fv ovN (u.2.2.2.toUE (tdσ (dOf ds)))) z *
            (aeval (fv ovN (u.2.2.2.toUE (tdσ (dOf ds))) z) (toPoly u.2.1) /
              aeval (fv ovN (u.2.2.2.toUE (tdσ (dOf ds))) z) (toPoly u.2.2.1)))).sum) ∧
      (∀ cu ∈ A.logs, deriv (fv ovN (cu.1.toUE (tdσ (dOf ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      (∀ u ∈ A.rs, deriv (fv ovN (u.1.toUE (tdσ (dOf ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      ∃ hm : MeromorphicAt p.fn (t : ℂ), HasElementaryIntegral (mk p.fn hm) := by
  unfold ptChk at h2
  split at h2
  · cases h2
  next env henv =>
  obtain ⟨hd, hσ, hreg⟩ := tw_ok t ds env henv
  have hf : EnvOK (Fn ds) t (look t env) := fun i ↦ ⟨(hσ i).2.1, (hσ i).2.2⟩
  have hD : ∀ D ∈ A.dens e, AnalyticAt ℂ (D.pv (Fn ds)) (t : ℂ) ∧ D.pv (Fn ds) (t : ℂ) ≠ 0 :=
    fun D hD' ↦ nzIv_spec hf (List.all_eq_true.mp h2 D hD')
  have hden : ∀ D ∈ A.dens e, ¬ fv ovN (D.toUE (tdσ (dOf ds))) =ᶠ[𝓝[≠] (t : ℂ)] 0 := by
    intro D hD'
    rw [← pv_toUE]
    exact not_eventually_zero_of_ne (hD D hD').1.continuousAt (hD D hD').2
  have key := towerAnti_real (dOf ds) A e h3 hd hden
  have hsub : ∀ D ∈ e.dens, D ∈ A.dens e := fun D hD' ↦ by
    simp only [GAnti.dens, List.mem_append]
    exact Or.inl (Or.inl (Or.inl hD'))
  have hde : ∀ᶠ z in 𝓝 (t : ℂ), ∀ D ∈ e.dens, D.pv (Fn ds) z ≠ 0 :=
    ev_forall_mem _ fun D hD' ↦
      (hD D (hsub D hD')).1.continuousAt.eventually_ne (hD D (hsub D hD')).2
  have hread : ∀ᶠ z in 𝓝 (t : ℂ), p.fn z = fv ovN (e.toUE (tdσ (dOf ds))) z := by
    filter_upwards [hreg, hde] with z hz1 hz2
    rw [rd_spec (atoms_ok ds h0 z hz1) p e h1 hz2, pvFn]
  have hread' : p.fn =ᶠ[𝓝[≠] (t : ℂ)] fv ovN (e.toUE (tdσ (dOf ds))) :=
    hread.filter_mono nhdsWithin_le_nhds
  refine ⟨hread, ?_, key.2.1, key.2.2, ?_⟩
  · filter_upwards [hread', key.1] with z z1 z2
    rw [z1]
    exact z2
  · have hσg := tdσ_good (dOf ds) hd
    have hT := td_tow (dOf ds) hd
    rw [val_atom hσg] at hT
    have hG : A.Good (fun i ↦ mk (fv ovN (tdσ (dOf ds) i)) (mer _ (hσg i))) e :=
      gantiGood_of_dens _ _ A e fun D hD' ↦ by
        rw [pv_toUE]
        exact hden D hD'
    have hel := gCheck_elementary_hom hT A e h3 hG
    obtain ⟨hme, hev⟩ := rep_ev (fun i ↦ fv ovN (tdσ (dOf ds) i)) (fun i ↦ mer _ (hσg i)) e
    rw [pv_toUE] at hme
    have hmp : MeromorphicAt p.fn (t : ℂ) := hme.congr hread'.symm
    refine ⟨hmp, ?_⟩
    have heq : mk p.fn hmp = e.ev fun i ↦ mk (fv ovN (tdσ (dOf ds) i)) (mer _ (hσg i)) := by
      rw [hev, mk_eq_mk]
      rw [pv_toUE]
      exact hread'
    rw [heq]
    exact hel

/-! ### The search for a point -/

/-- The rational points tried, in order. -/
def certPts : List ℚ :=
  [1 / 2, 1, 1 / 4, 3 / 2, 3 / 4, 2, 1 / 3, 5 / 4, 2 / 3, 1 / 8, 3, 5 / 2, 7 / 4, 4, 1 / 16, 5,
    -1 / 2, -1, -1 / 4, -3 / 2, -2, -3]

/-- **The checks that do not run `gCheck`**: the tower and the integrand are translations of
the tree (`towerOK`, `rd`), and one of the points of `certPts` passes `ptChk`; the point. -/
def certPre (ds : List (ℕ × Ent)) (p : PX) (e : ME) (A : GAnti) : Option ℚ :=
  if towerOK ds && rd (ctxOf ds) p e then certPts.find? (ptChk ds e A) else none

lemma certPre_spec {ds : List (ℕ × Ent)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h : certPre ds p e A = some t) :
    towerOK ds = true ∧ rd (ctxOf ds) p e = true ∧ ptChk ds e A t = true := by
  unfold certPre at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.1, hc.2, List.find?_some h⟩

/-- `tower_real` from the value of `certPre` and of `gCheck` in the description
`tdClev (dOf ds)`: the two values the command-line tool computes. -/
theorem cert_real {ds : List (ℕ × Ent)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h : certPre ds p e A = some t)
    (h3 : gCheck (tdClev (dOf ds)).O (tdClev (dOf ds)).atom A e = true) :
    (∀ᶠ z in 𝓝 (t : ℂ), p.fn z = fv ovN (e.toUE (tdσ (dOf ds))) z) ∧
      (∀ᶠ z in 𝓝[≠] (t : ℂ), p.fn z = deriv (fv ovN (A.v.toUE (tdσ (dOf ds)))) z +
        (A.logs.map fun cu ↦ fv ovN (cu.1.toUE (tdσ (dOf ds))) z *
          (deriv (fv ovN (cu.2.toUE (tdσ (dOf ds)))) z /
            fv ovN (cu.2.toUE (tdσ (dOf ds))) z)).sum +
        (A.rs.map fun u ↦ fv ovN (u.1.toUE (tdσ (dOf ds))) z *
          (deriv (fv ovN (u.2.2.2.toUE (tdσ (dOf ds)))) z *
            (aeval (fv ovN (u.2.2.2.toUE (tdσ (dOf ds))) z) (toPoly u.2.1) /
              aeval (fv ovN (u.2.2.2.toUE (tdσ (dOf ds))) z) (toPoly u.2.2.1)))).sum) ∧
      (∀ cu ∈ A.logs, deriv (fv ovN (cu.1.toUE (tdσ (dOf ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      (∀ u ∈ A.rs, deriv (fv ovN (u.1.toUE (tdσ (dOf ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      ∃ hm : MeromorphicAt p.fn (t : ℂ), HasElementaryIntegral (mk p.fn hm) :=
  tower_real (certPre_spec h).1 (certPre_spec h).2.1 (certPre_spec h).2.2 h3

end GenAnti.T285
