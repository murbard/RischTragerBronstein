import RischTragerBronstein.Mixed.Ball296
import RischTragerBronstein.Mixed.ReadReal290

/-!
# A reading proved at a point that is not real, and `Good` with values that are not real (a296)

`Uni.R290.read_real` (a290) proves a reading at a rational point `t`: the checker `rd t` of
the two expressions, and `Uni.HR.goodW t` on both, whose enclosures are real intervals. Two
kinds of inputs are out of its reach:

* a square root of a radicand that is negative on the whole real line
  (`sqrt(-exp(2x) - 1)`): every real point is on the cut of the principal root, so no real
  point is `Good`;
* a logarithm, a root or an arctangent of an expression in `exp(i x)` (`log(sin x)` read
  through Euler's formulas): the argument is real at a real point, but `gk` has no enclosure of
  `exp(i t)`.

Here:

* `rdZ a b` — a checker of a reading with no point: the two expressions are equal as
  polynomials in their atoms (`Uni.HR.peq`), or have the same constructor with checked
  arguments (sums and products up to the order), or are `exp(u)` against a product of
  exponentials whose formal logarithm is `u` (`lgE`, `Uni.HR.lg`), or `exp(u)` against
  `1/exp(v)` with `u` checked against `−v`. **`rdZ_spec`**: the two complex functions are equal
  at every point.
* `gkC p q e` — the conditions `Good` at `z₀ = p + q i` (`p`, `q` rational) with the values
  enclosed in discs (`Uni.C296.Bl`); at a real point the real enclosure of `gk` is used for the
  value of a root, a logarithm or an arctangent. **`gkC_good`**; `goodWC`, **`goodWC_spec`**
  (nothing asked of the sums, products, opposites and reciprocals at the top, as `goodW`).
* **`read_cplx`**: `Uni.R290.read_real` at `z₀ = p + q i` with these checkers.

No axiom beyond the three standard ones.
-/

open Filter Topology Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

namespace Uni.C296

open Uni Uni.RM Uni.GE Uni.HR

/-! ### The checker of a reading, at every point -/

/-- A product of exponentials (and factors `1`, reciprocals). -/
def lgE : UE → Bool
  | .exp _ => true
  | .mul a b => lgE a && lgE b
  | .inv a => lgE a
  | .cst c => decide (c = 1)
  | _ => false

theorem lgE_spec : ∀ b : UE, lgE b = true →
    ∀ z : ℂ, fv ov0 b z = Complex.exp (fv ov0 (lg b) z)
  | .exp _, _, _ => rfl
  | .mul a b, h, z => by
    simp only [lgE, Bool.and_eq_true] at h
    show fv ov0 a z * fv ov0 b z = Complex.exp (fv ov0 (lg a) z + fv ov0 (lg b) z)
    rw [Complex.exp_add, ← lgE_spec a h.1 z, ← lgE_spec b h.2 z]
  | .inv a, h, z => by
    simp only [lgE] at h
    show (fv ov0 a z)⁻¹ = Complex.exp (-(fv ov0 (lg a) z))
    rw [Complex.exp_neg, ← lgE_spec a h z]
  | .cst c, h, z => by
    simp only [lgE, decide_eq_true_eq] at h
    subst h
    show ((1 : ℚ) : ℂ) = Complex.exp (fv ov0 (lg (.cst 1)) z)
    simp [lg, fv]
  | .x, h, _ => by simp [lgE] at h
  | .add _ _, h, _ => by simp [lgE] at h
  | .neg _, h, _ => by simp [lgE] at h
  | .root _ _, h, _ => by simp [lgE] at h
  | .log _, h, _ => by simp [lgE] at h
  | .atan _, h, _ => by simp [lgE] at h

/-- **The checker** (see the header). -/
def rdZ : UE → UE → Bool
  | .add a₁ a₂, b => peq (.add a₁ a₂) b ||
    (match b with
      | .add b₁ b₂ => (rdZ a₁ b₁ && rdZ a₂ b₂) || (rdZ a₁ b₂ && rdZ a₂ b₁)
      | _ => false)
  | .mul a₁ a₂, b => peq (.mul a₁ a₂) b ||
    (match b with
      | .mul b₁ b₂ => (rdZ a₁ b₁ && rdZ a₂ b₂) || (rdZ a₁ b₂ && rdZ a₂ b₁)
      | _ => false)
  | .neg a₁, b => peq (.neg a₁) b ||
    (match b with
      | .neg b₁ => rdZ a₁ b₁
      | _ => false)
  | .inv a₁, b => peq (.inv a₁) b ||
    (match b with
      | .inv b₁ => rdZ a₁ b₁
      | _ => false)
  | .root n a₁, b => peq (.root n a₁) b ||
    (match b with
      | .root m b₁ => decide (n = m) && rdZ a₁ b₁
      | _ => false)
  | .exp a₁, b => peq (.exp a₁) b || (lgE b && peq a₁ (lg b)) ||
    (match b with
      | .exp b₁ => rdZ a₁ b₁
      | .inv (.exp b₁) => rdZ a₁ (.neg b₁)
      | _ => false)
  | .log a₁, b => peq (.log a₁) b ||
    (match b with
      | .log b₁ => rdZ a₁ b₁
      | _ => false)
  | .atan a₁, b => peq (.atan a₁) b ||
    (match b with
      | .atan b₁ => rdZ a₁ b₁
      | _ => false)
  | .x, b => peq .x b
  | .cst c, b => peq (.cst c) b

/-- **`rdZ` proves the equality of the complex functions at every point.** -/
theorem rdZ_spec : ∀ a b : UE, rdZ a b = true → ∀ z : ℂ, fv ov0 a z = fv ov0 b z
  | .x, b, h, z => peq_spec (by simpa only [rdZ] using h) z
  | .cst c, b, h, z => peq_spec (by simpa only [rdZ] using h) z
  | .add a₁ a₂, b, h, z => by
    simp only [rdZ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact peq_spec h z
    · cases b with
      | add b₁ b₂ =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | h
        · show fv ov0 a₁ z + fv ov0 a₂ z = fv ov0 b₁ z + fv ov0 b₂ z
          rw [rdZ_spec a₁ b₁ h.1 z, rdZ_spec a₂ b₂ h.2 z]
        · show fv ov0 a₁ z + fv ov0 a₂ z = fv ov0 b₁ z + fv ov0 b₂ z
          rw [rdZ_spec a₁ b₂ h.1 z, rdZ_spec a₂ b₁ h.2 z, add_comm]
      | _ => simp at h
  | .mul a₁ a₂, b, h, z => by
    simp only [rdZ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact peq_spec h z
    · cases b with
      | mul b₁ b₂ =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | h
        · show fv ov0 a₁ z * fv ov0 a₂ z = fv ov0 b₁ z * fv ov0 b₂ z
          rw [rdZ_spec a₁ b₁ h.1 z, rdZ_spec a₂ b₂ h.2 z]
        · show fv ov0 a₁ z * fv ov0 a₂ z = fv ov0 b₁ z * fv ov0 b₂ z
          rw [rdZ_spec a₁ b₂ h.1 z, rdZ_spec a₂ b₁ h.2 z, mul_comm]
      | _ => simp at h
  | .neg a₁, b, h, z => by
    simp only [rdZ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact peq_spec h z
    · cases b with
      | neg b₁ =>
        show -fv ov0 a₁ z = -fv ov0 b₁ z
        rw [rdZ_spec a₁ b₁ h z]
      | _ => simp at h
  | .inv a₁, b, h, z => by
    simp only [rdZ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact peq_spec h z
    · cases b with
      | inv b₁ =>
        show (fv ov0 a₁ z)⁻¹ = (fv ov0 b₁ z)⁻¹
        rw [rdZ_spec a₁ b₁ h z]
      | _ => simp at h
  | .root n a₁, b, h, z => by
    simp only [rdZ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact peq_spec h z
    · cases b with
      | root m b₁ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        show fv ov0 a₁ z ^ ((n : ℂ)⁻¹) = fv ov0 b₁ z ^ ((n : ℂ)⁻¹)
        rw [rdZ_spec a₁ b₁ h z]
      | _ => simp at h
  | .exp a₁, b, h, z => by
    simp only [rdZ, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact peq_spec h z
    · simp only [Bool.and_eq_true] at h
      show Complex.exp (fv ov0 a₁ z) = fv ov0 b z
      rw [lgE_spec b h.1 z, peq_spec h.2 z]
    · cases b with
      | exp b₁ =>
        show Complex.exp (fv ov0 a₁ z) = Complex.exp (fv ov0 b₁ z)
        rw [rdZ_spec a₁ b₁ h z]
      | inv b' =>
        cases b' with
        | exp b₁ =>
          show Complex.exp (fv ov0 a₁ z) = (Complex.exp (fv ov0 b₁ z))⁻¹
          rw [rdZ_spec a₁ (.neg b₁) h z]
          show Complex.exp (-fv ov0 b₁ z) = (Complex.exp (fv ov0 b₁ z))⁻¹
          exact Complex.exp_neg _
        | _ => simp at h
      | _ => simp at h
  | .log a₁, b, h, z => by
    simp only [rdZ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact peq_spec h z
    · cases b with
      | log b₁ =>
        show Complex.log (fv ov0 a₁ z) = Complex.log (fv ov0 b₁ z)
        rw [rdZ_spec a₁ b₁ h z]
      | _ => simp at h
  | .atan a₁, b, h, z => by
    simp only [rdZ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact peq_spec h z
    · cases b with
      | atan b₁ =>
        show Complex.arctan (fv ov0 a₁ z) = Complex.arctan (fv ov0 b₁ z)
        rw [rdZ_spec a₁ b₁ h z]
      | _ => simp at h

/-! ### `Good` at `p + q i`, values in discs -/

/-- The real enclosure of `gk` at a real point, as a disc. -/
def rIv (p q : ℚ) (e : UE) : Option Bl :=
  if q = 0 then
    match gk [] p e with
    | some (some (lo, hi)) => some ⟨(lo + hi) / 2, 0, (hi - lo) / 2⟩
    | _ => none
  else none

lemma toC_zero (p : ℚ) : toC p 0 = (p : ℂ) := by simp [toC]

lemma rIv_spec {p q : ℚ} {e : UE} {B : Bl} (h : rIv p q e = some B) :
    B.mem (fv ov0 e (toC p q)) := by
  unfold rIv at h
  split_ifs at h with hq
  subst hq
  split at h
  · next lo hi hgk =>
    obtain rfl := Option.some.inj h
    obtain ⟨-, -, v, hv, hlo, hhi⟩ :=
      gk_good (ov := ov0) (ovs := []) (t := p) (fun _ _ h ↦ by cases h) e _ hgk
    rw [toC_zero, hv]
    unfold Bl.mem
    have e1 : ((v : ℝ) : ℂ) - (Bl.mk ((lo + hi) / 2) 0 ((hi - lo) / 2)).c =
        ((v - ((lo : ℝ) + hi) / 2 : ℝ) : ℂ) := by
      simp only [Bl.c, toC]; push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_le]
    push_cast
    constructor <;> linarith
  · cases h

/-- A binary operation on enclosures, rounded. -/
def bop (f : Bl → Bl → Bl) : Option Bl → Option Bl → Option Bl
  | some A, some B => some (f A B).rnd
  | _, _ => none

lemma bop_spec {f : Bl → Bl → Bl} {g : ℂ → ℂ → ℂ}
    (hf : ∀ (A B : Bl) (v w : ℂ), A.mem v → B.mem w → (f A B).mem (g v w))
    {ra rb : Option Bl} {v w : ℂ} (ha : ∀ A, ra = some A → A.mem v)
    (hb : ∀ A, rb = some A → A.mem w) : ∀ B, bop f ra rb = some B → B.mem (g v w) := by
  intro B h
  rcases ra with _ | A
  · simp [bop] at h
  rcases rb with _ | A'
  · simp [bop] at h
  simp only [bop, Option.some.injEq] at h
  subst h
  exact mem_rnd (hf A A' v w (ha A rfl) (hb A' rfl))

/-- **The checker** at `p + q i`: `some r` when the expression is good there and its function
analytic there, with the disc `r` of its value when `r = some B`. -/
def gkC (p q : ℚ) : UE → Option (Option Bl)
  | .x => some (some ⟨p, q, 0⟩)
  | .cst c => some (some (Bl.ofQ c))
  | .add a b => (gkC p q a).bind fun ra ↦ (gkC p q b).map fun rb ↦ bop Bl.add ra rb
  | .mul a b => (gkC p q a).bind fun ra ↦ (gkC p q b).map fun rb ↦ bop Bl.mul ra rb
  | .neg a => (gkC p q a).map fun ra ↦ ra.map Bl.neg
  | .inv a => (gkC p q a).bind fun ra ↦
      match ra with
      | some A => if A.nz then some (some A.inv.rnd) else none
      | none => none
  | .exp a => (gkC p q a).map fun ra ↦ ra.bind Bl.exp?
  | .root n a =>
    if n = 0 then none else
    match a with
    | .cst c => some (if n = 2 ∧ c = -1 then some ⟨0, 1, 0⟩ else rIv p q (.root n (.cst c)))
    | a' => (gkC p q a').bind fun ra ↦
      match ra with
      | some A => if A.slit then some (rIv p q (.root n a')) else none
      | none => none
  | .log a =>
    match a with
    | .cst c => if c = 0 then none else some (rIv p q (.log (.cst c)))
    | a' => (gkC p q a').bind fun ra ↦
      match ra with
      | some A => if A.slit then some (rIv p q (.log a')) else none
      | none => none
  | .atan a => (gkC p q a).bind fun ra ↦
      match ra with
      | some A =>
        if ((Bl.ofQ 1).add A.mulI.neg).nz &&
            (((Bl.ofQ 1).add A.mulI).mul ((Bl.ofQ 1).add A.mulI.neg).inv).slit
        then some (rIv p q (.atan a)) else none
      | none => none

lemma gkC_root_ne {p q : ℚ} {n : ℕ} {a : UE} (ha : ∀ c, a ≠ .cst c) :
    gkC p q (.root n a) = if n = 0 then none else (gkC p q a).bind fun ra ↦
      match ra with
      | some A => if A.slit then some (rIv p q (.root n a)) else none
      | none => none := by
  cases a with
  | cst c => exact absurd rfl (ha c)
  | _ => rfl

lemma gkC_log_ne {p q : ℚ} {a : UE} (ha : ∀ c, a ≠ .cst c) :
    gkC p q (.log a) = (gkC p q a).bind fun ra ↦
      match ra with
      | some A => if A.slit then some (rIv p q (.log a)) else none
      | none => none := by
  cases a with
  | cst c => exact absurd rfl (ha c)
  | _ => rfl

lemma kap_val : ((-1 : ℚ) : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹) = Complex.I := by
  have h : ((-1 : ℚ) : ℂ) = -1 := by norm_num
  rw [h, Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  have e : (Real.pi : ℂ) * Complex.I * (((2 : ℕ) : ℂ)⁻¹) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- **The checker is sound.** -/
theorem gkC_good (p q : ℚ) : ∀ (u : UE) (r : Option Bl), gkC p q u = some r →
    Good (toC p q) ov0 u ∧ AnalyticAt ℂ (fv ov0 u) (toC p q) ∧
      ∀ B, r = some B → B.mem (fv ov0 u (toC p q))
  | .x, r, h => by
    simp only [gkC, Option.some.injEq] at h; subst h
    refine ⟨trivial, analyticAt_id, fun B hB ↦ ?_⟩
    obtain rfl := Option.some.inj hB
    simp [Bl.mem, Bl.c, fv]
  | .cst c, r, h => by
    simp only [gkC, Option.some.injEq] at h; subst h
    refine ⟨trivial, analyticAt_const, fun B hB ↦ ?_⟩
    obtain rfl := Option.some.inj hB
    exact mem_ofQ c
  | .add a b, r, h => by
    simp only [gkC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ra, ha, rb, hb, rfl⟩ := h
    obtain ⟨g1, a1, i1⟩ := gkC_good p q a ra ha
    obtain ⟨g2, a2, i2⟩ := gkC_good p q b rb hb
    exact ⟨⟨g1, g2⟩, a1.add a2,
      bop_spec (g := fun v w ↦ v + w) (fun _ _ _ _ hv hw ↦ mem_add hv hw) i1 i2⟩
  | .mul a b, r, h => by
    simp only [gkC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ra, ha, rb, hb, rfl⟩ := h
    obtain ⟨g1, a1, i1⟩ := gkC_good p q a ra ha
    obtain ⟨g2, a2, i2⟩ := gkC_good p q b rb hb
    exact ⟨⟨g1, g2⟩, a1.mul a2,
      bop_spec (g := fun v w ↦ v * w) (fun _ _ _ _ hv hw ↦ mem_mul hv hw) i1 i2⟩
  | .neg a, r, h => by
    simp only [gkC, Option.map_eq_some_iff] at h
    obtain ⟨ra, ha, rfl⟩ := h
    obtain ⟨g1, a1, i1⟩ := gkC_good p q a ra ha
    refine ⟨g1, a1.neg, fun B hB ↦ ?_⟩
    obtain ⟨A, rfl, rfl⟩ := Option.map_eq_some_iff.mp hB
    exact mem_neg (i1 A rfl)
  | .inv a, r, h => by
    simp only [gkC, Option.bind_eq_some_iff] at h
    obtain ⟨ra, ha, h⟩ := h
    obtain ⟨g1, a1, i1⟩ := gkC_good p q a ra ha
    rcases ra with _ | A
    · simp at h
    simp only at h
    split_ifs at h with hnz
    obtain rfl := Option.some.inj h
    have hA := i1 A rfl
    obtain ⟨hpos, hle⟩ := mem_nz hA hnz
    have hv0 : fv ov0 a (toC p q) ≠ 0 := norm_pos_iff.mp (hpos.trans_le hle)
    refine ⟨g1, a1.inv hv0, fun B hB ↦ ?_⟩
    obtain rfl := Option.some.inj hB
    exact mem_rnd (mem_inv hA hnz)
  | .exp a, r, h => by
    simp only [gkC, Option.map_eq_some_iff] at h
    obtain ⟨ra, ha, rfl⟩ := h
    obtain ⟨g1, a1, i1⟩ := gkC_good p q a ra ha
    refine ⟨⟨g1, fun c hc ↦ absurd hc (by simp), fun _ ↦ a1⟩, ?_, fun B hB ↦ ?_⟩
    · rw [fv_exp_none (ov := ov0) rfl]; exact a1.cexp
    · obtain ⟨A, rfl, hE⟩ := Option.bind_eq_some_iff.mp hB
      exact mem_exp (i1 A rfl) hE
  | .root n a, r, h => by
    have hn : n ≠ 0 := by
      rintro rfl; rcases a <;> simp [gkC] at h
    by_cases hca : ∃ c, a = .cst c
    · obtain ⟨c, rfl⟩ := hca
      simp only [gkC, hn, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨⟨trivial, hn, Or.inr ⟨c, rfl⟩⟩, an_xFree ov0 (u := .root n (.cst c)) rfl _,
        fun B hB ↦ ?_⟩
      split_ifs at hB with hk
      · obtain rfl := Option.some.inj hB
        obtain ⟨rfl, rfl⟩ := hk
        have hv : fv ov0 (.root 2 (.cst (-1))) (toC p q) = Complex.I := by
          simp only [fv]; exact kap_val
        rw [hv]
        simp [Bl.mem, Bl.c, toC]
      · exact rIv_spec hB
    · simp only [not_exists] at hca
      rw [gkC_root_ne hca] at h
      simp only [hn, ↓reduceIte, Option.bind_eq_some_iff] at h
      obtain ⟨ra, ha, h⟩ := h
      obtain ⟨g1, a1, i1⟩ := gkC_good p q _ ra ha
      rcases ra with _ | A
      · simp at h
      simp only at h
      split_ifs at h with hsl
      obtain rfl := Option.some.inj h
      have hs : fv ov0 a (toC p q) ∈ Complex.slitPlane := mem_slit (i1 A rfl) hsl
      exact ⟨⟨g1, hn, Or.inl ⟨a1, hs⟩⟩, a1.cpow analyticAt_const hs, fun B hB ↦ rIv_spec hB⟩
  | .log a, r, h => by
    by_cases hca : ∃ c, a = .cst c
    · obtain ⟨c, rfl⟩ := hca
      simp only [gkC] at h
      split_ifs at h with hc0
      obtain rfl := Option.some.inj h
      exact ⟨⟨trivial, Or.inr ⟨c, hc0, rfl⟩⟩, an_xFree ov0 (u := .log (.cst c)) rfl _,
        fun B hB ↦ rIv_spec hB⟩
    · simp only [not_exists] at hca
      rw [gkC_log_ne hca] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨ra, ha, h⟩ := h
      obtain ⟨g1, a1, i1⟩ := gkC_good p q _ ra ha
      rcases ra with _ | A
      · simp at h
      simp only at h
      split_ifs at h with hsl
      obtain rfl := Option.some.inj h
      have hs : fv ov0 a (toC p q) ∈ Complex.slitPlane := mem_slit (i1 A rfl) hsl
      exact ⟨⟨g1, Or.inl ⟨a1, hs⟩⟩, a1.clog hs, fun B hB ↦ rIv_spec hB⟩
  | .atan a, r, h => by
    simp only [gkC, Option.bind_eq_some_iff] at h
    obtain ⟨ra, ha, h⟩ := h
    obtain ⟨g1, a1, i1⟩ := gkC_good p q a ra ha
    rcases ra with _ | A
    · simp at h
    simp only at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true] at hc
    have hA := i1 A rfl
    have h1 : (Bl.ofQ 1).mem (1 : ℂ) := by simpa using mem_ofQ 1
    have hnum := mem_add h1 (mem_mulI hA)
    have hden := mem_add h1 (mem_neg (mem_mulI hA))
    have hq := mem_mul hnum (mem_inv hden hc.1)
    have hs : (1 + fv ov0 a (toC p q) * Complex.I) / (1 - fv ov0 a (toC p q) * Complex.I) ∈
        Complex.slitPlane := by
      have := mem_slit hq hc.2
      rwa [← sub_eq_add_neg, ← div_eq_mul_inv] at this
    exact ⟨⟨g1, a1, hs⟩, atan_analytic a1 hs, fun B hB ↦ rIv_spec hB⟩

/-- **The conditions `Good` alone** at `p + q i`: `gkC` at the nodes, nothing asked of the
sums, products, opposites and reciprocals above them. -/
def goodWC (p q : ℚ) : UE → Bool
  | .add a b => goodWC p q a && goodWC p q b
  | .mul a b => goodWC p q a && goodWC p q b
  | .neg a => goodWC p q a
  | .inv a => goodWC p q a
  | .x => true
  | .cst _ => true
  | .root n a => (gkC p q (.root n a)).isSome
  | .exp a => (gkC p q (.exp a)).isSome
  | .log a => (gkC p q (.log a)).isSome
  | .atan a => (gkC p q (.atan a)).isSome

theorem goodWC_spec {p q : ℚ} : ∀ e : UE, goodWC p q e = true → Good (toC p q) ov0 e
  | .add a b, h => by
    simp only [goodWC, Bool.and_eq_true] at h
    exact ⟨goodWC_spec a h.1, goodWC_spec b h.2⟩
  | .mul a b, h => by
    simp only [goodWC, Bool.and_eq_true] at h
    exact ⟨goodWC_spec a h.1, goodWC_spec b h.2⟩
  | .neg a, h => by
    simp only [goodWC] at h
    exact goodWC_spec a h
  | .inv a, h => by
    simp only [goodWC] at h
    exact goodWC_spec a h
  | .x, _ => trivial
  | .cst _, _ => trivial
  | .root n a, h => by
    simp only [goodWC] at h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact (gkC_good p q _ r hr).1
  | .exp a, h => by
    simp only [goodWC] at h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact (gkC_good p q _ r hr).1
  | .log a, h => by
    simp only [goodWC] at h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact (gkC_good p q _ r hr).1
  | .atan a, h => by
    simp only [goodWC] at h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact (gkC_good p q _ r hr).1

/-- `goodWC` at a real point: `Good` at the rational `t`. -/
theorem goodWC_real {t : ℚ} {e : UE} (h : goodWC t 0 e = true) : Good (t : ℂ) ov0 e := by
  have := goodWC_spec e h
  rwa [toC_zero] at this

/-! ### The decision for the function typed, at `p + q i` -/

/-- **A decision on a checked reading is the decision for the function typed** (a290's
`read_real` at a point `z₀ = p + q i`, `p`, `q` rational): `a` the typed expression, `b` its
reading, `D` a decider proved `UOK`, `rdZ` between the input read through Euler's formulas and
`b`, both `Good` at `z₀`, no logarithm of a constant in `b`. -/
theorem read_cplx {D : UE → Option Bool} (hD : UOK D) {a : UET} {b : UE} {ans : Bool}
    {p q : ℚ} (h : D b = some ans) (hr : rdZ a.toUE b = true)
    (hga : Good (toC p q) ov0 a.toUE) (hgb : Good (toC p q) ov0 b)
    (hn : R290.noCLog b = true) :
    (ans = true ↔ HasElementaryIntegral (gR (toC p q) ov0 a.toUE)) ∧
      a.fv =ᶠ[𝓝 (toC p q)] fv ov0 b := by
  have hf : fv ov0 a.toUE =ᶠ[𝓝 (toC p q)] fv ov0 b :=
    Eventually.of_forall (rdZ_spec _ _ hr)
  refine ⟨(R290.uok_real_noCLog hD h _ _ hgb hn).trans (hei_germ_eq' hga hgb hf).symm, ?_⟩
  filter_upwards [hf] with z hz
  rw [← UET.fv_toUE a z, hz]

end Uni.C296
