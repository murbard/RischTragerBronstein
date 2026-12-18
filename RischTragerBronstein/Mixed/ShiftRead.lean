import RischTragerBronstein.Mixed.ReadField

/-!
# a158's reading of `exp(a x + c)` after a translation, proved (a168)

a158's route (`a158ExpShiftText` in `CLI/Parse.lean`) translates `x = y + σ` and reads each
`exp(k x + c)` of the input as `exp(k y)`, the constant `e^{c + kσ}` taken out
(`√(eˣ + e^{2−x})` at `x = y + 1` is `e^{1/2} √(e^y + e^{−y})`). Here the reading is an
expression of `UE` (`readS σ e`, the mirror of the CLI's `PE.a158ShiftRead`), its constant
`D` is computed by `degS σ e` (the equations of a158's `a158Deg`: the summands of a sum carry the
same constant, the arguments of logarithms and arctangents none), and:

* `fv_shiftRead`: `f(y + σ) = e^D g(y)` for the functions (`fv`, the canonical model with no
  placeholder), at every complex point: `exp(k(y + σ) + c) = e^{c + kσ} exp(k y)`, and
  `(e^d w)^{1/n} = e^{d/n} w^{1/n}` for the principal branch of the complex power (`e^d > 0`
  does not move the argument of `w`: `Complex.log_ofReal_mul`), so no condition on the branch;
* `ρM_shiftRead`: each node of the translated input is `e^{D'}` times the corresponding node of
  the reading as a germ (or a constant, `exp(c)` read as `1`);
* `hei_shiftRead`: the two differential fields of the functions are the same (`DS_eq_of_mem`),
  and the two germs differ by the nonzero constant `e^D`: one integral is elementary iff the
  other is (`hei_congr_DS`, `hei_const_mul_iff`); no condition `Good` is needed (a germ that is
  not meromorphic is `0` on both sides);
* **`hei_a158`**: with the translation (`hei_shiftX`, a162): `∫ f(x) dx` is elementary at `z₀`
  iff `∫ g(y) dy` is at `z₀ − σ`, `g` the function of `readS σ e`.

No axiom: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Set Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

namespace Uni

namespace RM

/-- An affine expression `c + k x` (`x`, rational constants, sums, products with a constant
factor, negations, inverses of constants): `(c, k)`. -/
def linU : UE → Option (ℚ × ℚ)
  | .x => some (0, 1)
  | .cst q => some (q, 0)
  | .add a b => (linU a).bind fun p ↦ (linU b).bind fun q ↦ some (p.1 + q.1, p.2 + q.2)
  | .mul a b => (linU a).bind fun p ↦ (linU b).bind fun q ↦
      if p.2 = 0 then some (p.1 * q.1, p.1 * q.2)
      else if q.2 = 0 then some (p.1 * q.1, p.2 * q.1) else none
  | .neg a => (linU a).bind fun p ↦ some (-p.1, -p.2)
  | .inv a => (linU a).bind fun p ↦ if p.2 = 0 then some (p.1⁻¹, 0) else none
  | _ => none

/-- The reading of `exp a`, `a = c + k x`: `exp(k x)` (`1` for `k = 0`, `exp x` for `k = 1`). -/
def expRead (a : UE) : UE :=
  match linU a with
  | some (_, k) => if k = 0 then .cst 1 else if k = 1 then .exp .x else .exp (.mul (.cst k) .x)
  | none => .exp a

/-- **a158's reading** (the mirror of `PE.a158ShiftRead`): `x ↦ x + σ`, each `exp(k x + c)`
read as `exp(k x)`. -/
def readS (σ : ℚ) : UE → UE
  | .x => if σ = 0 then .x else .add .x (.cst σ)
  | .cst q => .cst q
  | .add a b => .add (readS σ a) (readS σ b)
  | .mul a b => .mul (readS σ a) (readS σ b)
  | .neg a => .neg (readS σ a)
  | .inv a => .inv (readS σ a)
  | .root n a => .root n (readS σ a)
  | .exp a => expRead a
  | .log a => .log (readS σ a)
  | .atan a => .atan (readS σ a)

/-- **The constant `D` of the reading**: `f(y + σ) = e^D g(y)`; `none` unless the summands of
each sum carry the same constant and the arguments of the logarithms and arctangents none (the
equations of a158's `a158Deg`). -/
def degS (σ : ℚ) : UE → Option ℚ
  | .x => some 0
  | .cst _ => some 0
  | .add a b => (degS σ a).bind fun d ↦ (degS σ b).bind fun d' ↦
      if d = d' then some d else none
  | .mul a b => (degS σ a).bind fun d ↦ (degS σ b).bind fun d' ↦ some (d + d')
  | .neg a => degS σ a
  | .inv a => (degS σ a).bind fun d ↦ some (-d)
  | .root n a => if n = 0 then none else (degS σ a).bind fun d ↦ some (d / n)
  | .exp a => (linU a).bind fun p ↦ some (p.1 + p.2 * σ)
  | .log a => (degS σ a).bind fun d ↦ if d = 0 then some 0 else none
  | .atan a => (degS σ a).bind fun d ↦ if d = 0 then some 0 else none

noncomputable section

/-- The canonical model: no placeholder. -/
abbrev ov0 : UE → Option ℂ := fun _ ↦ none

lemma linU_spec : ∀ (a : UE) (c k : ℚ), linU a = some (c, k) →
    a.nodes = [] ∧ ∀ z : ℂ, fv ov0 a z = (c : ℂ) + (k : ℂ) * z
  | .x, c, k, h => by
    simp only [linU, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun z ↦ by simp [fv]⟩
  | .cst q, c, k, h => by
    simp only [linU, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun z ↦ by simp [fv]⟩
  | .add a b, c, k, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ha, fa⟩ := linU_spec a p.1 p.2 hp
    obtain ⟨hb, fb⟩ := linU_spec b q.1 q.2 hq
    refine ⟨by simp [UE.nodes, ha, hb], fun z ↦ ?_⟩
    simp only [fv, Pi.add_apply, fa, fb]; push_cast; ring
  | .mul a b, c, k, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ha, fa⟩ := linU_spec a p.1 p.2 hp
    obtain ⟨hb, fb⟩ := linU_spec b q.1 q.2 hq
    refine ⟨by simp [UE.nodes, ha, hb], fun z ↦ ?_⟩
    simp only [fv, Pi.mul_apply, fa, fb]
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h1]; push_cast; ring
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h2]; push_cast; ring
  | .neg a, c, k, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ha, fa⟩ := linU_spec a p.1 p.2 hp
    refine ⟨by simp [UE.nodes, ha], fun z ↦ ?_⟩
    simp only [fv, Pi.neg_apply, fa]; push_cast; ring
  | .inv a, c, k, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ha, fa⟩ := linU_spec a p.1 p.2 hp
    refine ⟨by simp [UE.nodes, ha], fun z ↦ ?_⟩
    simp only [fv, Pi.inv_apply, fa, h1]; push_cast; ring
  | .root _ _, _, _, h => by simp [linU] at h
  | .exp _, _, _, h => by simp [linU] at h
  | .log _, _, _, h => by simp [linU] at h
  | .atan _, _, _, h => by simp [linU] at h

/-- The translation of the functions (canonical model). -/
lemma fv_shiftX (σ : ℚ) : ∀ (e : UE) (z : ℂ), fv ov0 (shiftX σ e) z = fv ov0 e (z + σ)
  | .x, z => rfl
  | .cst q, z => rfl
  | .add a b, z => by simp only [shiftX, fv, Pi.add_apply, fv_shiftX σ a, fv_shiftX σ b]
  | .mul a b, z => by simp only [shiftX, fv, Pi.mul_apply, fv_shiftX σ a, fv_shiftX σ b]
  | .neg a, z => by simp only [shiftX, fv, Pi.neg_apply, fv_shiftX σ a]
  | .inv a, z => by simp only [shiftX, fv, Pi.inv_apply, fv_shiftX σ a]
  | .root n a, z => by simp only [shiftX, fv, fv_shiftX σ a]
  | .exp a, z => by simp only [shiftX, fv, Option.getD_none, fv_shiftX σ a]
  | .log a, z => by simp only [shiftX, fv, fv_shiftX σ a]
  | .atan a, z => by simp only [shiftX, fv, fv_shiftX σ a]

/-- `(e^d w)^s = e^{d s} w^s` for real `d` and `s ≠ 0`, the principal branch. -/
lemma cpow_exp_mul (d : ℝ) (w s : ℂ) (hs : s ≠ 0) :
    (Complex.exp d * w) ^ s = Complex.exp (d * s) * w ^ s := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, Complex.zero_cpow hs, mul_zero]
  · have hpos : 0 < Real.exp d := Real.exp_pos d
    rw [← Complex.ofReal_exp, Complex.cpow_def_of_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hw), Complex.cpow_def_of_ne_zero hw,
      Complex.log_ofReal_mul hpos hw, Real.log_exp, add_mul, Complex.exp_add]

/-- **The reading, for the functions**: `f(y + σ) = e^D g(y)` at every complex `y`. -/
theorem fv_shiftRead (σ : ℚ) : ∀ (e : UE) (D : ℚ), degS σ e = some D → ∀ z : ℂ,
    fv ov0 (shiftX σ e) z = Complex.exp (D : ℂ) * fv ov0 (readS σ e) z
  | .x, D, h, z => by
    simp only [degS, Option.some.injEq] at h
    subst h
    by_cases hσ : σ = 0
    · simp [shiftX, readS, fv, hσ]
    · simp [shiftX, readS, fv, hσ]
  | .cst q, D, h, z => by
    simp only [degS, Option.some.injEq] at h
    subst h
    simp [shiftX, readS, fv]
  | .add a b, D, h, z => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d', hd', h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with he
    simp only [Option.some.injEq] at h
    subst h; subst he
    simp only [shiftX, readS, fv, Pi.add_apply, fv_shiftRead σ a _ hd z,
      fv_shiftRead σ b _ hd' z]
    ring
  | .mul a b, D, h, z => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d', hd', h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    simp only [shiftX, readS, fv, Pi.mul_apply, fv_shiftRead σ a _ hd z,
      fv_shiftRead σ b _ hd' z]
    push_cast
    rw [Complex.exp_add]
    ring
  | .neg a, D, h, z => by
    simp only [shiftX, readS, fv, Pi.neg_apply, fv_shiftRead σ a _ h z]
    ring
  | .inv a, D, h, z => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    simp only [shiftX, readS, fv, Pi.inv_apply, fv_shiftRead σ a _ hd z]
    push_cast
    rw [Complex.exp_neg, mul_inv]
  | .root n a, D, h, z => by
    simp only [degS] at h
    split_ifs at h with hn
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    have hs : ((n : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
    simp only [shiftX, readS, fv, fv_shiftRead σ a _ hd z]
    have hd' : ((d : ℚ) : ℂ) = (((d : ℚ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hd', cpow_exp_mul _ _ _ hs]
    congr 2
    push_cast
    ring
  | .exp a, D, h, z => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨-, fa⟩ := linU_spec a p.1 p.2 hp
    simp only [shiftX, fv, Option.getD_none, fv_shiftX σ a, fa]
    simp only [readS, expRead, hp]
    split_ifs with h0 h1
    · simp only [fv, h0]; push_cast; ring_nf
    · simp only [fv, Option.getD_none, id, h1]; push_cast
      rw [← Complex.exp_add]; ring_nf
    · simp only [fv, Option.getD_none, Pi.mul_apply, id]; push_cast
      rw [← Complex.exp_add]; ring_nf
  | .log a, D, h, z => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with h0
    simp only [Option.some.injEq] at h
    subst h; subst h0
    simp only [shiftX, readS, fv, fv_shiftRead σ a _ hd z]
    simp
  | .atan a, D, h, z => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with h0
    simp only [Option.some.injEq] at h
    subst h; subst h0
    simp only [shiftX, readS, fv, fv_shiftRead σ a _ hd z]
    simp

/-! ### Germs -/

variable {z₀ : ℂ}

/-- A node function that is `c ≠ 0` times another: the same relation for the germs (`0` on both
sides when they are not meromorphic). -/
lemma ρM_scale {s t : UE} {c : ℂ} (hc : c ≠ 0) (h : ∀ z, fv ov0 s z = c * fv ov0 t z) :
    ρM z₀ ov0 s = algebraMap ℂ (Mer z₀) c * ρM z₀ ov0 t := by
  have hf : fv ov0 s = (fun _ ↦ c) * fv ov0 t := funext h
  by_cases ht : MeromorphicAt (fv ov0 t) z₀
  · have hs : MeromorphicAt (fv ov0 s) z₀ := by rw [hf]; exact (MeromorphicAt.const c z₀).mul ht
    rw [ρM_eq hs, ρM_eq ht, algebraMap_eq, mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z ↦ h z
  · have hs : ¬ MeromorphicAt (fv ov0 s) z₀ := by
      intro hs
      apply ht
      have : fv ov0 t = (fun _ ↦ c⁻¹) * fv ov0 s := by
        funext z; simp only [Pi.mul_apply, h z, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [this]; exact (MeromorphicAt.const _ z₀).mul hs
    unfold ρM
    simp only [hs, ht, dite_false, mul_zero]

/-- **The nodes, as germs**: `ρM (shiftX s) = e^D ρM (readS s)`. -/
lemma ρM_shiftRead {σ D : ℚ} {s : UE} (h : degS σ s = some D) :
    ρM z₀ ov0 (shiftX σ s) = algebraMap ℂ (Mer z₀) (Complex.exp D) * ρM z₀ ov0 (readS σ s) :=
  ρM_scale (Complex.exp_ne_zero _) (fv_shiftRead σ s D h)

lemma ρM_readShift {σ D : ℚ} {s : UE} (h : degS σ s = some D) :
    ρM z₀ ov0 (readS σ s) =
      algebraMap ℂ (Mer z₀) (Complex.exp (-(D : ℂ))) * ρM z₀ ov0 (shiftX σ s) :=
  ρM_scale (Complex.exp_ne_zero _) fun z ↦ by
    rw [fv_shiftRead σ s D h z, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]

lemma ρM_cst (q : ℚ) : ρM z₀ ov0 (.cst q) = (q : Mer z₀) := by
  rw [ρM_eq (MeromorphicAt.const _ z₀), ratCast_eq]
  rfl

/-- The value of the reading of an exponential is its germ. -/
lemma val_expRead (a : UE) :
    UE.val (xM z₀) (ρM z₀ ov0) (expRead a) = ρM z₀ ov0 (expRead a) := by
  unfold expRead
  split
  · split_ifs
    · rw [ρM_cst]; rfl
    · rfl
    · rfl
  · rfl

/-- **The values, as germs**: `val (shiftX e) = e^D val (readS e)`. -/
theorem val_shiftRead (σ : ℚ) : ∀ (e : UE) (D : ℚ), degS σ e = some D →
    UE.val (xM z₀) (ρM z₀ ov0) (shiftX σ e) =
      algebraMap ℂ (Mer z₀) (Complex.exp D) * UE.val (xM z₀) (ρM z₀ ov0) (readS σ e)
  | .x, D, h => by
    simp only [degS, Option.some.injEq] at h
    subst h
    by_cases hσ : σ = 0
    · subst hσ; simp [shiftX, readS, UE.val]
    · simp [shiftX, readS, UE.val, hσ]
  | .cst q, D, h => by
    simp only [degS, Option.some.injEq] at h
    subst h
    simp [shiftX, readS, UE.val]
  | .add a b, D, h => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d', hd', h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with he
    simp only [Option.some.injEq] at h
    subst h; subst he
    simp only [shiftX, readS, UE.val, val_shiftRead σ a _ hd, val_shiftRead σ b _ hd']
    ring
  | .mul a b, D, h => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d', hd', h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    simp only [shiftX, readS, UE.val, val_shiftRead σ a _ hd, val_shiftRead σ b _ hd']
    push_cast
    rw [Complex.exp_add, map_mul]
    ring
  | .neg a, D, h => by
    simp only [shiftX, readS, UE.val, val_shiftRead σ a _ h]
    ring
  | .inv a, D, h => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h
    subst h
    simp only [shiftX, readS, UE.val, val_shiftRead σ a _ hd]
    push_cast
    rw [Complex.exp_neg, map_inv₀, mul_inv]
  | .root n a, D, h => ρM_shiftRead (s := .root n a) h
  | .exp a, D, h => by
    have := ρM_shiftRead (z₀ := z₀) (s := .exp a) h
    simp only [readS] at this ⊢
    rw [val_expRead]
    exact this
  | .log a, D, h => ρM_shiftRead (s := .log a) h
  | .atan a, D, h => ρM_shiftRead (s := .atan a) h

/-! ### The nodes -/

lemma nodes_shiftX (σ : ℚ) : ∀ e : UE, (shiftX σ e).nodes = e.nodes.map (shiftX σ)
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by simp [shiftX, UE.nodes, nodes_shiftX σ a, nodes_shiftX σ b]
  | .mul a b => by simp [shiftX, UE.nodes, nodes_shiftX σ a, nodes_shiftX σ b]
  | .neg a => by simp [shiftX, UE.nodes, nodes_shiftX σ a]
  | .inv a => by simp [shiftX, UE.nodes, nodes_shiftX σ a]
  | .root n a => by simp [shiftX, UE.nodes, nodes_shiftX σ a]
  | .exp a => by simp [shiftX, UE.nodes, nodes_shiftX σ a]
  | .log a => by simp [shiftX, UE.nodes, nodes_shiftX σ a]
  | .atan a => by simp [shiftX, UE.nodes, nodes_shiftX σ a]

/-- The nodes of an expression with a reading have readings. -/
lemma degS_node (σ : ℚ) : ∀ (e : UE) (D : ℚ), degS σ e = some D →
    ∀ s ∈ e.nodes, ∃ D', degS σ s = some D'
  | .x, _, _, s, hs => by cases hs
  | .cst _, _, _, s, hs => by cases hs
  | .add a b, D, h, s, hs => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d', hd', -⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_append.mp hs with hs | hs
    · exact degS_node σ a d hd s hs
    · exact degS_node σ b d' hd' s hs
  | .mul a b, D, h, s, hs => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d', hd', -⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_append.mp hs with hs | hs
    · exact degS_node σ a d hd s hs
    · exact degS_node σ b d' hd' s hs
  | .neg a, D, h, s, hs => degS_node σ a D h s hs
  | .inv a, D, h, s, hs => by
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
    exact degS_node σ a d hd s hs
  | .root n a, D, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · simp only [degS] at h
      split_ifs at h
      obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
      exact degS_node σ a d hd s hs
    · rw [List.mem_singleton.mp hs]; exact ⟨D, h⟩
  | .exp a, D, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨p, hp, -⟩ := Option.bind_eq_some_iff.mp h
      rw [(linU_spec a p.1 p.2 hp).1] at hs
      cases hs
    · rw [List.mem_singleton.mp hs]; exact ⟨D, h⟩
  | .log a, D, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
      exact degS_node σ a d hd s hs
    · rw [List.mem_singleton.mp hs]; exact ⟨D, h⟩
  | .atan a, D, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
      exact degS_node σ a d hd s hs
    · rw [List.mem_singleton.mp hs]; exact ⟨D, h⟩

lemma expRead_node (a : UE) : expRead a ∈ (expRead a).nodes ∨ expRead a = .cst 1 := by
  unfold expRead
  split
  · split_ifs
    · exact Or.inr rfl
    · exact Or.inl (by simp [UE.nodes])
    · exact Or.inl (by simp [UE.nodes])
  · exact Or.inl (by simp [UE.nodes])

/-- The reading of a node is a node of the reading (or the constant `1`). -/
lemma readS_node (σ : ℚ) : ∀ (e : UE) (D : ℚ), degS σ e = some D →
    ∀ s ∈ e.nodes, readS σ s ∈ (readS σ e).nodes ∨ readS σ s = .cst 1
  | .x, _, _, s, hs => by cases hs
  | .cst _, _, _, s, hs => by cases hs
  | .add a b, D, h, s, hs => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d', hd', -⟩ := Option.bind_eq_some_iff.mp h
    simp only [readS, UE.nodes, List.mem_append]
    rcases List.mem_append.mp hs with hs | hs
    · rcases readS_node σ a d hd s hs with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rcases readS_node σ b d' hd' s hs with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | .mul a b, D, h, s, hs => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d', hd', -⟩ := Option.bind_eq_some_iff.mp h
    simp only [readS, UE.nodes, List.mem_append]
    rcases List.mem_append.mp hs with hs | hs
    · rcases readS_node σ a d hd s hs with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rcases readS_node σ b d' hd' s hs with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | .neg a, D, h, s, hs => readS_node σ a D h s hs
  | .inv a, D, h, s, hs => by
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
    exact readS_node σ a d hd s hs
  | .root n a, D, h, s, hs => by
    simp only [readS, UE.nodes, List.mem_append, List.mem_singleton]
    rcases List.mem_append.mp hs with hs | hs
    · simp only [degS] at h
      split_ifs at h
      obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
      rcases readS_node σ a d hd s hs with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rw [List.mem_singleton.mp hs]; exact Or.inl (Or.inr rfl)
  | .exp a, D, h, s, hs => by
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨p, hp, -⟩ := Option.bind_eq_some_iff.mp h
      rw [(linU_spec a p.1 p.2 hp).1] at hs
      cases hs
    · rw [List.mem_singleton.mp hs]; exact expRead_node a
  | .log a, D, h, s, hs => by
    simp only [readS, UE.nodes, List.mem_append, List.mem_singleton]
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
      rcases readS_node σ a d hd s hs with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rw [List.mem_singleton.mp hs]; exact Or.inl (Or.inr rfl)
  | .atan a, D, h, s, hs => by
    simp only [readS, UE.nodes, List.mem_append, List.mem_singleton]
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
      rcases readS_node σ a d hd s hs with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rw [List.mem_singleton.mp hs]; exact Or.inl (Or.inr rfl)

/-- Every node of the reading is the reading of a node. -/
lemma node_readS (σ : ℚ) : ∀ (e : UE) (D : ℚ), degS σ e = some D →
    ∀ u ∈ (readS σ e).nodes, ∃ s ∈ e.nodes, u = readS σ s
  | .x, _, _, u, hu => by
    by_cases hσ : σ = 0 <;> simp [readS, hσ, UE.nodes] at hu
  | .cst _, _, _, u, hu => by cases hu
  | .add a b, D, h, u, hu => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d', hd', -⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨s, hs, rfl⟩ := node_readS σ a d hd u hu
      exact ⟨s, List.mem_append_left _ hs, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := node_readS σ b d' hd' u hu
      exact ⟨s, List.mem_append_right _ hs, rfl⟩
  | .mul a b, D, h, u, hu => by
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d', hd', -⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨s, hs, rfl⟩ := node_readS σ a d hd u hu
      exact ⟨s, List.mem_append_left _ hs, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := node_readS σ b d' hd' u hu
      exact ⟨s, List.mem_append_right _ hs, rfl⟩
  | .neg a, D, h, u, hu => node_readS σ a D h u hu
  | .inv a, D, h, u, hu => by
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
    exact node_readS σ a d hd u hu
  | .root n a, D, h, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · simp only [degS] at h
      split_ifs at h
      obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s, hs, rfl⟩ := node_readS σ a d hd u hu
      exact ⟨s, List.mem_append_left _ hs, rfl⟩
    · rw [List.mem_singleton.mp hu]
      exact ⟨.root n a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  | .exp a, D, h, u, hu => by
    obtain ⟨p, hp, -⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨.exp a, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
    simp only [readS, expRead, hp] at hu ⊢
    split_ifs at hu ⊢ <;> simp [UE.nodes] at hu <;> exact hu
  | .log a, D, h, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s, hs, rfl⟩ := node_readS σ a d hd u hu
      exact ⟨s, List.mem_append_left _ hs, rfl⟩
    · rw [List.mem_singleton.mp hu]
      exact ⟨.log a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  | .atan a, D, h, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s, hs, rfl⟩ := node_readS σ a d hd u hu
      exact ⟨s, List.mem_append_left _ hs, rfl⟩
    · rw [List.mem_singleton.mp hu]
      exact ⟨.atan a, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

/-! ### The theorems -/

/-- **The reading keeps the field of the functions and the decision**: when `degS σ e = some D`,
`∫` of the function of `shiftX σ e` (the translated input) is elementary at `z₁` iff `∫` of the
function of the reading `readS σ e` is (the first is `e^D` times the second; every generator of
each field is a constant times a generator of the other). -/
theorem hei_shiftRead {σ D : ℚ} {e : UE} (h : degS σ e = some D) (z₁ : ℂ) :
    HasElementaryIntegral (gR z₁ ov0 (shiftX σ e)) ↔
      HasElementaryIntegral (gR z₁ ov0 (readS σ e)) := by
  have h₁ : ∀ t ∈ T z₁ ov0 (shiftX σ e), t ∈ DS (T z₁ ov0 (readS σ e)) := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨s', hs', rfl⟩
    · exact subset_DS _ (Set.mem_insert _ _)
    · rw [Set.mem_ofPred_eq, nodes_shiftX, List.mem_map] at hs'
      obtain ⟨s, hs, rfl⟩ := hs'
      obtain ⟨Ds, hDs⟩ := degS_node σ e D h s hs
      rw [ρM_shiftRead hDs]
      refine (DS (T z₁ ov0 (readS σ e))).mul_mem
        ((DS (T z₁ ov0 (readS σ e))).algebraMap_mem _) ?_
      rcases readS_node σ e D h s hs with hn | hc
      · exact subset_DS _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hn))
      · rw [hc, ρM_cst, Rat.cast_one]
        exact (DS (T z₁ ov0 (readS σ e))).one_mem
  have h₂ : ∀ t ∈ T z₁ ov0 (readS σ e), t ∈ DS (T z₁ ov0 (shiftX σ e)) := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨u, hu, rfl⟩
    · exact subset_DS _ (Set.mem_insert _ _)
    · obtain ⟨s, hs, rfl⟩ := node_readS σ e D h u hu
      obtain ⟨Ds, hDs⟩ := degS_node σ e D h s hs
      rw [ρM_readShift hDs]
      refine (DS (T z₁ ov0 (shiftX σ e))).mul_mem
        ((DS (T z₁ ov0 (shiftX σ e))).algebraMap_mem _) ?_
      refine subset_DS _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ ?_))
      rw [Set.mem_ofPred_eq, nodes_shiftX]
      exact List.mem_map_of_mem hs
  have hDS := DS_eq_of_mem h₁ h₂
  have hc0 : algebraMap ℂ (RF z₁ ov0 (readS σ e)) (Complex.exp D) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (Complex.exp_ne_zero _)
  have hcd : (algebraMap ℂ (RF z₁ ov0 (readS σ e)) (Complex.exp D))′ = 0 := by
    apply Subtype.ext; rw [DF_deriv]; exact deriv_algebraMap _
  rw [← hei_const_mul_iff hc0 hcd (gR z₁ ov0 (readS σ e))]
  apply hei_congr_DS hDS
  change (gR z₁ ov0 (shiftX σ e) : Mer z₁) =
    algebraMap ℂ (Mer z₁) (Complex.exp D) * (gR z₁ ov0 (readS σ e) : Mer z₁)
  rw [gR, val_R_coe _ _ (fun _ h ↦ h), gR, val_R_coe _ _ (fun _ h ↦ h)]
  exact val_shiftRead σ e D h

/-- **a158's reading, proved** (with the translation `hei_shiftX`, a162): when
`degS σ e = some D`, `∫ f(x) dx` is elementary at `z₀` iff `∫ g(y) dy` is at `z₀ − σ`, where `f`
is the function of `e` and `g` that of `readS σ e` (`f(y + σ) = e^D g(y)`, `fv_shiftRead`). -/
theorem hei_a158 {σ D : ℚ} {e : UE} (h : degS σ e = some D) (z₀ : ℂ) :
    HasElementaryIntegral (gR z₀ ov0 e) ↔
      HasElementaryIntegral (gR (z₀ - σ) ov0 (readS σ e)) :=
  (hei_shiftX σ z₀ (fun _ ↦ rfl) e).symm.trans (hei_shiftRead h (z₀ - σ))

/-- **With a correct decider**: `D (readS σ e)` is the truth about `∫ f(x) dx` at `z₀` for the
function `f` of `e`, when the conditions `Good` hold at `z₀ − σ` for the reading. -/
theorem uok_a158_real {Dc : UE → Option Bool} (hD : UOK Dc) {σ D : ℚ} {e : UE} {ans : Bool}
    (h : degS σ e = some D) (hd : Dc (readS σ e) = some ans) (z₀ : ℂ)
    (hg : Good (z₀ - σ) ov0 (readS σ e)) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov0 e) :=
  (uok_real hD hd (z₀ - σ) _ hg).trans (hei_a158 h z₀).symm

end

end RM

end Uni
