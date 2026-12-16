import RischTragerBronstein.Mixed.MTCanon
import RischTragerBronstein.Mixed.FrontIntegrate
import RischTragerBronstein.Mixed.FrontFastW
import RischTragerBronstein.Mixed.FirstSome

/-!
# A total integrator for certified towers over the line

For an expression `e` in `x`, `exp`, `log` over the line `y = −c₀(x)` whose tower passes the
decidable check `frontOK` (the curve has the accepted shape, the tower is certified independent by
`certC`, and `e` compiles), the search over the bound `N` of `frontIntegrate` **terminates**
(`front_terminates`): a realization of the tower exists (`MTower.exists_line`), and in it
`front_decided` gives a bound from which the front end answers.

`integrateT e h` is therefore a total function, with no bound argument:

* `integrateT e h = none`: `∫ e` is not elementary, in every realization of the tower
  (`integrateT_none`);
* `integrateT e h = some w`: `w` is a valid antiderivative witness, in every realization
  (`integrateT_some`).

`integrateLine e` packages the check: `none` means exactly that `e` is outside the certified class
(`frontOK e = false`), never that a search bound was too small.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

variable (c0 : CPoly ℚ)

/-- The line `y = −c₀(x)`. -/
abbrev lineC : BPoly ℚ := [c0, [1]]

lemma toB_lineC : toB (lineC c0) = X + C (toPoly c0) := by
  have h1 : toPoly ([1] : CPoly ℚ) = 1 := by simp [toPoly_cons]
  simp only [lineC, toB_cons, toB_nil, mul_zero, add_zero, h1, map_one, mul_one]
  rw [add_comm]

lemma lineC_monic : (toB (lineC c0)).Monic := by rw [toB_lineC]; exact monic_X_add_C _

lemma lineC_deg : (toB (lineC c0)).natDegree = cvN (lineC c0) := by
  rw [toB_lineC, natDegree_X_add_C]; rfl

/-- **The decidable side conditions**: accepted curve shape, certified tower, `e` compiles. -/
def frontOK (e : EE) : Bool :=
  curveShape (lineC c0) &&
    certC (lineC c0) (ksOf (lineC c0) e) (lvOf (lineC c0) e) e.nodesOf.length &&
    (comp (lineC c0) e.nodesOf (ksOf (lineC c0) e) e.nodesOf.length e).isSome

/-- **Termination**: for an expression passing `frontOK`, the front end answers at some bound. -/
theorem front_terminates (e : EE) (h : frontOK c0 e = true) :
    ∃ N, (frontIntegrate (lineC c0) e N).isSome = true := by
  simp only [frontOK, Bool.and_eq_true] at h
  obtain ⟨⟨hsh, hc⟩, hq⟩ := h
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨Cc, L, _, _, _, _, _, _, _, _, T, hn, hgen⟩ :=
    MTower.exists_line c0 (ksOf (lineC c0) e) e.nodesOf.length
  obtain ⟨N₀, hN⟩ := front_decided (lineC c0) (lineC_monic c0) (lineC_deg c0) hsh e hc hq T hn
    (fun z ↦ hn ▸ hgen z)
  obtain ⟨b, hb, -⟩ := hN N₀ le_rfl
  refine ⟨N₀, ?_⟩
  have := frontIntegrate_isSome (lineC c0) e N₀
  rw [hb] at this
  cases hI : frontIntegrate (lineC c0) e N₀ with
  | none => rw [hI] at this; cases this
  | some o => rfl

/-- **The total integrator** on the certified class: `none` = not elementary, `some w` = an
antiderivative witness. -/
def integrateT (e : EE) (h : frontOK c0 e = true) : Option (ADW e.nodesOf.length) :=
  (frontIntegrate (lineC c0) e (Nat.find (front_terminates c0 e h))).get
    (Nat.find_spec (front_terminates c0 e h))

/-- `integrateT` by a single pass over the bounds. -/
def integrateTOne (e : EE) (h : frontOK c0 e = true) : Option (ADW e.nodesOf.length) :=
  firstSome (frontIntegrate (lineC c0) e) (front_terminates c0 e h)

@[csimp] theorem integrateT_eq_one : @integrateT = @integrateTOne := by
  funext c0 e h
  exact (firstSome_eq _ _).symm

lemma integrateT_eq (e : EE) (h : frontOK c0 e = true) :
    frontIntegrate (lineC c0) e (Nat.find (front_terminates c0 e h)) =
      some (integrateT c0 e h) := by
  unfold integrateT
  rw [Option.some_get]

universe u

variable {c0}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`some w` is an antiderivative**: in every realization of the tower of `e` generating its
field, the compiled integrand has the value of `e` and `w` is a valid witness for it. -/
theorem integrateT_some (e : EE) (h : frontOK c0 e = true) (w : ADW e.nodesOf.length)
    (hw : integrateT c0 e h = some w)
    (T : MTower (lineC c0) (ksOf (lineC c0) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ∃ q, T.ev e.nodesOf.length q = evE (lineC c0) T e.nodesOf e ∧
      T.ValidW e.nodesOf.length q w := by
  have he := integrateT_eq c0 e h
  rw [hw] at he
  exact frontIntegrate_valid (lineC c0) (lineC_monic c0) (lineC_deg c0) e _ w he T hn hgen

/-- **`none` means not elementary**, in every realization of the tower of `e` generating its
field. -/
theorem integrateT_none (e : EE) (h : frontOK c0 e = true)
    (hw : integrateT c0 e h = none)
    (T : MTower (lineC c0) (ksOf (lineC c0) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ¬HasElementaryIntegral (evE (lineC c0) T e.nodesOf e) := by
  have he := integrateT_eq c0 e h
  rw [hw] at he
  have hd : frontDecide (lineC c0) e (Nat.find (front_terminates c0 e h)) = some false := by
    rw [← frontIntegrate_isSome, he]; rfl
  intro hE
  have := (front_sound (lineC c0) (lineC_monic c0) (lineC_deg c0) e _ false hd T hn hgen).mp hE
  cases this

/-- **`some w` means elementary.** -/
theorem integrateT_elementary (e : EE) (h : frontOK c0 e = true) (w : ADW e.nodesOf.length)
    (hw : integrateT c0 e h = some w)
    (T : MTower (lineC c0) (ksOf (lineC c0) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    HasElementaryIntegral (evE (lineC c0) T e.nodesOf e) := by
  have he := integrateT_eq c0 e h
  rw [hw] at he
  have hd : frontDecide (lineC c0) e (Nat.find (front_terminates c0 e h)) = some true := by
    rw [← frontIntegrate_isSome, he]; rfl
  exact (front_sound (lineC c0) (lineC_monic c0) (lineC_deg c0) e _ true hd T hn hgen).mpr rfl

variable (c0)

/-- **The integrator on all expressions**: `none` exactly when `e` is outside the certified class
(`frontOK e = false`); otherwise the answer of `integrateT`. -/
def integrateLine (e : EE) : Option (Option (ADW e.nodesOf.length)) :=
  if h : frontOK c0 e = true then some (integrateT c0 e h) else none

theorem integrateLine_isSome (e : EE) : (integrateLine c0 e).isSome = frontOK c0 e := by
  unfold integrateLine
  split_ifs with h
  · rw [h]; rfl
  · rw [Bool.not_eq_true] at h; rw [h]; rfl

/-! ### The fast variant terminates too

`frontIntegrateF` (rational functions of `x` at the base integrated directly, not through the
general-curve decision) answers whenever `frontIntegrate` does, hence terminates on the same
class; `integrateTF` is the total integrator built on it, with the same two theorems. -/

/-- `elMWF` answers whenever `elMW` does. -/
lemma elMWF_isSome_of_elMW (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (lv : (m : ℕ) → LC m) :
    ∀ (m : ℕ) (q : LC m) (N : ℕ), (elMW Fc ks lv m q N).isSome = true →
      (elMWF Fc ks lv m q N).isSome = true := by
  intro m
  induction m with
  | zero =>
    intro q N h
    unfold elMWF
    by_cases hl : isLine Fc = true
    · rw [if_pos hl]; rfl
    · rw [if_neg hl]
      rw [elMW] at h
      exact h
  | succ m ih =>
    intro q N h
    rw [elMW_succ] at h
    rw [elMWF]
    rcases hs : stepMW Fc ks lv m q with r0 | ⟨c, lw⟩
    · rw [hs] at h; exact h
    · rw [hs] at h
      dsimp only at h ⊢
      rw [Option.isSome_map] at h ⊢
      exact ih c N h

/-- `frontIntegrateF` answers whenever `frontIntegrate` does, on a line (where `elMWFR`, which
it runs, always answers: `elMWFR_isSome_line`). -/
lemma frontIntegrateF_isSome_of (Fc : BPoly ℚ) (hl : isLine Fc = true) (e : EE) (N : ℕ)
    (h : (frontIntegrate Fc e N).isSome = true) : (frontIntegrateF Fc e N).isSome = true := by
  unfold frontIntegrate at h
  rw [frontIntegrateF_eq]
  by_cases hcs : (curveShape Fc && certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length) = true
  · rw [if_pos hcs] at h ⊢
    rcases hq : comp Fc e.nodesOf (ksOf Fc e) e.nodesOf.length e with _ | q
    · simp only [hq, Option.bind_none] at h; cases h
    · simp only [Option.bind_some]
      by_cases hcR : certC Fc (redKinds Fc (ksOf Fc e)) (lvOf Fc e) e.nodesOf.length = true
      · rw [if_pos hcR]; exact elMWFR_isSome_line hl _ _ N
      · rw [if_neg hcR]; exact elMWFR_isSome_line hl _ _ N
  · rw [if_neg hcs] at h; cases h

lemma isLine_lineC : isLine (lineC c0) = true := by
  simp [isLine, lineC]

/-- **Termination of the fast front end.** -/
theorem frontF_terminates (e : EE) (h : frontOK c0 e = true) :
    ∃ N, (frontIntegrateF (lineC c0) e N).isSome = true := by
  obtain ⟨N, hN⟩ := front_terminates c0 e h
  exact ⟨N, frontIntegrateF_isSome_of _ (isLine_lineC c0) e N hN⟩

/-- The bound at which the fast front end first answers. -/
def boundTF (e : EE) (h : frontOK c0 e = true) : ℕ := Nat.find (frontF_terminates c0 e h)

lemma boundTF_spec (e : EE) (h : frontOK c0 e = true) :
    (frontIntegrateF (lineC c0) e (boundTF c0 e h)).isSome = true :=
  Nat.find_spec (frontF_terminates c0 e h)

/-- **The total integrator, fast over the line**: `none` = not elementary, `some w` = an
antiderivative witness. -/
def integrateTF (e : EE) (h : frontOK c0 e = true) : Option (ADW e.nodesOf.length) :=
  (frontIntegrateF (lineC c0) e (boundTF c0 e h)).get (boundTF_spec c0 e h)

/-- `integrateTF` by a single pass over the bounds. -/
def integrateTFOne (e : EE) (h : frontOK c0 e = true) : Option (ADW e.nodesOf.length) :=
  firstSome (frontIntegrateF (lineC c0) e) (frontF_terminates c0 e h)

@[csimp] theorem integrateTF_eq_one : @integrateTF = @integrateTFOne := by
  funext c0 e h
  exact (firstSome_eq _ _).symm

lemma integrateTF_eq (e : EE) (h : frontOK c0 e = true) :
    frontIntegrateF (lineC c0) e (boundTF c0 e h) = some (integrateTF c0 e h) :=
  (Option.some_get (boundTF_spec c0 e h)).symm

variable {c0}

/-- **`some w` is an antiderivative**, in every realization of the tower of `e`. -/
theorem integrateTF_some (e : EE) (h : frontOK c0 e = true) (w : ADW e.nodesOf.length)
    (hw : integrateTF c0 e h = some w)
    (T : MTower (lineC c0) (ksOf (lineC c0) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ∃ q, T.ev e.nodesOf.length q = evE (lineC c0) T e.nodesOf e ∧
      T.ValidW e.nodesOf.length q w := by
  have he := integrateTF_eq c0 e h
  rw [hw] at he
  exact frontIntegrateF_valid (lineC_monic c0) (lineC_deg c0) e _ w he T hn hgen

/-- **`none` means not elementary**, in every realization of the tower of `e`. -/
theorem integrateTF_none (e : EE) (h : frontOK c0 e = true)
    (hw : integrateTF c0 e h = none)
    (T : MTower (lineC c0) (ksOf (lineC c0) e) Cc L) (hn : T.n = e.nodesOf.length)
    (hgen : ∀ z : L, z ∈ T.F e.nodesOf.length) :
    ¬HasElementaryIntegral (evE (lineC c0) T e.nodesOf e) := by
  have he := integrateTF_eq c0 e h
  rw [hw] at he
  exact frontIntegrateF_none (lineC_monic c0) (lineC_deg c0) e _ he T hn hgen

end Curves.MT.Front
