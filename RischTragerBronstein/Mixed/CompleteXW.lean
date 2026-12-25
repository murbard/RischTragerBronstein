import RischTragerBronstein.Mixed.CompleteX
import RischTragerBronstein.Mixed.Where202
import RischTragerBronstein.Mixed.ExpCurve215

/-!
# (a235) The total decision on `where` curves read in the variable `y`

The census of the total decision (`notes/totality-census.md`) attributes to the route `uDecideS`
183 vectors outside every class. The largest family among them (88 vectors) is not a certificate
search at all: a `where` curve `Q(y) = log x` or `A(y) + eˣ B(y) = 0` is *read in the variable
`u = y`* by the tool (a202, a197, a215), and the reading — an expression in `u`, `exp(Q(u))` or
`log(N(u)/M(u))` — is decided by `uDecide` on its class. The readings have their theorems
(`Uni.LS202.lsDecideD_spec`, `Uni.EC215.ecrSpec`), for every correct decider; what was missing is
the statement that *an answer exists*. This file gives it, with the total decider `decU2` of
`Mixed/CompleteX.lean` on the reading:

* **`CW.clsLog Q e`** / `CW.decLog`: the curve `log x = Q(y)`, the integrand `e` an expression in
  `x`, `y` and `log x` (`EE`, value `LS202.evL`); the class is "the reading `LS202.lsRead Q e`
  exists and is in `clsU2`". `decLog_total`, `decLog_spec`.
* **`CW.clsExp pn pm e`** / `CW.decExp`: the curve `N(y) = eˣ M(y)` (`pn`, `pm` the coefficient
  lists of `N`, `M ∈ ℚ[y]`), the integrand `e` an expression in `x`, `y` and the exponentials
  `exp(j x)`, `j` an integer (`EE`, value `CW.evX`: `exp(j x)` has the value `tʲ`, `t = eˣ`). The
  reading is defined here on the tree (`CW.rdE`: `x ↦ log(N(u)/M(u))`, `exp(j x) ↦ (N(u)/M(u))ʲ`,
  `y ↦ u`), with its value (`CW.rdE_val`), so the theorem is about the integrand as given, not
  about a tree produced by the command line. The class is "the reading exists, the checks
  `EC215.ecrOK` of `ecrSpec` pass on it with the Bézout coefficients of `CW.bez` (computed, then
  checked), and the read integrand times `W/(N M)` is in `clsU2`". `decExp_total`, `decExp_spec`.

Both classes are checks on the input: the reading is a substitution on the tree, and `clsU2` is
the class of `Mixed/CompleteX.lean`. No decider runs in the class.

Not covered: integrands with further nodes on these curves (`EC215.ecrSpecN`), curves
`N(y) = x M(y)` (`EC215.xrSpecN`): their theorems speak of a read tree with a realization of its
nodes, and a reading with its value from the integrand as given is not defined for them.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Uni

open UE Curves Curves.LT Curves.MT Curves.MT.Front Sup CPoly Biquad

open CX

namespace CW

/-! ### A curve `log x = Q(y)` -/

/-- **The class of the curve `log x = Q(y)`**: the reading in `u = y` exists (the integrand is an
expression in `x`, `y`, `log x`) and is in the class `clsU2` of the total decider. -/
def clsLog (Q : CPoly ℚ) (e : EE) : Bool :=
  match LS202.lsRead Q e with
  | some u => clsU2 u
  | none => false

/-- The total decider on the reading. -/
def decLog (Q : CPoly ℚ) (e : EE) : Option Bool := LS202.lsDecideD decU2 Q e

/-- **An answer exists on the class.** -/
theorem decLog_total (Q : CPoly ℚ) (e : EE) (h : clsLog Q e = true) :
    (decLog Q e).isSome = true := by
  unfold clsLog at h
  unfold decLog LS202.lsDecideD
  rcases hu : LS202.lsRead Q e with _ | u
  · rw [hu] at h; cases h
  · rw [hu] at h
    rw [Option.bind_some]
    exact decU2_total u h

/-- `decU2` in the shape `UCorrect` (universe `0`). -/
lemma decU2_ucorrect : UCorrect.{0} decU2 :=
  fun e ans h Kc E _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    decU2_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- **Every answer is the decision on the curve**: in every differential field `E` generated over
its constants `Kc` by `x` (`x′ = 1`), a logarithm `t` of `x` (`x t′ = 1`) and `y` with
`Q(y) = t`. -/
theorem decLog_spec (Q : CPoly ℚ) (e : EE) (ans : Bool) (h : decLog Q e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x y t : E) (hx : x′ = 1) (ht : x * t′ = 1) (hy : P y Q = t)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, t} : Set E)) :
    ans = true ↔ HasElementaryIntegral (LS202.evL x y t e) :=
  LS202.lsDecideD_spec decU2 decU2_ucorrect Q e ans h hC hconst x y t hx ht hy hgen

/-! ### A curve `N(y) = eˣ M(y)` -/

/-- `j` when the expression is `j x`, `j` an integer: `x`, `q x`, `x q`, `−a`. -/
def expK : EE → Option ℤ
  | .x => some 1
  | .neg a => (expK a).map fun j ↦ -j
  | .mul a b =>
    match a, b with
    | .cst q, .x => if q.den = 1 then some q.num else none
    | .x, .cst q => if q.den = 1 then some q.num else none
    | _, _ => none
  | _ => none

/-- `Tⁿ` as a product. -/
def powN (T : UE) : ℕ → UE
  | 0 => .cst 1
  | n + 1 => .mul (powN T n) T

/-- `Tʲ`, `j` an integer (an inverse for `j < 0`). -/
def powZ (T : UE) : ℤ → UE
  | .ofNat n => powN T n
  | .negSucc n => .inv (powN T (n + 1))

/-- **The value of an integrand in `x`, `y` and the exponentials `exp(j x)`**: `exp(j x)` has the
value `tʲ`; other exponentials and every logarithm the value `0` (the reading refuses them). -/
noncomputable def evX {M : Type*} [Field M] (x y t : M) : EE → M
  | .x => x
  | .y => y
  | .cst c => (c : M)
  | .add a b => evX x y t a + evX x y t b
  | .mul a b => evX x y t a * evX x y t b
  | .neg a => -evX x y t a
  | .inv a => (evX x y t a)⁻¹
  | .exp a =>
    match expK a with
    | some j => t ^ j
    | none => 0
  | .log _ => 0

/-- **The reading of the integrand**: `x ↦ L`, `exp(j x) ↦ Tʲ`, `y ↦ u` (the variable). -/
def rdE (L T : UE) : EE → Option UE
  | .x => some L
  | .y => some .x
  | .cst c => some (.cst c)
  | .add a b => (rdE L T a).bind fun a' ↦ (rdE L T b).map fun b' ↦ .add a' b'
  | .mul a b => (rdE L T a).bind fun a' ↦ (rdE L T b).map fun b' ↦ .mul a' b'
  | .neg a => (rdE L T a).map .neg
  | .inv a => (rdE L T a).map .inv
  | .exp a => (expK a).map (powZ T)
  | .log _ => none

section Val

variable {E : Type*} [Field E] [CharZero E]

lemma val_powN (y : E) (ρ : UE → E) (T : UE) : ∀ n : ℕ, UE.val y ρ (powN T n) = UE.val y ρ T ^ n
  | 0 => by simp [powN, UE.val]
  | n + 1 => by
    have := val_powN y ρ T n
    simp only [powN, UE.val, this, pow_succ]

lemma val_powZ (y : E) (ρ : UE → E) (T : UE) : ∀ j : ℤ, UE.val y ρ (powZ T j) = UE.val y ρ T ^ j
  | .ofNat n => by
    change UE.val y ρ (powN T n) = UE.val y ρ T ^ ((n : ℕ) : ℤ)
    rw [val_powN, zpow_natCast]
  | .negSucc n => by
    change (UE.val y ρ (powN T (n + 1)))⁻¹ = UE.val y ρ T ^ Int.negSucc n
    rw [val_powN, zpow_negSucc]

/-- The value of the reading: that of the integrand at `(x, y, t)`, when `L` has the value `x`
and `T` the value `t`. -/
lemma rdE_val (x y t : E) (ρ : UE → E) (L T : UE) (hL : UE.val y ρ L = x)
    (hT : UE.val y ρ T = t) :
    ∀ (e : EE) (u : UE), rdE L T e = some u → UE.val y ρ u = evX x y t e
  | .x, u, h => by
    obtain rfl := Option.some.inj h
    simp only [evX, hL]
  | .y, u, h => by
    obtain rfl := Option.some.inj h
    simp only [UE.val, evX]
  | .cst _, u, h => by
    obtain rfl := Option.some.inj h
    simp only [UE.val, evX]
  | .add a b, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, evX, rdE_val x y t ρ L T hL hT a a' ha, rdE_val x y t ρ L T hL hT b b' hb]
  | .mul a b, u, h => by
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, evX, rdE_val x y t ρ L T hL hT a a' ha, rdE_val x y t ρ L T hL hT b b' hb]
  | .neg a, u, h => by
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, evX, rdE_val x y t ρ L T hL hT a a' ha]
  | .inv a, u, h => by
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, evX, rdE_val x y t ρ L T hL hT a a' ha]
  | .exp a, u, h => by
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [evX, hj, val_powZ, hT]
  | .log _, u, h => by cases h

end Val

/-- `N(u)/M(u)` as an expression: the argument of the logarithm that stands for `x`, and the
value of `eˣ`. -/
def aOf (pn pm : CPoly ℚ) : UE := .mul (HP.cUE pn) (.inv (HP.cUE pm))

/-- The Bézout coefficients `(α, β)` of `α N + β M = 1`, from Euclid's algorithm (not verified:
`EC215.ecrOK` checks the identity). -/
def bez (pn pm : CPoly ℚ) : CPoly ℚ × CPoly ℚ :=
  let r := CPoly.egcd pn pm
  let c0 := (CPoly.trim r.1).headD 0
  (CPoly.smul (1 / c0) r.2.1, CPoly.smul (1 / c0) r.2.2)

/-- The read integrand times `dx/du = W/(N M)`. -/
def expTree (pn pm : CPoly ℚ) (g : UE) : UE :=
  .mul g (.mul (HP.cUE (EC215.wronsk pn pm)) (.inv (HP.cUE (CPoly.mul pn pm))))

/-- **The class of the curve `N(y) = eˣ M(y)`**: the reading in `u = y` exists (the integrand is
an expression in `x`, `y` and the `exp(j x)`), the checks of `EC215.ecrSpec` pass (`N`, `M`
coprime by the certificate of `bez`; the only node of the read tree is `log(N/M)`), and the read
integrand times `W/(N M)` is in the class `clsU2` of the total decider. -/
def clsExp (pn pm : CPoly ℚ) (e : EE) : Bool :=
  match rdE (.log (aOf pn pm)) (aOf pn pm) e with
  | some g =>
    EC215.ecrOK pn pm (bez pn pm).1 (bez pn pm).2 1 (aOf pn pm) (expTree pn pm g) &&
      clsU2 (expTree pn pm g)
  | none => false

/-- The total decider on the reading (after the checks of the reading). -/
def decExp (pn pm : CPoly ℚ) (e : EE) : Option Bool :=
  match rdE (.log (aOf pn pm)) (aOf pn pm) e with
  | some g =>
    if EC215.ecrOK pn pm (bez pn pm).1 (bez pn pm).2 1 (aOf pn pm) (expTree pn pm g) = true then
      decU2 (expTree pn pm g)
    else none
  | none => none

/-- **An answer exists on the class.** -/
theorem decExp_total (pn pm : CPoly ℚ) (e : EE) (h : clsExp pn pm e = true) :
    (decExp pn pm e).isSome = true := by
  unfold clsExp at h
  unfold decExp
  rcases hg : rdE (.log (aOf pn pm)) (aOf pn pm) e with _ | g
  · rw [hg] at h; cases h
  · rw [hg] at h
    simp only [Bool.and_eq_true] at h
    simp only [if_pos h.1]
    exact decU2_total _ h.2

/-- **Every answer is the decision on the curve**: in every differential field `E` generated over
its constants `Kc` by `x` (`x′ = 1`), `t = eˣ` (`t′ = t`, `t ≠ 0`) and a root `y` of
`N(y) = t M(y)`, for the integrand `e` with `exp(j x)` read as `tʲ`. -/
theorem decExp_spec (pn pm : CPoly ℚ) (e : EE) (ans : Bool) (h : decExp pn pm e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x t y : E) (hx : x′ = 1) (ht : t′ = t) (ht0 : t ≠ 0) (hy : P y pn = t * P y pm)
    (hG : ∀ z : E, z ∈ adjoin Kc ({x, t, y} : Set E)) :
    ans = true ↔ HasElementaryIntegral (evX x y t e) := by
  unfold decExp at h
  rcases hg : rdE (.log (aOf pn pm)) (aOf pn pm) e with _ | g
  · rw [hg] at h; cases h
  rw [hg] at h
  dsimp only at h
  split_ifs at h with hok
  have key := EC215.ecrSpec decU2_ok pn pm (bez pn pm).1 (bez pn pm).2 1 (aOf pn pm) g
    (HP.cUE (EC215.wronsk pn pm)) (HP.cUE (CPoly.mul pn pm)) ans hok h Kc E hC hconst x t y hx
    ht ht0 hy hG
  rw [key]
  -- `M(y) ≠ 0`, by the Bézout identity
  have hbz : isZero (CPoly.sub (CPoly.add (CPoly.mul (bez pn pm).1 pn)
      (CPoly.mul (bez pn pm).2 pm)) [1]) = true := by
    have hok' := hok
    simp only [EC215.ecrOK, Bool.and_eq_true] at hok'
    exact hok'.1.1.2
  have hbez : P y (bez pn pm).1 * P y pn + P y (bez pn pm).2 * P y pm = 1 := by
    rw [← P_mul, ← P_mul, ← P_add, EC197.P_eq_of_isZero_sub y hbz, P_one]
  have hpm0 : P y pm ≠ 0 := by
    intro h0
    have hn : P y pn = 0 := by rw [hy, h0, mul_zero]
    rw [hn, h0] at hbez
    simp at hbez
  have hT : UE.val y (fun _ ↦ x) (aOf pn pm) = t := by
    simp only [aOf, UE.val, HP.val_cUE]
    rw [hy, mul_inv_cancel_right₀ hpm0]
  have hval := rdE_val x y t (fun _ ↦ x) (.log (aOf pn pm)) (aOf pn pm) rfl hT e g hg
  rw [hval]

end CW

end Uni
