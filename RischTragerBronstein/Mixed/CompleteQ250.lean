import RischTragerBronstein.Mixed.CompleteXY
import RischTragerBronstein.Mixed.UnifiedNestQ
import RischTragerBronstein.Mixed.UnifiedConKScale
import RischTragerBronstein.Mixed.UnifiedMobRad

/-!
# (a250) The class of `nqDecide`: a root of `ℓ₀ + ℓ₁x + c√q` over a conic, read in its value

`nqDecide D` (`Mixed/UnifiedNestQ.lean`) reads an expression whose nodes are `y = √q`
(`q` quadratic) and `w = ⁿ√(ℓ₀ + ℓ₁x + c y)` in the variable `w` — the field is `ℚ(w, s)`,
`s² = Δ(w)`, or `ℚ(w)` when `ℓ₁² = c² a₂` — and hands the expression read to `D`. It is a
*reading*, not a search: its checks do not depend on `D`, and it answers wherever `D` does on the
expression read (`mono_nqDecide`). So `CX.clsOf nqDecide C` is a class for every class `C` of a
total decider: `nqDecide_total`. With `decW` (`Mixed/CompleteXY.lean`): `clsNQ`, `decNQ_total`,
`decNQ_ok`.

The same for `akzDecide` (`Mixed/UnifiedConKScale.lean`: one radical `root k (c xⁿ + b)` beside
algebraic constants, read after a rescaling): `mono_akzDecide`, `clsAKZ`, `decAKZ_total`,
`decAKZ_ok`; and for the reading of `uDecideMob` (`Mixed/UnifiedMobRad.lean`: a radical of a
Möbius transformation of `x` as the variable): `mobRd`, `mono_mobRd`, `mobRd_ok`, `clsMob`,
`decMob_total`. And `akcDecideA` (`Mixed/UnifiedConK.lean`) is a Boolean check that answers
*elementary* or nothing: `clsAKC` is the route itself (`akcDecideA_total` is that remark).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Uni

open UE CPoly Biquad

open CX

lemma nqRun_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (a0U : UE) (n : ℕ) (a1U e : UE)
    (he : (nqRun D₁ a0U n a1U e).isSome = true) : (nqRun D₂ a0U n a1U e).isSome = true := by
  unfold nqRun at he ⊢
  generalize polyOf a0U = o₁ at he ⊢
  generalize linY (.root 2 a0U) a1U = o₂ at he ⊢
  rcases o₁ with _ | q <;> rcases o₂ with _ | ⟨p, cc⟩
  · cases he
  · cases he
  · cases he
  · dsimp only at he ⊢
    split_ifs at he ⊢
    · generalize nqSig (.root 2 a0U) (.root n a1U) (nqData q p cc n).X (nqData q p cc n).Y e = o
        at he ⊢
      rcases o with _ | e'
      · cases he
      · exact hd _ he
    · cases he

lemma nqRun0_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (a0U : UE) (n : ℕ) (a1U e : UE)
    (he : (nqRun0 D₁ a0U n a1U e).isSome = true) : (nqRun0 D₂ a0U n a1U e).isSome = true := by
  unfold nqRun0 at he ⊢
  generalize polyOf a0U = o₁ at he ⊢
  generalize linY (.root 2 a0U) a1U = o₂ at he ⊢
  rcases o₁ with _ | q <;> rcases o₂ with _ | ⟨p, cc⟩
  · cases he
  · cases he
  · cases he
  · dsimp only at he ⊢
    split_ifs at he ⊢
    · generalize nqSig (.root 2 a0U) (.root n a1U) (nqData q p cc n).X0 (nqData q p cc n).Y0 e = o
        at he ⊢
      rcases o with _ | e'
      · cases he
      · exact hd _ he
    · cases he

/-- **`nqDecide` answers wherever its decider does.** -/
lemma mono_nqDecide : Mono nqDecide := by
  intro D₁ D₂ hd e he
  unfold nqDecide at he ⊢
  generalize nqFind e = o at he ⊢
  rcases o with _ | t
  · cases he
  · exact dom_orElse (nqRun_dom hd _ _ _ _) (nqRun0_dom hd _ _ _ _) he

/-- **`nqDecide` over a decider total on `C` is total on `clsOf nqDecide C`.** -/
theorem nqDecide_total {C : UE → Bool} {D : UE → Option Bool}
    (h : ∀ e, C e = true → (D e).isSome = true) (e : UE) (he : clsOf nqDecide C e = true) :
    (nqDecide D e).isSome = true :=
  clsOf_total mono_nqDecide h e he

/-- **The class**: the checks of the reading in `w`, and the expression read in `clsW`. -/
def clsNQ (e : UE) : Bool := clsOf nqDecide clsW e

/-- The reading in `w`, then `decW`. -/
def decNQ : UE → Option Bool := nqDecide decW

theorem decNQ_total (e : UE) (h : clsNQ e = true) : (decNQ e).isSome = true :=
  nqDecide_total decW_total e h

theorem decNQ_ok : UOK decNQ := nqDecide_ok decW decW_ok

/-! ### `akzDecide`: one radical `root k (c xⁿ + b)` with algebraic constants, rescaled -/

/-- **`akzDecide` answers wherever its decider does** (its checks, `akcRads`, `akzBin`, `akzT`,
do not depend on the decider). -/
lemma mono_akzDecide : Mono akzDecide := by
  intro D₁ D₂ hd e he
  unfold akzDecide at he ⊢
  generalize akcRads e = l at he ⊢
  rcases l with _ | ⟨y, ys⟩
  · cases he
  · cases y <;> try (cases he)
    rename_i k A
    dsimp only at he ⊢
    split_ifs at he ⊢
    · generalize akzBin A = o at he ⊢
      rcases o with _ | ⟨a, n, b⟩
      · cases he
      · dsimp only at he ⊢
        generalize akzT (UE.root k A) k n e = o₂ at he ⊢
        rcases o₂ with _ | ⟨e', a₁, a₂, a₃⟩
        · cases he
        · exact hd _ he
    · cases he

/-- **The class of `akzDecide` over `decW`**: the checks of the rescaling, and the expression
read in `clsW`. -/
def clsAKZ (e : UE) : Bool := clsOf akzDecide clsW e

/-- The rescaling, then `decW`. -/
def decAKZ : UE → Option Bool := akzDecide decW

theorem decAKZ_total (e : UE) (h : clsAKZ e = true) : (decAKZ e).isSome = true :=
  clsOf_total mono_akzDecide decW_total e h

theorem decAKZ_ok : UOK decAKZ := akzDecide_ok decW decW_ok

/-! ### A radical of a Möbius transformation of `x` as the variable -/

/-- **The reading of `uDecideMob`**: the radicals of `e` in turn, each as the variable
(`uDecideMobG`), then `D`. -/
def mobRd (D : UE → Option Bool) (e : UE) : Option Bool :=
  e.nodes.eraseDups.findSome? fun nd ↦
    match nd with
    | .root k a₀ => uDecideMobG D k a₀ e
    | _ => none

/-- **`mobRd` answers wherever its decider does.** -/
lemma mono_mobRd : Mono mobRd := by
  intro D₁ D₂ hd e he
  unfold mobRd at he ⊢
  refine dom_findSome _ (fun nd ↦ ?_) he
  split
  · exact uDecideMobG_dom hd _ _ _
  · exact id

/-- **Every answer of `mobRd D` is the decision**, for a correct decider `D`. -/
lemma mobRd_ok {D : UE → Option Bool} (hD : UOK D) : UOK (mobRd D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold mobRd at h
  obtain ⟨nd, -, hnd⟩ := List.exists_of_findSome?_eq_some h
  split at hnd
  · exact uDecideMobG_spec D hD _ _ e ans hnd hC hconst x ρ hx hR hG
  · cases hnd

/-- The class of `mobRd` over `decW`. -/
def clsMob (e : UE) : Bool := clsOf mobRd clsW e

/-- A radical of a Möbius transformation as the variable, then `decW`. -/
def decMob : UE → Option Bool := mobRd decW

theorem decMob_total (e : UE) (h : clsMob e = true) : (decMob e).isSome = true :=
  clsOf_total mono_mobRd decW_total e h

theorem decMob_ok : UOK decMob := mobRd_ok decW_ok

/-! ### `akcDecideA`: the route is a check -/

/-- **The class of `akcDecideA`.** `akcDecide` (`Mixed/UnifiedConK.lean`) is a Boolean check of a
sufficient condition (one non-constant radical, a conic or a linear radical over a variable `t`,
the expression in `C(t, y)`): it answers *elementary* or nothing, and runs no decision. So the
route is its own class check, and `akcDecideA_total` has no content beyond that remark. -/
def clsAKC (e : UE) : Bool := (akcDecideA e).isSome

theorem akcDecideA_total (e : UE) (h : clsAKC e = true) : (akcDecideA e).isSome = true := h

end Uni
