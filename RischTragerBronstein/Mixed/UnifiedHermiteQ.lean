import RischTragerBronstein.Mixed.UnifiedHermite
import RischTragerBronstein.Mixed.UnifiedSqrtQuick

/-!
# The Hermite step with the quick deciders of the remainder

`relDH` (`UnifiedHermite.lean`) runs `uDecideBrPAL` first on the remainder of a Hermite step;
its poles are those of `sqrtPACands`, the coefficient reduced by Euclid's algorithm in
`ℚ(x)[T]` (`TW.reduceT`): more than 40 s on the remainder of a triple pole
(`√(e³ˣ − eˣ + x²)/(eˣ − 2)³`), although the remainder has no branch point above `T = 0`. Here
the deciders on the data of `sqrtRedQ` (the coefficient in lowest terms and its poles without a
gcd, session 15) come first:

* `relDHQ b`: `uDecideSPAQ` (the Manin certificates with poles and the pole-free deciders on the
  reduced coefficient), `uDecideKEK`, `uDecideKEW`, and `relDH b` only when the reading has a
  branch point above `T = 0` (`brGate`); **`relDHQ_ok`**;
* `uDecideHQ b` (`uDecideH` with `relDHQ`), **`uDecideHQ_ok`**, **`uDecideHQ_spec`**.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

/-- The deciders of the remainder of a Hermite step, the quick ones first. -/
def relDHQ (b e : UE) : Option Bool :=
  (((uDecideSPAQ e).orElse fun _ ↦ uDecideKEK e).orElse fun _ ↦ uDecideKEW e).orElse fun _ ↦
    if brGate b e then relDH b e else none

theorem relDHQ_ok (b : UE) : UOK (relDHQ b) := by
  refine UOK.orElse (UOK.orElse (UOK.orElse ?_ ?_) ?_) ?_
  · exact fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideSPAQ_spec e ans h hC hc x ρ hx hR hG
  · exact fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideKEK_spec e ans h hC hc x ρ hx hR hG
  · exact fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideKEW_spec e ans h hC hc x ρ hx hR hG
  · intro e ans h
    simp only at h
    split_ifs at h
    exact relDH_ok b e ans h

/-- **Multiple poles by a Hermite step**, the remainder decided by `relDHQ b`. -/
def uDecideHQ (b e : UE) : Option Bool :=
  (HM.hermProp e).bind fun p ↦
    (REL.hermE p.1 e).orElse fun _ ↦ REL.hermRun (relDHQ b) p.1 p.2 e

theorem uDecideHQ_ok (b : UE) : UOK (uDecideHQ b) := by
  intro e ans h
  obtain ⟨p, -, hp⟩ := Option.bind_eq_some_iff.mp h
  rcases orElse_some_T hp with hp | hp
  · exact REL.hermE_ok p.1 e ans hp
  · exact REL.hermRun_ok (relDHQ b) (relDHQ_ok b) p.1 p.2 e ans hp

/-- **`uDecideHQ` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideHQ_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (b e : UE)
    (ans : Bool) (h : uDecideHQ b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideHQ_ok b e ans h Kc E hC hconst x ρ hx hR hG

end Uni
