import RischTragerBronstein.Mixed.ConstSextic
import RischTragerBronstein.Mixed.UnifiedKappa
import RischTragerBronstein.Mixed.QuartTraceRoute

/-!
# Quartics without a rational point: the twist by the leading coefficient (a116)

A constant curve of genus 1 `y² = q(v)`, `deg q = 4`, has a cubic model over `ℚ` only through a
rational point; a83's model (`Q4.sqModel`) takes one at infinity (the leading coefficient a
square), a105's (`QPP.quartPropP`) one at a small rational abscissa. Without one, every quartic
route of `PE.constPiece?` refused (26 of the 39 quartic refusals of a116's survey grid). But
`√q = √κ √(q/κ)` with `κ` the non-square part of the leading coefficient, and the twist
`ŷ² = q/κ` has its two points at infinity rational: a88's rescaling (`kapRun`, **`kapRun_ok`**:
the realization extended by a root of `X² − κ`, a constant, `e = √κ ê`) carries the decision of
any correct decider on `ê = e[√q ↦ √(q/κ)]` back to `e`. The poles are the same, the residues
are those of `e` divided by `√κ`.

* `k4Inner`: a108's rational pole by a trace (`uDecideCQT`), then a109/a111's Mumford pairs
  (`uDecideCMu6`), each on a83's cubic model of the twist; **`k4Inner_ok`** (`UOK`). (a99's two
  fields and a105's one pole at a time also apply; on the 26 inputs of the survey they never
  answered where these two did not, and their failures cost up to 20 s in the interpreter.)
* `uDecideCK4`: `kapRun k4Inner κ` for the candidates `κ` of `kapCandsLC` (untrusted: the
  non-square part of the leading coefficient of an even radicand), **`uDecideCK4_ok`**,
  **`uDecideCK4_spec`**. Answers only *not elementary*.
-/

namespace Uni

open UE Differential

/-- The quartic routes run on the twist. -/
def k4Inner (e : UE) : Option Bool :=
  (uDecideCQT e).orElse fun _ ↦ uDecideCMu6 e

/-- **`k4Inner` is correct.** -/
theorem k4Inner_ok : UOK k4Inner := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold k4Inner at h
  rcases orElse_some_T h with h | h
  · exact uDecideCQT_spec e ans h hC hconst x ρ hx hR hG
  · exact uDecideCMu6_spec e ans h hC hconst x ρ hx hR hG

/-- **A constant quartic curve after the twist by its leading coefficient**: `kapRun k4Inner κ`
for the proposed `κ`. -/
def uDecideCK4 (e : UE) : Option Bool :=
  (kapCandsLC e).findSome? fun κ ↦ kapRun k4Inner κ e

theorem uDecideCK4_ok : UOK uDecideCK4 := by
  intro e ans h
  obtain ⟨κ, -, hκ⟩ := List.exists_of_findSome?_eq_some h
  exact kapRun_ok k4Inner k4Inner_ok κ e ans hκ

/-- **`uDecideCK4` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideCK4_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideCK4 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideCK4_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
