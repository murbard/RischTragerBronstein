import RischTragerBronstein.Mixed.TrigTop231

/-!
# Sines and cosines of an argument in several generators: the statement on `sin`, `cos` (a231)

`tDecideTop b pre N e = runTrigG (trigTopU b pre N) b e`, the function that `rtb` evaluates
(`CLI/Trig231.lean`), and its theorem in the form of the other trigonometric deciders
(`runTrigG_spec`): in every differential field generated over its constants by `x`, the sine `S`
and the cosine `C` of `b` (`S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1`) and the other nodes, the
answer is the decision — `true`: elementary, `false`: not elementary.
-/

open Differential IntermediateField

namespace Uni

namespace TT231

/-- The decision for an expression in the sine and the cosine of `b`. -/
def tDecideTop (b pre : UE) (N : ℕ) (e : UT) : Option Bool := runTrigG (trigTopU b pre N) b e

/-- **Sines and cosines of an argument in several generators of a tower of exponentials and
logarithms: every answer of `tDecideTop` is the decision.** -/
theorem tDecideTop_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b pre : UE) (N : ℕ) (e : UT) (ans : Bool)
    (h : tDecideTop b pre N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : UE.Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec (trigTopU b pre N) (trigTopU_ok b pre N) b e ans h hC x ρ S C hx hR hS hCd hSC hG

end TT231

end Uni
