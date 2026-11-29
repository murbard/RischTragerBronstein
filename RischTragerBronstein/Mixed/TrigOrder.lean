import RischTragerBronstein.Mixed.UnifiedTrig

/-!
# The order of the two exponentials, chosen by the decision itself

An expression in `x`, one exponential `exp a` and the sine and the cosine of `b` is read through
`τ = exp(i b)` (`UT.read`): a tower with the algebraic constant `i` and two exponentials. The
certificate `expExpK` of `uRun0` fixes the order of the two exponentials; `uAuto0` takes them in
the order of the nodes, `exp a` first. When a denominator mixes the exponential and the sine,
`τ` first is much faster (`1/(exp(x) + sin(x))`: a quarter of a second against more than a
minute).

`tCertO b e` computes that certificate from the expression alone (no outside data): `exp(i b)`
first, then the only other exponential node, over `ℚ(i)` (`k² + 1`, irreducible). `tDecideO`
runs it, then `tDecide`. **`tDecideO_spec`**: its answer is the decision, by `runTrig_spec`
(which holds for every certificate) and `tDecide_spec`; when `tDecide` answers, so does
`tDecideO` (**`tDecideO_isSome`**).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- The exponential nodes of the expression (not of its reading). -/
def tExps (b : UE) (e : UT) : List UE :=
  (e.shadow b).nodes.eraseDups.filterMap fun s ↦
    match s with
    | .exp a => some a
    | _ => none

/-- **The certificate with `exp(i b)` first**, read from the expression: `expExpK` over
`ℚ(i)`, `i² = −1`, when the expression has exactly one exponential node `exp a`. -/
def tCertO (b : UE) (e : UT) : Option UCert0 :=
  match tExps b e with
  | [a] => some (.expExpK [[1, 0, 1]] 1 2 (-1) (.mul UT.kap b) a)
  | _ => none

/-- **The decision with `exp(i b)` first**: the certificate `tCertO`, then `tDecide`. A function
of the expression alone. -/
def tDecideO (b : UE) (e : UT) : Option Bool :=
  ((tCertO b e).bind fun c ↦ runTrig c b e).orElse fun _ ↦ tDecide b e

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`tDecideO` is correct**, in every differential field generated over its constants by `x`,
the sine `S` and the cosine `C` of `b` and the values of the other nodes. -/
theorem tDecideO_spec (b : UE) (e : UT) (ans : Bool) (h : tDecideO b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideO at h
  rcases h1 : (tCertO b e).bind fun c ↦ runTrig c b e with _ | d
  · rw [h1] at h
    exact tDecide_spec b e ans h hC x ρ S C hx hR hS hCd hSC hG
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.mp h1
    exact runTrig_spec c b e _ h hC x ρ S C hx hR hS hCd hSC hG

/-- `tDecideO` answers whenever `tDecide` does. -/
theorem tDecideO_isSome (b : UE) (e : UT) (h : (tDecide b e).isSome = true) :
    (tDecideO b e).isSome = true := by
  unfold tDecideO
  rcases h1 : (tCertO b e).bind fun c ↦ runTrig c b e with _ | d
  · exact h
  · rfl

end Uni
