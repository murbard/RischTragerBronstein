import RischTragerBronstein.Mixed.UnifiedSqrtSumG

/-!
# The pole-free square root over an exponential with a part `e₀`: the gated decider (a242)

`Uni.uDecideKS N` (a234, `UnifiedSqrtSumG`) decides `e = e₀ + e₁ √a` over one exponential, `e₁`
without pole, for any `e₀` of the tower. On an input with `e₀ = 0` it runs the same solvers as
`uDecideKP`, `uDecideKEK`, `uDecideKEW`, `uDecideKEWK`, `uDecideKB`, which the tool has already
tried at that point. `Uni.uDecideKSg N` is `uDecideKS N` behind the gate `Uni.ksGate`: the part
`e₀` of `SE.split` is not the expression `0`. So the hook costs nothing on the inputs of the
older routes.

* `Uni.ksGate`, `Uni.uDecideKSg`, **`Uni.uDecideKSg_ok : UOK (uDecideKSg N)`** (every answer is an
  answer of `uDecideKS`), `Uni.uDecideKSg_spec` (the shape of `uDecideS_spec`).
-/

open Polynomial Differential IntermediateField

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The gate**: the one node of `e` that is not an exponential or a logarithm is a square root
`√aU`, and the part `e₀` of `e = e₀ + e₁ √aU` (`SE.split`) is not the expression `0`. -/
def ksGate (e : UE) : Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    ((toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).map fun s ↦
      !decide ((s.split ae).1 = EE.cst 0)).getD false
  | _ => false

/-- **`uDecideKS` behind the gate.** -/
def uDecideKSg (N : ℕ) (e : UE) : Option Bool :=
  if ksGate e = true then uDecideKS N e else none

/-- Every answer of `uDecideKSg` is an answer of `uDecideKS`. -/
lemma uDecideKSg_eq (N : ℕ) (e : UE) (ans : Bool) (h : uDecideKSg N e = some ans) :
    uDecideKS N e = some ans := by
  unfold uDecideKSg at h
  split_ifs at h
  exact h

theorem uDecideKSg_ok (N : ℕ) : UOK (uDecideKSg N) :=
  fun e ans h ↦ uDecideKS_ok N e ans (uDecideKSg_eq N e ans h)

universe u

/-- **`uDecideKSg` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideKSg_spec {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (N : ℕ) (e : UE) (ans : Bool) (h : uDecideKSg N e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) :=
  uDecideKSW_spec _ N e ans (uDecideKSg_eq N e ans h) hC hconst x ρ hx hR hG

end Uni
