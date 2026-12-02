import RischTragerBronstein.Mixed.UnifiedKappa

/-!
# The rescaling `√a = √κ √(a/κ)` after the Laurent reading

`exp(-x)/sqrt(2*exp(4*x)+x*exp(2*x)+3)`: read in `T = exp(−x)` the radicand is the Laurent
polynomial `T⁻⁴ (3T⁴ + x T² + 2)`, normalized by `lauData` to `√(3T⁴ + xT² + 2) T⁻²`
(`lau_core`: the new root generates the same field). There `W₀` lives over `ℚ(√2)` (`A(0) = 2`)
and the Pell unit over `ℚ(√3)` (the leading coefficient `3`): the case of a88's `uDecideKapKE`,
which was not offered the normalized expression.

* `uDecideLauFKap b e`: `lauData`, then `uDecideKapKE`; **`uDecideLauFKap_spec`**.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

/-- **`uDecideKapKE` after the normalization** of a Laurent radicand in `exp b` (`lauData`). -/
def uDecideLauFKap (b e : UE) : Option Bool :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 a] => (lauData b (.cst 0) a e).bind fun p ↦ uDecideKapKE p.2
  | _ => none

/-- **`uDecideLauFKap` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideLauFKap_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (b e : UE)
    (ans : Bool) (h : uDecideLauFKap b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideLauFKap at h
  split at h
  · rename_i a _
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ', hR', hG', hval⟩ := lau_core (Kc := Kc) b _ a e p.1 p.2 hp x ρ hR hG
    rw [← hval]
    exact uDecideKapKE_spec p.2 ans h hC hconst x ρ' hx hR' hG'
  · cases h

theorem uDecideLauFKap_ok (b : UE) : UOK (uDecideLauFKap b) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideLauFKap_spec b e ans h hC hc x ρ hx hR hG

end Uni
