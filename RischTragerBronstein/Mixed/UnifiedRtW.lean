import RischTragerBronstein.Mixed.UnifiedRtX
import RischTragerBronstein.Mixed.UnifiedNest
import RischTragerBronstein.Mixed.UnifiedConicTrig
import RischTragerBronstein.Mixed.SqrtSquare

/-!
# A root of `x` with arctangents: the variable `w = x^(1/k)`, then the deciders without search

`1/(2√x (x + 1) atan √x) − 2x/(x² − 1)² − 2e^{1−2x}`, `3√x/2 + 1/atan √x − √x/(2(x + 1) atan² √x)
+ 1/(3 x^{2/3})`: the reading `x = wᵏ` of `uDecideRtG` (`UnifiedRtX.lean`) turns the tower over
`ℚ(x)` with the root `x^(1/k)` into a tower over `ℚ(w)` (`atan w`, `exp(1 − 2w²)`), which
`uDecideRtX` gives to `uDecideKX` (certificate search) only. Here the decision functions without
search come after it (`chainW`): `hexpDecideR`, `hexpKDecide`, `conDecide`, `chain0` (`uDecide0`,
`hexpDecide`, `epDecide`, `ldDecide`, `exDecide`), and `sqDecide` (a square root of a square,
`root(w⁸, 2) = ± w⁴`, both signs agreeing). Not the exact-derivative routes with proposals by
linear algebra (`axS`, `rtDecideE`): they run on `e` itself before, and take seconds on the
reading when they fail.

* `chainW_ok`: `chainW` is correct in the shape of `uDecideS_spec` (`UOK`);
* `uDecideRtW`, `uDecideRtW_spec`: the decision of `k w^{k−1} e(wᵏ)` by `chainW`, for the orders
  `k` of the nodes `root(x, k)` (`rtXOrders`), is the decision for `e`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- **The decision functions without certificate search, in turn** (for the reading in `w`). -/
def chainW (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  ((((hexpDecideR e).orElse fun _ ↦ hexpKDecide e).orElse fun _ ↦ conDecide e).orElse
    fun _ ↦ chain0 e).orElse fun _ ↦ sqDecide search cert e

lemma chainW_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (chainW search cert) := by
  have h2 : UOK hexpDecideR := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    hexpDecideR_spec e ans h hC x ρ hx hR hG
  have h3 : UOK hexpKDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    hexpKDecide_spec e ans h hC x ρ hx hR hG
  have h4 : UOK conDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    conDecide_spec e ans h hC x ρ hx hR hG
  exact (((h2.orElse h3).orElse h4).orElse chain0_ok).orElse (sqDecide_spec search cert)

/-- **The decision with `w = root(x, k)` as the variable, by `chainW`**, for the orders of
`rtXOrders`. -/
def uDecideRtW (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  (rtXOrders e).findSome? fun k ↦ uDecideRtG (chainW search cert) k e

/-- **`uDecideRtW` is correct**, for every search and every certificate function, in the shape
of `uDecideS_spec`. -/
theorem uDecideRtW_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : uDecideRtW search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideRtW at h
  obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some h
  exact uDecideRtG_spec (chainW search cert)
    (fun e₀ ans h K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
      chainW_ok search cert e₀ ans h K' F' hC' hc' x' ρ' hx' hR' hG')
    k e ans hk hC hconst x ρ hx hR hG

end Uni
