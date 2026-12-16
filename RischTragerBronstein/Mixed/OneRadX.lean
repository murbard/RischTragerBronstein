import RischTragerBronstein.Mixed.OneRad
import RischTragerBronstein.Mixed.SupInfFront
import RischTragerBronstein.Mixed.ConstPointRoute

/-!
# One radical of a polynomial: the residues at infinity computed, poles one at a time (a128)

`uDecideOR` (a124) refused, and the tool's general route then ran for minutes, on two families:

* **`n ∣ j deg P`** (cube roots of cubics and sextics, square roots of quartics and sextics)
  where the residues at the places at infinity vanish: holomorphic integrands
  (`(sextic)^{−1/3}`, `(sextic)^{−2/3}`, `(cubic)^{−2/3}`, `1/√(sextic)`) and exact derivatives.
  `uDecideSGR` (`SupInfFront.lean`) computes those residues over `ℚ` and decides both answers in
  milliseconds; it also contains `uDecideSG` (the case `n ∤ j deg P`).
* **a square root of odd degree with poles over a quadratic field** (`3/((x² + 3x + 3)√(quintic))`):
  `uDecideSHE`'s field of the poles and ordinates has degree 8 and its oracle does not end;
  a105/a96's deciders certify one pole at a time over the field of that point
  (`uDecideSHP`, then `uDecideSHNFast`), answering *not elementary* in about a second.

* `SGR_ok`, `SHP_ok`, `SHNFast_ok` (the `UOK` forms), `gateD`, **`gateD_ok`**,
  `OneRad.oddSq` (untrusted gate), **`uDecideORX`**, **`uDecideORX_ok`**, **`uDecideORX_spec`**.
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

open UE CPoly

theorem SGR_ok : UOK uDecideSGR := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideSGR_spec e ans h hC hc x ρ hx hR hG

theorem SHP_ok : UOK uDecideSHP := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideSHP_spec e ans h hC hc x ρ hx hR hG

theorem SHNFast_ok : UOK uDecideSHNFast := by
  rw [uDecideSHNFast_eq]
  exact fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideSHN_spec e ans h hC hc x ρ hx hR hG

/-- A decider behind a gate (untrusted: the gate only refuses). -/
def gateD (g : UE → Bool) (D : UE → Option Bool) (e : UE) : Option Bool :=
  if g e then D e else none

theorem gateD_ok (g : UE → Bool) {D : UE → Option Bool} (hD : UOK D) : UOK (gateD g D) := by
  intro e ans h
  unfold gateD at h
  split_ifs at h
  exact hD e ans h

namespace OneRad

/-- A square root of a squarefree polynomial of odd degree (untrusted gate). -/
def oddSq (e : UE) : Bool :=
  match info e with
  | some (2, p) => p.length % 2 == 0 && squarefreeCheck p
  | _ => false

end OneRad

/-- **One radical of a polynomial of degree 3 to 6**: the residue-free class with the residues
at infinity computed (`uDecideSGR`), a124's chains (`uDecideOR`), then, for a square root of odd
degree, the poles one at a time (`uDecideSHP`, `uDecideSHNFast`). -/
def uDecideORX : UE → Option Bool :=
  gateD (fun e ↦ (OneRad.info e).isSome)
    (orD uDecideSGR (orD uDecideOR (gateD OneRad.oddSq (orD uDecideSHP uDecideSHNFast))))

theorem uDecideORX_ok : UOK uDecideORX :=
  gateD_ok _ (orD_ok SGR_ok (orD_ok uDecideOR_ok (gateD_ok _ (orD_ok SHP_ok SHNFast_ok))))

/-- **`uDecideORX` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideORX_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideORX e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideORX_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
