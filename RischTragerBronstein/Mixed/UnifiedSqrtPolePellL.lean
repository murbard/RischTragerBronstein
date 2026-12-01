import RischTragerBronstein.Mixed.UnifiedSqrtPolePellE
import RischTragerBronstein.Mixed.FrontSqrtPolePellL

/-!
# A square root over an exponential with several related poles: the certificate of a combination

`uDecideSPPL`: `frontSqrtPellL` on the first candidate of `sqrtPACands` (the node `√aU` and the
poles of the coefficient of the root, computed by the library), checked by `runSqrtPL`. It
answers only *not elementary*, for a radicand of any degree in the exponential and at least two
poles, when the certificate of a combination of the poles passes (`kxPellLOK`). The same shape of
correctness theorem (`uDecideSPPL_spec`).

It decides `eˣ √(e⁴ˣ − e²ˣ + x²)/(x (e²ˣ − 1))` (not elementary): on `θ² = t⁴ − t² + x²` the
classes `Δ₁`, `Δ₋₁` of the points above `t = ±1` satisfy `Δ₁ + Δ₋₁ + 2δ₀ ~ 0` and nothing else,
and the residue divisor is `Δ₁ − Δ₋₁`. The certificates of `uDecideSPPD`, `uDecideSPPE` read one
point and do not exist here.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root over an exponential with several poles, by the Manin certificate for a
combination of the poles**: `e` has the one node `√aU` over exponentials and logarithms;
`e = e₁ √a` (`SE.split`, `e₀ = 0` checked) with the poles `cs` of `e₁`; the decision
`frontSqrtPellL`. With fewer than two poles it stops before anything is compiled. -/
def runSqrtPL (aU : UE) (cs : List EE) (e : UE) : Option Bool :=
  if cs.length < 2 then none else
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 cs) = true then
      frontSqrtPellL [0, -1] ae (s.split ae).2 cs
    else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtPL` is correct**: in every differential field `E` with
`x′ = 1`, in which `ρ` realizes the nodes of `e` and which is generated over its constants by
`x` and the node values, `⟦e⟧` has an elementary integral iff the answer is `true`. -/
theorem runSqrtPL_spec (aU : UE) (cs : List EE) (e : UE) (ans : Bool)
    (h : runSqrtPL aU cs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtPL at h
  split_ifs at h with hlen
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtPellL_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtPellL_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **The Manin certificate for a combination of the poles** on the first candidate of the
library (`sqrtPACands`), checked by `runSqrtPL`. -/
def uDecideSPPL (e : UE) : Option Bool :=
  (sqrtPACands e).head?.bind fun c ↦ runSqrtPL c.1 c.2.1 e

/-- **`uDecideSPPL` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSPPL_spec (e : UE) (ans : Bool) (h : uDecideSPPL e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
  exact runSqrtPL_spec c.1 c.2.1 e ans hc hC x ρ hx hR hG

end Uni
