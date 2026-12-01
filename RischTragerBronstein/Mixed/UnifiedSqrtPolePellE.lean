import RischTragerBronstein.Mixed.UnifiedSqrtPolePellD
import RischTragerBronstein.Mixed.FrontSqrtPolePellE

/-!
# A square root of even degree over an exponential, with poles: the Manin certificate

`uDecideSPPE`: `frontSqrtPellE` on the first candidate of `sqrtPACands` (the node `√aU` and the
poles of the coefficient of the root, computed by the library; the candidates differ by a search
bound only, which the certificate does not use), checked by `runSqrtPEv`. It answers only *not
elementary* (a pole with a non-constant squared residue, or the Manin certificate), and only
when the radicand has even degree in the exponential (`uDecideSPPD` answers for an odd
degree). The same shape of correctness theorem (`uDecideSPPE_spec`).

It decides `√(e⁴ˣ − eˣ + x²)/(x (eˣ − 1))` and `√(e⁶ˣ − eˣ + x²)/(x (eˣ − 1))` (not elementary):
on `θ² = t⁴ − t + x²` (genus 1, no branch point over `ℚ(x)`) the class of the pole,
`(1, x) − (1, −x)`, is independent of `(0, x) − (0, −x)` and of `∞₊ − ∞₋`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root of even degree over an exponential with poles, by the Manin certificate**:
`e` has the one node `√aU` over exponentials and logarithms; `e = e₁ √a` (`SE.split`, `e₀ = 0`
checked) with the poles `cs` of `e₁`; the decision `frontSqrtPellE`. -/
def runSqrtPEv (aU : UE) (cs : List EE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 cs) = true then
      frontSqrtPellE [0, -1] ae (s.split ae).2 cs
    else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtPEv` is correct**: in every differential field `E` with
`x′ = 1`, in which `ρ` realizes the nodes of `e` and which is generated over its constants by
`x` and the node values, `⟦e⟧` has an elementary integral iff the answer is `true`. -/
theorem runSqrtPEv_spec (aU : UE) (cs : List EE) (e : UE) (ans : Bool)
    (h : runSqrtPEv aU cs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtPEv at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtPellE_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtPellE_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **The Manin certificate with `diff` steps for a radicand of even degree** on the first
candidate of the library (`sqrtPACands`), checked by `runSqrtPEv`. -/
def uDecideSPPE (e : UE) : Option Bool :=
  (sqrtPACands e).head?.bind fun c ↦ runSqrtPEv c.1 c.2.1 e

/-- **`uDecideSPPE` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSPPE_spec (e : UE) (ans : Bool) (h : uDecideSPPE e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
  exact runSqrtPEv_spec c.1 c.2.1 e ans hc hC x ρ hx hR hG

end Uni
