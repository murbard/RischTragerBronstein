import RischTragerBronstein.Mixed.UnifiedSqrtPolePell
import RischTragerBronstein.Mixed.FrontSqrtPolePellD

/-!
# A square root over an exponential or a logarithm, with poles: `uDecideSPP`, then the Manin
certificate with `diff` steps

`uDecideSPPD`: `uDecideSPP` (`UnifiedSqrtPolePell.lean`), and when it does not answer
`frontSqrtPellD` once on the first candidate of `sqrtPACands` (the candidates differ by their
search bound only, which the certificate does not use). The same shape of correctness theorem
(`uDecideSPPD_spec`). It decides e.g. `√(e⁵ˣ − e³ˣ + x²)/(x (eˣ − 1))` and
`√(e⁵ˣ − eˣ + x²)/(x (e²ˣ − 1))` (not elementary).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`√a` is not in the tower** when `frontSqrtPellD` answers. -/
lemma frontSqrtPellD_irr (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]
    (hmon : (toB [c0, [1]]).Monic) (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]])
    (a e1 : EE) (cs : List EE) (b : Bool) (hb : frontSqrtPellD c0 a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 := by
  unfold frontSqrtPellD frontSqrtPellDE at hb
  exact frontSqrtPEWith_irr hmon hdeg _ _ a e1 cs _ _ _ b hb T hn θ hθ

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root over a tower with poles, by the Manin certificate with `diff` steps**:
`e` has the one
node `√aU` over exponentials and logarithms; `e = e₁ √a` (`SE.split`, `e₀ = 0` checked) with
the poles `cs` of `e₁`; the decision `frontSqrtPellD`. -/
def runSqrtPD (aU : UE) (cs : List EE) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 cs) = true then
      frontSqrtPellD [0, -1] ae (s.split ae).2 cs
    else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtPD` is correct**: in every differential field `E` with
`x′ = 1`, in which `ρ` realizes the nodes of `e` and which is generated over its constants by
`x` and the node values, `⟦e⟧` has an elementary integral iff the answer is `true`. -/
theorem runSqrtPD_spec (aU : UE) (cs : List EE) (e : UE) (ans : Bool)
    (h : runSqrtPD aU cs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtPD at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtPellD_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtPellD_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **`uDecideSPP`, then the Manin certificate with `diff` steps** on the first candidate of
the library (`sqrtPACands`), checked by `runSqrtPD`. -/
def uDecideSPPD (e : UE) : Option Bool :=
  (uDecideSPP e).orElse fun _ ↦ (sqrtPACands e).head?.bind fun c ↦ runSqrtPD c.1 c.2.1 e

/-- **`uDecideSPPD` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSPPD_spec (e : UE) (ans : Bool) (h : uDecideSPPD e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSPPD at h
  cases h1 : uDecideSPP e with
  | some b =>
    rw [h1] at h
    cases h
    exact uDecideSPP_spec e ans h1 hC hconst x ρ hx hR hG
  | none =>
    rw [h1] at h
    obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
    exact runSqrtPD_spec c.1 c.2.1 e ans hc hC x ρ hx hR hG

end Uni
