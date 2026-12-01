import RischTragerBronstein.Mixed.UnifiedSqrtPole
import RischTragerBronstein.Mixed.FrontSqrtPolePell

/-!
# A square root over an exponential or a logarithm, with poles: `uDecideSP` with the algebraic
Manin certificate

`uDecideSPP`: `uDecideSP` (`UnifiedSqrtPole.lean`) with `frontSqrtPPell` in place of
`frontSqrtPAuto`; the same candidates (`sqrtPACands`), the same shape of correctness theorem
(`uDecideSPP_spec`). It decides e.g. `√(e⁵ˣ − eˣ + x²)/(x (eˣ − 1))` (not elementary).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower.NestM Tower.NestX Tower.Sys

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **`√a` is not in the tower** when `frontSqrtPPell` answers. -/
lemma frontSqrtPPell_irr (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]
    (hmon : (toB [c0, [1]]).Monic) (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]])
    (a e1 : EE) (cs : List EE) (N : ℕ) (b : Bool) (hb : frontSqrtPPell c0 a e1 cs N = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a) :
    ∀ u v : L, u ∈ T.F T.n → v ∈ T.F T.n → u = v * θ → v = 0 := by
  unfold frontSqrtPPell frontSqrtPPellE at hb
  obtain ⟨i, -, hi⟩ := prefixSearch_sound hb
  unfold frontSqrtPPellStage frontSqrtPPellNE at hi
  exact frontSqrtPEWith_irr hmon hdeg _ _ a e1 cs _ _ _ b hi T hn θ hθ

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The square root over a tower with poles, by the cubic solver and the algebraic Manin certificate**: `e` has the one
node `√aU` over exponentials and logarithms; `e = e₁ √a` (`SE.split`, `e₀ = 0` checked) with
the poles `cs` of `e₁`; the decision `frontSqrtPPell` at the bound `N`. -/
def runSqrtPP (aU : UE) (cs : List EE) (N : ℕ) (e : UE) : Option Bool :=
  (toEEt aU).bind fun ae ↦ (toSEr (.root 2 aU) e).bind fun s ↦
    if (s.split ae).1 = EE.cst 0 ∧ towerOK 2 aU e ae s (spE ae (s.split ae).2 cs) = true then
      frontSqrtPPell [0, -1] ae (s.split ae).2 cs N
    else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **Every answer of `runSqrtPP` is correct**: in every differential field `E` with
`x′ = 1`, in which `ρ` realizes the nodes of `e` and which is generated over its constants by
`x` and the node values, `⟦e⟧` has an elementary integral iff the answer is `true`. -/
theorem runSqrtPP_spec (aU : UE) (cs : List EE) (N : ℕ) (e : UE) (ans : Bool)
    (h : runSqrtPP aU cs N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold runSqrtPP at h
  obtain ⟨ae, hae, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hok
  obtain ⟨h0, hok⟩ := hok
  obtain ⟨T, hTn, hθ, hval, hgen⟩ := tower_core 2 aU e ae s _ hae hs hok hC x ρ hx hR hG
  have key := frontSqrtPPell_sound [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs N ans h T hTn (ρ (.root 2 aU)) hθ hgen
  have hirr := frontSqrtPPell_irr [0, -1] (lineC_monic [0, -1]) (lineC_deg [0, -1]) ae
    (s.split ae).2 cs N ans h T hTn (ρ (.root 2 aU)) hθ
  rw [← hval, SE.split_spec T _ ae (ρ (.root 2 aU)) hθ (T.F T.n : Set E) (evE_mem T _) hirr s,
    h0]
  simp only [evE, Rat.cast_zero, zero_add]
  exact key.symm

/-- **The decision `frontSqrtPPell` on a unified expression**, the poles and bounds proposed by
the library (`sqrtPACands`) and checked by `runSqrtPP`. -/
def uDecideSPP (e : UE) : Option Bool :=
  (sqrtPACands e).findSome? fun c ↦ runSqrtPP c.1 c.2.1 c.2.2 e

/-- **`uDecideSPP` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSPP_spec (e : UE) (ans : Bool) (h : uDecideSPP e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (_hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  exact runSqrtPP_spec c.1 c.2.1 c.2.2 e ans hc hC x ρ hx hR hG

end Uni
