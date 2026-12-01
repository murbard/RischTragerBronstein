import RischTragerBronstein.Mixed.UnifiedSqrtPolePell
import RischTragerBronstein.Mixed.FrontSqrtPolePellD

/-!
# A square root over an exponential or a logarithm, with poles: the Manin certificate with
`diff` steps, then `uDecideSPP`

`uDecideSPPD`: `frontSqrtPellD` once on the first candidate of `sqrtPACands` (the candidates
differ by their search bound only, which the certificate does not use), and when it does not
answer `uDecideSPP` (`UnifiedSqrtPolePell.lean`). The same shape of correctness theorem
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

/-- **A gate for the tool** (nothing is proved about it, and no decision uses it): the first
candidate of the library reaches the solver below an exponential with a radicand of degree at
least `5` whose coefficients are constants. For such an input the Manin certificate is empty
(`δA = 0`), and the deciders that read `g(exp x)` as the algebraic function `g(v)/v` meet the
torsion oracle of a curve of genus at least `2` over `ℚ`, whose order search is long. -/
def sqrtPConstCurve (e : UE) : Bool :=
  ((sqrtPACands e).head?.bind fun c ↦ (toEEt c.1).bind fun ae ↦
    (toSEr (.root 2 c.1) e).bind fun s ↦
      frontSqrtPEWith [[0, -1], [1]]
        (fun K _ m _ A _ _ _ _ ↦
          if 5 ≤ Tower.NestM.degG (MO [[0, -1], [1]] K m) A ∧
              (A.all fun a ↦ (MO [[0, -1], [1]] K m).isZero
                ((MO [[0, -1], [1]] K m).deriv a)) = true
          then some true else none)
        (spE ae (s.split ae).2 c.2.1) ae (s.split ae).2 c.2.1 [] 0 (fun _ ↦ 2)) == some true

/-- **The Manin certificate with `diff` steps** on the first candidate of the library
(`sqrtPACands`), checked by `runSqrtPD`, **then `uDecideSPP`**. The certificate comes first: its
search is fast, with or without success (`pellDFind`), while the deciders of `uDecideSPP` run a
torsion oracle at each of their bounds. -/
def uDecideSPPD (e : UE) : Option Bool :=
  ((sqrtPACands e).head?.bind fun c ↦ runSqrtPD c.1 c.2.1 e).orElse fun _ ↦ uDecideSPP e

/-- **`uDecideSPPD` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideSPPD_spec (e : UE) (ans : Bool) (h : uDecideSPPD e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSPPD at h
  cases h1 : (sqrtPACands e).head?.bind fun c ↦ runSqrtPD c.1 c.2.1 e with
  | some b =>
    rw [h1] at h
    cases h
    obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h1
    exact runSqrtPD_spec c.1 c.2.1 e ans hc hC x ρ hx hR hG
  | none =>
    rw [h1] at h
    exact uDecideSPP_spec e ans h hC hconst x ρ hx hR hG

end Uni
