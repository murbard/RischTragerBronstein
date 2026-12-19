import RischTragerBronstein.Mixed.UnifiedAntiPrint
import RischTragerBronstein.Mixed.UnifiedRadExact

/-!
# An antiderivative over a product of two denominators, proposed and checked (a176)

The ansatz of `UnifiedAntiProp.lean` puts **one** non-polynomial denominator under each term
(`Dₖ^{m−1}` for a denominator `Dₖ` of multiplicity `m` of the integrand). The derivative of
`N/(D₁ D₂)` has `D₁² D₂²`: its antiderivative is over the **product** `D₁ D₂`, which that ansatz
does not contain (survey161 `g003`: the derivative of
`√(3x + 4)/(((1 − x) log x + 1)((eˣ + log(√x + 1) + 2)^{1/3} + 2))`, a radical over a level with
an exponential and a logarithm, times a denominator in `log x`).

* `APD.setupP`, `APD.stagesP`: the setup of `AP.setup` with the single non-polynomial
  denominator `∏ Dₖ^{mₖ − 1}` over the repeated non-polynomial denominators (two or three), and
  the first stages of `AP.stages` on it;
* `APD.apRunP`: the proposals of `AP.propOf` (untrusted: linear algebra modulo a prime at
  random points), the inverses of products split (`sInv`: `1/(D₁ D₂)` as `1/D₁ · 1/D₂`, each
  factor inverted by its own nonzero test: no test here proves a product nonzero from its
  expansion), checked by `RTX.rtQG` with the norm certificate (`RTX.nzN`, `RTX.fListN`);
* `APD.apRunPD_ok : UOK apRunPD` (*elementary* only) and `APD.apRunP_anti`: the printed
  `q F + ∑ c log D` is an antiderivative in every differential field realizing the nodes.

The cost is the check: on `g003` the normal forms of the integrand and of `F′` have 738/1040 and
567/810 terms, and their cross multiplication takes 18 s.
-/

open Polynomial Differential IntermediateField

namespace Uni

namespace APD

open UE

/-- The setup of the ansatz with **one** non-polynomial denominator: the product of the
repeated non-polynomial denominators of `e` (two or three of them), each to its multiplicity less
one (the denominator of an antiderivative `N/(D₁ D₂)` whose derivative has `D₁² D₂²`). -/
def setupP (e : UE) : AP.Setup :=
  let S := AP.setup e
  let nd := ((AP.denM e).filter fun d ↦ (UE.polyOf d.1).isNone && decide (d.2 ≥ 2)).take 3
  match nd.map fun d ↦ AP.upow d.1 (d.2 - 1) with
  | p :: q :: ps =>
    { S with dfs := [.cst 1, (q :: ps).foldl (fun (acc : UE) (q : UE) ↦ .mul acc q) p] }
  | _ => { S with dfs := [.cst 1] }

/-- The stages of the ansatz with the product denominator: the first two families of
`AP.stages` (monomials in at most two nodes times `xʲ`, `j ≤ 3`) and the first with each
polynomial denominator. -/
def stagesP (e : UE) : AP.Setup × List (List AP.Term) :=
  let S := setupP e
  let kinds : List Bool := S.nodes.map fun n ↦ match n with | .root _ _ => true | _ => false
  let idx : List ℕ := S.nodes.map fun n ↦ match n with | .root k _ => k | _ => 2
  if S.nodes.length > 8 ∨ S.dfs.length < 2 then (S, []) else
  (S, ((AP.stages S kinds idx).take (1 + S.dns.length)).filter fun ts ↦
    ts.length + S.logs.length ≤ AP.maxU)

/-- **A proposal with the product denominator, checked by `rtQG`** with the norm certificate
(`RTX.nzN`, `RTX.fListN`); the inverses of products split in the proposal (`sInv`: each factor
is inverted by its own nonzero test). -/
def apRunP (e : UE) : Option (ℚ × UE × List (ℚ × UE)) :=
  let St := stagesP e
  St.2.findSome? fun ts ↦ (AP.propOf e St.1 ts).bind fun FL ↦
    (RTX.rtQG RTX.nzN RTX.fListN e (sInv FL.1) FL.2).map fun q ↦ (q, sInv FL.1, FL.2)

/-- The decision of `apRunP`. -/
def apRunPD (e : UE) : Option Bool := (apRunP e).map fun _ ↦ true

lemma apRunP_some {e : UE} {q : ℚ} {F : UE} {Ls : List (ℚ × UE)}
    (h : apRunP e = some (q, F, Ls)) : RTX.rtQG RTX.nzN RTX.fListN e F Ls = some q := by
  obtain ⟨ts, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨FL, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q', hq', h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact hq'

/-- **`apRunPD` is correct** (*elementary* only). -/
theorem apRunPD_ok : UOK apRunPD := by
  intro e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _
  obtain ⟨⟨q, F, Ls⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨fun _ ↦ RTX.rtQG_hei x ρ _ RTX.nzN_sound _ RTX.fListN_sound e F Ls q hR hx
    (apRunP_some hq), fun _ ↦ rfl⟩

/-- **The printed antiderivative is one** (`apRunP`). -/
theorem apRunP_anti (e : UE) (q : ℚ) (F : UE) (Ls : List (ℚ × UE))
    (h : apRunP e = some (q, F, Ls))
    {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ +
      (Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum :=
  RTX.rtQG_eq x ρ _ RTX.nzN_sound _ RTX.fListN_sound e F Ls q hR hx (apRunP_some h)

end APD

end Uni
