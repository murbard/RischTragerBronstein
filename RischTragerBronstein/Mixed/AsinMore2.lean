import RischTragerBronstein.Mixed.AsinLogHexp
import RischTragerBronstein.Mixed.UnifiedAntiPrint

/-!
# The arcsine route of a149: the new deciders and a checked antiderivative

* `AT.asMore2D`: a145's `asMoreD`, then `expArgPrim` over `ℚ(i)(T)` (`AVP.apvDecide`,
  `cos(x asin x)`), then `primHexp` with a dropped logarithm (`ALH.lhDecide`,
  `sin(log x) asin(x/3)`), then the integration by parts after the cancellation of `cos u`
  (`ADK.ibpC`); **`asMore2_ok : UOK asMore2`** (`asMore2 = sgnTry (asTrig asMore2D)`);
  **`asDep_ok : UOK asDep`** (`asDep = affK asMore2`, `eˣ cosh(3x + 3) asin(x/3)`).
* **The antiderivative** (`AA.asAnti`): the same reading in `u`, the cancellation, the steps of
  the integration by parts `u A = (G u)′ − G` proposed (untrusted) until nothing is left, and
  `H = ∑ Gⱼ uᵏʲ` read back in `x` (`u ↦ asin L`, `T ↦ √(1 − L²) + i L`, the other nodes to the
  nodes they come from): the result `F` is checked in `x` by a146's `RTX.rtQG` (the normal forms
  over the nodes of the integrand). **`asAnti_eq`**: `e = (q F)′` in every differential field
  realizing the nodes of `e`; **`asAntiD_ok`** (*elementary* only).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace AT

/-- **The deciders after the reading in `u`** (a145's, then a149's). -/
def asMore2D (e : UE) : Option Bool :=
  (((asMoreD e).orElse fun _ ↦ AVP.apvDecide e).orElse fun _ ↦ ALH.lhDecide e).orElse fun _ ↦
    ADK.ibpC (IB.ibpX IB.PR.prop tqChain) e

theorem asMore2D_ok : UOK asMore2D :=
  ((asMoreD_ok.orElse AVP.apvDecide_ok).orElse ALH.lhDecide_ok).orElse
    (ADK.ibpC_ok _ (IB.ibpX_ok _ _ tqChain_ok))

/-- **The decider** (a149): a140's reading, both signs of the other square roots, `asMore2D`. -/
def asMore2 (e : UE) : Option Bool := sgnTry (asTrig asMore2D) e

theorem asMore2_ok : UOK asMore2 := sgnTry_ok _ (asTrig_ok _ asMore2D_ok)

/-- **The new deciders alone** (when a145's `asMore` was already tried): `expArgPrim`,
`primHexp` with a dropped logarithm, the integration by parts after the cancellation. -/
def asNewD (e : UE) : Option Bool :=
  ((AVP.apvDecide e).orElse fun _ ↦ ALH.lhDecide e).orElse fun _ ↦
    ADK.ibpC (IB.ibpX IB.PR.prop tqChain) e

theorem asNewD_ok : UOK asNewD :=
  (AVP.apvDecide_ok.orElse ALH.lhDecide_ok).orElse (ADK.ibpC_ok _ (IB.ibpX_ok _ _ tqChain_ok))

def asNew (e : UE) : Option Bool := sgnTry (asTrig asNewD) e

theorem asNew_ok : UOK asNew := sgnTry_ok _ (asTrig_ok _ asNewD_ok)

/-- **Exponentials dependent up to constant factors** (`ADK.affK`), then `asMore2`. -/
def asDep (e : UE) : Option Bool := ADK.affK asMore2 e

theorem asDep_ok : UOK asDep := ADK.affK_ok _ asMore2_ok

end AT

namespace AA

/-- The steps of the integration by parts (untrusted): `(G, k)` and the rest. -/
def ibpSteps (P : UE → Option (UE × UE × ℕ)) : ℕ → UE → List (UE × ℕ) × UE
  | 0, e => ([], e)
  | n + 1, e =>
    match P e with
    | none => ([], e)
    | some (G, R, k) =>
      let r := ibpSteps P n (IB.stepRest G R k)
      ((G, k) :: r.1, r.2)

/-- The reading back in `x`: `u ↦ asin L` (`arcU`), `T ↦ √(1 − L²) + i L`, `i ↦ i`, the other
nodes to the nodes they come from (`tauA ∘ bkT`). -/
def rdBack (ac : Bool) (L : UE) (p q : ℚ) : UE → UE
  | .x => AT.arcU ac L
  | .cst c => .cst c
  | .add a b => .add (rdBack ac L p q a) (rdBack ac L p q b)
  | .mul a b => .mul (rdBack ac L p q a) (rdBack ac L p q b)
  | .neg a => .neg (rdBack ac L p q a)
  | .inv a => .inv (rdBack ac L p q a)
  | s =>
    if s = AT.tU then .add (.root 2 (omL L)) (.mul AT.kapU L)
    else if s = AT.kapU then AT.kapU else AT.tauA ac L p q (AT.bkT s)

/-- Cosmetic: products by `1` and sums with `0` removed. -/
def tidy : UE → UE
  | .add a b =>
    match tidy a, tidy b with
    | .cst 0, b' => b'
    | a', .cst 0 => a'
    | a', b' => .add a' b'
  | .mul a b =>
    match tidy a, tidy b with
    | .cst 1, b' => b'
    | a', .cst 1 => a'
    | .cst c, .cst d => .cst (c * d)
    | a', b' => .mul a' b'
  | .neg a => .neg (tidy a)
  | .inv a => .inv (tidy a)
  | e => e

/-- **The proposal** `F` (untrusted). -/
def antiProp (e : UE) : Option UE := do
  let (ac, L, q, p) ← (AT.findArc e).head?
  let rd := AT.aReadA ac L p q e
  if !AT.teOK rd.2 then none
  let eU := ADK.simpC (AT.teRd rd.2)
  let st := ibpSteps IB.PR.prop 4 eU
  if st.1.isEmpty then none
  -- nothing left (a cheap formal test in the Laurent normal form; untrusted gate)
  if !IB.zeroNF (.x :: st.2.nodes) st.2 then none
  let H := st.1.foldl (fun acc gk ↦ UE.add acc (.mul gk.1 (IB.xpow gk.2))) (.cst 0)
  pure (tidy (rdBack ac L p q H))

/-- The proposals: `antiProp e`, and after another square root `n = c √(1 − L²)` of the integrand is
written `± c √(1 − L²)`, `antiProp` of the result with `√(1 − L²)` written back `± n/c` (all
untrusted). -/
def antiProps (e : UE) : List UE :=
  (antiProp e).toList ++ (AT.sgnCands e).flatMap fun (ry : UE × UE) ↦
    match AT.sqRatio ry.1 ry.2 with
    | some c =>
      [c, -c].filterMap fun s ↦
        (antiProp (repl ry.1 (.mul (.cst s) ry.2) e)).map (repl ry.2 (.mul (.cst s⁻¹) ry.1))
    | none => []

/-- **The checked antiderivative**: `F` and the ratio `q` of a146's check (`e = (q F)′`). -/
def asAnti (e : UE) : Option (ℚ × UE) :=
  (antiProps e).findSome? fun F ↦
    (RTX.rtQG RTX.nzE (fun e ↦ RTX.fListD e 1) e F []).map fun q ↦ (q, F)

/-- **The printed antiderivative is one**: `e = (q F)′`. -/
theorem asAnti_eq (e : UE) (q : ℚ) (F : UE) (h : asAnti e = some (q, F))
    {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ := by
  obtain ⟨F', -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨q', hq', h⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have := RTX.rtQG_eq x ρ _ RTX.nzE_sound _ RTX.fListD1_sound e F' [] q' hR hx hq'
  simpa using this

/-- The decision (*elementary* only). -/
def asAntiD (e : UE) : Option Bool := (asAnti e).map fun _ ↦ true

theorem asAntiD_ok : UOK asAntiD := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  obtain ⟨qF, hqF, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
  rw [asAnti_eq e qF.1 qF.2 hqF x ρ hx hR]
  exact hasElementaryIntegral_of_deriv _

end AA

end Uni
