import RischTragerBronstein.Mixed.UnifiedHermiteQ

/-!
# The Hermite steps checked one at a time

`uDecideH` (`UnifiedHermite.lean`) checks all the Hermite steps of a multiple pole at once:
`e = F′ + e'` with `F = ∑ₖ bₖ √a/(T − c)ᵏ`, in the normal forms of the nodes of `e`
(`hermCheck`, `zeroNF`). The normal forms add fractions without a gcd, so the denominators of
`F′` multiply: for a quadruple pole (`√(e³ˣ − eˣ + x²)/(eˣ − 2)⁴`, three steps) the normal form of
`F′ + e'` exceeds the size bound of `nf4` (`big`: 711 × 29 terms against 40000) and the check
fails, although the proposal is right.

Here each step is checked on its own: `e = F₁′ + e₁`, `e₁ = F₂′ + e₂`, …, each `Fᵢ` a single
term `bᵢ √a/(T − c)ᵏ` and `eᵢ` the coefficient after the step, in lowest terms (both proposed by
`stepsS`, the steps of `HM.steps` with the intermediate remainders kept). Each check is
`REL.hermCheck` on the current expression, so the decision on the last remainder is the decision
on `e` (`REL.hermRun_ok` composed along the chain).

* `hermChain D steps e`, **`hermChain_ok`**: correct for every correct `D` and every list of
  steps (proposed by untrusted code);
* `HM.stepsS`, `HM.hermPropS` (untrusted);
* `uDecideHS b`, **`uDecideHS_ok`**, **`uDecideHS_spec`** (the shape of `uDecideS_spec`), the
  remainder decided by `relDHQ b` (`UnifiedHermiteQ.lean`).
-/

set_option linter.unusedSectionVars false

open Polynomial Differential IntermediateField

namespace Uni

open UE

/-- **A chain of Hermite steps**: `(Fᵢ, eᵢ)` with `eᵢ₋₁ = Fᵢ′ + eᵢ` checked at each step
(`REL.hermRun`), `D` on the last remainder; a last remainder `0` gives *elementary*
(`REL.hermE`). -/
def hermChain (D : UE → Option Bool) : List (UE × UE) → UE → Option Bool
  | [] => D
  | [(F, e')] => if e' = .cst 0 then REL.hermE F else REL.hermRun D F e'
  | (F, e') :: p :: rest => REL.hermRun (hermChain D (p :: rest)) F e'

/-- **`hermChain` is correct** for every correct decider and every list of steps. -/
theorem hermChain_ok (D : UE → Option Bool) (hD : UOK D) :
    ∀ L : List (UE × UE), UOK (hermChain D L)
  | [] => hD
  | [(F, e')] => by
    unfold hermChain
    split_ifs
    · exact REL.hermE_ok F
    · exact REL.hermRun_ok D hD F e'
  | (F, e') :: p :: rest => REL.hermRun_ok _ (hermChain_ok D hD (p :: rest)) F e'

/-! ### The proposal (untrusted) -/

namespace HM

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- **The steps with their remainders**: as `steps`, each step `(b, c, k)` with the numerator and
the denominator of the coefficient after it (latest first). -/
def stepsS (A DA : TP) (η : QF) : ℕ → TP → TP → List (QF × ℚ × ℕ × TP × TP) →
    Option (List (QF × ℚ × ℕ × TP × TP))
  | 0, _, _, _ => none
  | fuel + 1, N, D, acc =>
    if (tpTrim N).isEmpty then (if acc.isEmpty then none else some acc) else
    match multPole A N D with
    | none => if acc.isEmpty then none else some acc
    | some (c, m, L) =>
      if η.isZ then none else
      let b := QF.mul (QF.neg L) (QF.mul (QF.ofPoly [((m - 1 : ℕ) : ℚ) * c]) η).inv
      let P := tpAdd (tpMul (tpAdd (tpScale (QF.mul (QF.ofPoly [2]) (qfDer b)) A)
          (tpScale b DA)) [QF.ofPoly [-c], QF.ofPoly [1]])
        (tpScale (QF.neg (QF.mul (QF.ofPoly [2 * ((m - 1 : ℕ) : ℚ)]) (QF.mul b η)))
          (tpMul [QF.zero, QF.ofPoly [1]] A))
      let W := tpMul (tpScale (QF.ofPoly [2]) A) (linPow c m)
      let r := cancelLin [c] (tpAdd (tpMul N W) (tpScale (QF.ofPoly [-1]) (tpMul P D)))
        (tpMul D W)
      let r := cancelA A r.1 r.2
      let r := monicND r.1 r.2
      stepsS A DA η fuel r.1 r.2 ((b, c, m - 1, r.1, r.2) :: acc)

/-- The least common multiple of two polynomials (up to a constant). -/
def lcmQ (p q : CPoly ℚ) : CPoly ℚ :=
  Curves.MT.Front.KS.qdiv (CPoly.mul p q) (Curves.MT.Front.KS.qgcd p q)

/-- **The numerator with one inverse**: `N` (coefficients rational functions of `x`) written
`(L N)/L`, `L` the least common multiple of the denominators of its coefficients. With the
coefficients written one by one (`toE`), each denominator is a factor of its own in the normal
forms of the checks and the sums multiply them: the last check of a quadruple pole took 400 s
in the interpreter, 12 s this way. -/
def numE (T : EE) (N : TP) : EE :=
  let L := N.foldl (fun acc a ↦ lcmQ acc a.den) [1]
  if L = [1] then toE T N else EE.mul (toE T (tpScale (QF.ofPoly L) N)) (EE.inv (eeOfPoly L))

/-- **The proposal of the Hermite steps** (untrusted): as `hermProp`, the list of the steps
`(Fᵢ, eᵢ)`, `Fᵢ = bᵢ √a/(T − c)ᵏ` and `eᵢ` the expression after the step. -/
def hermPropS (e : UE) : Option (List (UE × UE)) :=
  match e.nodes.eraseDups.filter fun s ↦ !s.isExpLog with
  | [.root 2 aU] =>
    let r := UE.root 2 aU
    match toEEt aU, toSEr r e, toEEr r e with
    | some ae, some se, some ey =>
      match (EE.add ae ey).nodesOf with
      | [.exp g] => do
        let T := EE.exp g
        let e01 := se.split ae
        if e01.1 ≠ EE.cst 0 then none
        let nd ← eeToT T e01.2
        let D0 := tpTrim nd.2
        if (tpTrim nd.2).length > 12 then none
        if !(dblGate D0) then none
        let ad ← eeToT T ae
        let gd ← eeToT T g
        let ad2 := tpTrim ad.2
        if ad2.length ≠ 1 then none
        let A := tpScale (tget ad2 0).inv (tpTrim ad.1)
        let g1 := tpTrim gd.1
        let g2 := tpTrim gd.2
        if g1.length > 1 ∨ g2.length ≠ 1 then none
        if A.length > 12 then none
        let η := qfDer (QF.mul (tget g1 0) (tget g2 0).inv)
        let DA := tpAdd (A.map qfDer) (tpMul [QF.zero, η] (tpDeriv A))
        let r0 := cancelLin (rootCands D0) (tpTrim nd.1) D0
        let r0 := cancelA A r0.1 r0.2
        let r0 := monicND r0.1 r0.2
        let acc ← stepsS A DA η 6 r0.1 r0.2 []
        pure (acc.reverse.map fun (t : QF × ℚ × ℕ × TP × TP) ↦
          (ofEEr r (EE.mul (QF.toEE t.1) (EE.mul EE.y (EE.inv (pwLin T t.2.1 t.2.2.1)))),
            if (tpTrim t.2.2.2.1).isEmpty then UE.cst 0 else
            let cE := numE T t.2.2.2.1
            ofEEr r (EE.mul (if t.2.2.2.2 = [QF.ofPoly [1]] then cE
              else EE.mul cE (EE.inv (toE T t.2.2.2.2))) EE.y)))
      | _ => none
    | _, _, _ => none
  | _ => none

end HM

/-! ### The decider -/

/-- **Multiple poles by Hermite steps checked one at a time** (`hermPropS`, `hermChain`), the
remainder decided by `relDHQ b`. -/
def uDecideHS (b e : UE) : Option Bool :=
  (HM.hermPropS e).bind fun L ↦ hermChain (relDHQ b) L e

theorem uDecideHS_ok (b : UE) : UOK (uDecideHS b) := by
  intro e ans h
  obtain ⟨L, -, hL⟩ := Option.bind_eq_some_iff.mp h
  exact hermChain_ok (relDHQ b) (relDHQ_ok b) L e ans hL

/-- **`uDecideHS` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideHS_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (b e : UE)
    (ans : Bool) (h : uDecideHS b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideHS_ok b e ans h Kc E hC hconst x ρ hx hR hG

end Uni
