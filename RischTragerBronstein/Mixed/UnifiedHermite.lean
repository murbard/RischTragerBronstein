import RischTragerBronstein.Mixed.UnifiedSqrtBranchL
import RischTragerBronstein.Mixed.UnifiedSqrtEvenW
import RischTragerBronstein.Mixed.UnifiedRelExact

/-!
# A Hermite step: multiple poles of the coefficient of a square root over an exponential

The deciders with poles (`kxDecide…`) take simple poles. For `e = e₁(t) √a`, `t = exp(g)`, with
a pole of order `m ≥ 2` of `e₁` at a constant `t = c ≠ 0` where `a(c) ≠ 0`
(`√(e³ˣ + x e²ˣ − 2x eˣ)/(eˣ − 2)²`), the function `F = b √a/(t − c)^(m−1)`,
`b = −L/((m − 1) η c)` (`L` the leading coefficient of `e₁` at `c`, `η = g′`), has a derivative
with the same leading term, so `e − F′` has a pole of order at most `m − 1` there; repeated, the
remainder `e'` has simple poles only. `e` and `e'` differ by a derivative, so one has an
elementary integral iff the other has.

* `REL.hermCheck e F e'`: the nodes of `F` and `e'` among those of `e`, and `e = F′ + e'` in the
  normal forms of the nodes of `e` (the symbolic derivative `dUE`, then `zeroNF`);
  **`REL.hermCheck_iff`**; `REL.hermRun D F e'` (`D` on `e'` under the check),
  **`REL.hermRun_ok`**.
* `hermProp` (untrusted): `F` and `e'` (the coefficient in lowest terms) by the steps above over
  `ℚ(x)[t]` (`TW`); `none` when `e₁` has no multiple pole at a constant.
* `REL.hermE F` (the remainder `0`: *elementary*), **`REL.hermE_ok`**.
* `relDH b`: the deciders of `e'` (`uDecideBrPAL`, `uDecideSPAW`, `uDecideBr`); `uDecideH b`,
  **`uDecideH_ok`**, **`uDecideH_spec`** (the shape of `uDecideS_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace REL

open LD AX RTX

/-- **The check of a Hermite step**: the nodes of `F` and of `e'` among those of `e`, and
`e = F′ + e'` in the normal forms of the nodes of `e`. -/
def hermCheck (e F e' : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && e'.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    match dUE F with
    | some dF => zeroNF e (.add e (.neg (.add dF e')))
    | none => false

/-- **Under the check, `e` and `e'` differ by a derivative.** -/
theorem hermCheck_iff {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F e' : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (h : hermCheck e F e' = true) :
    (HasElementaryIntegral (UE.val x ρ e) ↔ HasElementaryIntegral (UE.val x ρ e')) ∧
      Realizes x ρ e' := by
  unfold hermCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hF, hn'⟩, hm⟩ := h
  split at hm
  · next dF hd =>
    have h0 := zeroNF_val x ρ e _ hR hx hm
    have hdv := dUE_val x ρ hR hx F dF hF hd
    have heq : UE.val x ρ e = (UE.val x ρ F)′ + UE.val x ρ e' := by
      rw [← hdv]
      simp only [UE.val] at h0
      linear_combination h0
    refine ⟨⟨fun he ↦ ?_, fun he ↦ ?_⟩, realizes_of_sub x ρ hn' hR⟩
    · have : UE.val x ρ e' = UE.val x ρ e - (UE.val x ρ F)′ := by rw [heq]; ring
      rw [this]
      exact he.sub (hasElementaryIntegral_of_deriv _)
    · rw [heq]
      exact (hasElementaryIntegral_of_deriv _).add he
  · simp at hm

/-- **The decision of `D` on the remainder of a Hermite step**, after the check; the nodes of
`e` are those of `e'` (the field generated is the same). -/
def hermRun (D : UE → Option Bool) (F e' e : UE) : Option Bool :=
  if hermCheck e F e' = true ∧ (e.nodes.all fun n ↦ decide (n ∈ e'.nodes)) = true then D e'
  else none

/-- **`hermRun` is correct** for every correct decider `D` (the shape `UOK`). -/
theorem hermRun_ok (D : UE → Option Bool) (hD : UOK D) (F e' : UE) : UOK (hermRun D F e') := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold hermRun at h
  split_ifs at h with hcnd
  obtain ⟨hck, hn⟩ := hcnd
  simp only [List.all_eq_true, decide_eq_true_eq] at hn
  obtain ⟨hiff, hR'⟩ := hermCheck_iff x ρ e F e' hR hx hck
  have hG' : Gen K' x ρ e' := fun z ↦
    IntermediateField.adjoin.mono K' _ _
      (Set.insert_subset_insert (Set.image_mono fun t ht ↦ hn t ht)) (hG z)
  rw [hiff]
  exact hD e' ans h K' F' hC hc x ρ hx hR' hG'

/-- **The remainder `0`**: `e = F′` under the check, so `e` has an elementary integral. -/
def hermE (F e : UE) : Option Bool := if hermCheck e F (.cst 0) = true then some true else none

theorem hermE_ok (F : UE) : UOK (hermE F) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ _ _ x ρ hx hR _
  unfold hermE at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
  rw [(hermCheck_iff x ρ e F _ hR hx hc).1]
  have : UE.val x ρ (.cst 0) = (0 : F')′ := by simp [UE.val]
  rw [this]
  exact hasElementaryIntegral_of_deriv _

end REL

/-! ### The proposal (untrusted) -/

namespace HM

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE TW

/-- The derivative of a rational function of `x`. -/
def qfDer (a : QF) : QF :=
  QF.mk' (CPoly.add (CPoly.mul (CPoly.deriv a.num) a.den) (CPoly.neg (CPoly.mul a.num
    (CPoly.deriv a.den)))) (CPoly.mul a.den a.den)

/-- The value at `T = c`. -/
def tpEval (P : TP) (c : ℚ) : QF :=
  P.foldr (fun a acc ↦ QF.add a (QF.mul acc (QF.ofPoly [c]))) QF.zero

/-- The order at `T = c` and the cofactor. -/
def ordAt (c : ℚ) : ℕ → TP → ℕ × TP
  | 0, P => (0, P)
  | fuel + 1, P =>
    let P := tpTrim P
    if P.isEmpty then (0, P)
    else if (tpEval P c).isZ then
      let r := ordAt c fuel (tpDivMod P [QF.ofPoly [-c], QF.ofPoly [1]]).1
      (r.1 + 1, r.2)
    else (0, P)

/-- `(T − c)ᵏ`. -/
def linPow (c : ℚ) : ℕ → TP
  | 0 => [QF.ofPoly [1]]
  | k + 1 => tpMul [QF.ofPoly [-c], QF.ofPoly [1]] (linPow c k)

/-- `D` monic. -/
def monicND (N D : TP) : TP × TP :=
  let D := tpTrim D
  let lc := (tget D (D.length - 1)).inv
  (tpScale lc (tpTrim N), tpScale lc D)

/-- The common factors `T − c` (`c` in `cs`) of `N` and `D` divided out (exact divisions by
linear factors, no gcd). -/
def cancelLin (cs : List ℚ) (N D : TP) : TP × TP :=
  cs.foldl (fun (nd : TP × TP) c ↦
    (List.range (nd.2.length + 1)).foldl (fun (nd : TP × TP) _ ↦
      if !(tpTrim nd.1).isEmpty && (tpEval nd.1 c).isZ && (tpEval nd.2 c).isZ then
        ((tpDivMod nd.1 [QF.ofPoly [-c], QF.ofPoly [1]]).1,
          (tpDivMod nd.2 [QF.ofPoly [-c], QF.ofPoly [1]]).1)
      else nd) nd) (N, D)

/-- The common factors `A` of `N` and `D` divided out (exact divisions by `A`, no gcd). -/
def cancelA (A N D : TP) : TP × TP :=
  (List.range (D.length / max 1 (A.length - 1) + 1)).foldl (fun (nd : TP × TP) _ ↦
    if (tpTrim nd.1).isEmpty then nd else
    let qn := tpDivMod nd.1 A
    let qd := tpDivMod nd.2 A
    if (tpTrim qn.2).isEmpty && (tpTrim qd.2).isEmpty then (qn.1, qd.1) else nd) (N, D)

/-- The constants of `ptCands` (nonzero) where the denominator vanishes at `x = 7/13`, or all of
them when a coefficient has a pole there (the candidates of `cancelLin`). -/
def rootCands (D : TP) : List ℚ :=
  let x0 : ℚ := 7 / 13
  let ev (p : CPoly ℚ) : ℚ := p.foldr (fun a acc ↦ a + acc * x0) 0
  if D.any fun a ↦ ev a.den == 0 then ptCands.filter (· != 0) else
  let Dq : List ℚ := D.map fun a ↦ ev a.num / ev a.den
  ptCands.filter fun c ↦ c != 0 && Dq.foldr (fun a acc ↦ a + acc * c) 0 == 0

/-- `(T − c)ᵏ` as an expression. -/
def pwLin (T : EE) (c : ℚ) : ℕ → EE
  | 0 => EE.cst 1
  | k + 1 => EE.mul (EE.add T (EE.cst (-c))) (pwLin T c k)

/-- A polynomial in `T` as an expression (Horner). -/
def toE (T : EE) (P : TP) : EE :=
  match (P.map QF.toEE).reverse with
  | [] => EE.cst 0
  | c :: rest => rest.foldl (fun acc c' ↦
      if c' = EE.cst 0 then EE.mul T acc else EE.add c' (EE.mul T acc)) c

/-- The gate (cheap): the denominator at `x = 7/13` has a double root at a nonzero constant of
`ptCands` (necessary for a double root over `ℚ(x)`); `true` when a coefficient has a pole
there. -/
def dblGate (D : TP) : Bool :=
  let x0 : ℚ := 7 / 13
  let ev (p : CPoly ℚ) : ℚ := p.foldr (fun a acc ↦ a + acc * x0) 0
  if D.any fun a ↦ ev a.den == 0 then true else
  let Dq : List ℚ := D.map fun a ↦ ev a.num / ev a.den
  let Dq' : List ℚ := (Dq.zipIdx.drop 1).map fun (ci : ℚ × ℕ) ↦ (ci.2 : ℚ) * ci.1
  let evT (P : List ℚ) (c : ℚ) : ℚ := P.foldr (fun a acc ↦ a + acc * c) 0
  ptCands.any fun c ↦ c != 0 && evT Dq c == 0 && evT Dq' c == 0

/-- A multiple pole of `N/D` at a nonzero constant of `ptCands` where `A` does not vanish: the
constant, the order `m ≥ 2`, the leading coefficient. -/
def multPole (A N D : TP) : Option (ℚ × ℕ × QF) :=
  ptCands.findSome? fun c ↦
    if c = 0 then none
    else if !(tpEval D c).isZ then none
    else if (tpEval A c).isZ then none
    else
      let oD := ordAt c (D.length + 1) D
      let oN := ordAt c (N.length + 1) N
      if oD.1 ≥ oN.1 + 2 then
        some (c, oD.1 - oN.1, QF.mul (tpEval oN.2 c) (tpEval oD.2 c).inv)
      else none

/-- **The steps**: from `e₁ = N/D`, the terms `(b, c, k)` of `F = ∑ b √a/(T − c)ᵏ` and the
remainder `N'/D'` with simple poles. -/
def steps (A DA : TP) (η : QF) : ℕ → TP → TP → List (QF × ℚ × ℕ) →
    Option (TP × TP × List (QF × ℚ × ℕ))
  | 0, _, _, _ => none
  | fuel + 1, N, D, acc =>
    if (tpTrim N).isEmpty then (if acc.isEmpty then none else some (N, D, acc)) else
    match multPole A N D with
    | none => if acc.isEmpty then none else some (N, D, acc)
    | some (c, m, L) =>
      if η.isZ then none else
      -- `b = −L/((m − 1) η c)`
      let b := QF.mul (QF.neg L) (QF.mul (QF.ofPoly [((m - 1 : ℕ) : ℚ) * c]) η).inv
      -- `F′/√a = P/(2A (T − c)^m)`, `P = (2A b′ + b DA)(T − c) − 2(m − 1) b η T A`
      let P := tpAdd (tpMul (tpAdd (tpScale (QF.mul (QF.ofPoly [2]) (qfDer b)) A)
          (tpScale b DA)) [QF.ofPoly [-c], QF.ofPoly [1]])
        (tpScale (QF.neg (QF.mul (QF.ofPoly [2 * ((m - 1 : ℕ) : ℚ)]) (QF.mul b η)))
          (tpMul [QF.zero, QF.ofPoly [1]] A))
      let W := tpMul (tpScale (QF.ofPoly [2]) A) (linPow c m)
      -- the common factors of the new numerator and denominator divide `2A (T − c)^m` (the old
      -- ones are divided out): `T − c` and `A`
      let r := cancelLin [c] (tpAdd (tpMul N W) (tpScale (QF.ofPoly [-1]) (tpMul P D)))
        (tpMul D W)
      let r := cancelA A r.1 r.2
      let r := monicND r.1 r.2
      steps A DA η fuel r.1 r.2 ((b, c, m - 1) :: acc)

/-- **The proposal of a Hermite step** (untrusted): `e` with the one node `√a` over one
exponential `T = exp g`, `e = e₁ √a`, `e₁` with a multiple pole at a constant; the function
`F` and the remainder `e'` (its coefficient in lowest terms), checked by `hermCheck`. -/
def hermProp (e : UE) : Option (UE × UE) :=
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
        -- the gate: a double root of the denominator at a nonzero constant (no gcd before it)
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
        let (N, D, acc) ← steps A DA η 6 r0.1 r0.2 []
        let FE : EE := acc.foldl (fun s t ↦
          EE.add s (EE.mul (QF.toEE t.1) (EE.mul EE.y (EE.inv (pwLin T t.2.1 t.2.2)))))
          (EE.cst 0)
        if (tpTrim N).isEmpty then pure (ofEEr r FE, UE.cst 0) else
        let e1E : EE := if D = [QF.ofPoly [1]] then toE T N
          else EE.mul (toE T N) (EE.inv (toE T D))
        pure (ofEEr r FE, ofEEr r (EE.mul e1E EE.y))
      | _ => none
    | _, _, _ => none
  | _ => none

end HM

/-! ### The decider -/

/-- The deciders of the remainder: `uDecideBrPAL` (poles, odd degree: a squared residue that is
not constant, or the certificates at a branch point), `uDecideSPAW` (poles, then without pole),
`uDecideBr` (a branch point above `T = 0`, without pole). -/
def relDH (b e : UE) : Option Bool :=
  ((uDecideBrPAL b e).orElse fun _ ↦ uDecideSPAW e).orElse fun _ ↦ uDecideBr b e

theorem relDH_ok (b : UE) : UOK (relDH b) := by
  refine UOK.orElse (UOK.orElse ?_ ?_) ?_
  · exact fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideBrPAL_spec b e ans h hC hc x ρ hx hR hG
  · exact fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideSPAW_spec e ans h hC hc x ρ hx hR hG
  · exact fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
      uDecideBr_spec b e ans h hC hc x ρ hx hR hG

/-- **Multiple poles by a Hermite step**: the proposal `hermProp`, checked by `hermCheck`, and
`relDH b` on the remainder. -/
def uDecideH (b e : UE) : Option Bool :=
  (HM.hermProp e).bind fun p ↦
    (REL.hermE p.1 e).orElse fun _ ↦ REL.hermRun (relDH b) p.1 p.2 e

theorem uDecideH_ok (b : UE) : UOK (uDecideH b) := by
  intro e ans h
  obtain ⟨p, -, hp⟩ := Option.bind_eq_some_iff.mp h
  rcases orElse_some_T hp with hp | hp
  · exact REL.hermE_ok p.1 e ans hp
  · exact REL.hermRun_ok (relDH b) (relDH_ok b) p.1 p.2 e ans hp

/-- **`uDecideH` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideH_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (b e : UE)
    (ans : Bool) (h : uDecideH b e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideH_ok b e ans h Kc E hC hconst x ρ hx hR hG

end Uni
