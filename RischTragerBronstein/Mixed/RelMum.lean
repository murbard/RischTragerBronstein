import RischTragerBronstein.Mixed.UnifiedRelPropE
import RischTragerBronstein.Mixed.ConstPointProp

/-!
# The elementary side over `ℚ`: a principal divisor given by a Mumford pair (a108)

On `θ² = A(t)`, `t = exp(x)`, `A ∈ ℚ[t]`, a pole orbit `S_T(t) = 0` (irreducible over `ℚ`, of any
degree, its splitting field never built) whose points carry the ordinates `θ = Y₀(t)`, `Y₀ ∈ ℚ[t]`
(`A ≡ Y₀²` modulo `S_T`: the divisor of the orbit is the Mumford pair `(S_T, Y₀)`, defined over
`ℚ`). A function `U = p + q θ` vanishing on that divisor is found by linear algebra over `ℚ`:
`p + q Y₀ ≡ 0` modulo `S_T` (`deg S_T` equations), with the degree conditions at infinity of
a105's `searchU` (`rowsInf`). Then `½ (U′/U − Ū′/Ū) = W θ`, the constant `c` and the remainder
are proposed by `RelPE.propU` (with no rational pole, `c` is solved for), and everything is
checked by `REL.relCheck` (normal forms reduced by the relation of the radical): this file is
**untrusted** up to `relPropM`; `uDecideRelM` runs `relE` / `relRun` on the proposals and
**`uDecideRelM_ok`** is the proof of `uDecideRelE_ok`.

This is the principality test over `ℚ` of the brief: the class of the orbit is principal (`U`
exists, checked) without the points of the orbit, so *elementary* is answered where the field of
the poles has degree beyond the cap of `uDecideCE` (`v⁴ + v + 1`: degree 24).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace RelPM

open PellManin.Fast UE RelP RelPE

/-- A polynomial with constant coefficients as a polynomial over `ℚ(x)`. -/
def kOfQ (c : CPoly ℚ) : KP := ktrim (c.map fQ)

/-- A polynomial over `ℚ(x)` with constant coefficients, over `ℚ`. -/
def qOfK (p : KP) : Option (CPoly ℚ) :=
  p.mapM fun a ↦ if fz a then some 0 else if isCst a then some (cstOf a) else none

/-- A square root of `A` modulo `S` (untrusted: a root of `X² − A(θ)` in `ℚ[θ]/(S)`, never
adjoined). -/
def sqrtMod (S A : CPoly ℚ) : Option (CPoly ℚ) :=
  if h : CPoly.Kron.irredQ S = true then
    let st : Sup.PF.St := ⟨S, h, []⟩
    let a := CPoly.trim (CPoly.divMod A S).2
    match Sup.PP.adjoinOne 0 st [CPoly.smul (-1) a, [], [1]] with
    | some st' => if st'.M == S then st'.els.getLast? else none
    | none => none
  else none

/-- The equations `p + q Y₀ ≡ 0` modulo `S` (the coefficients of the remainder). -/
def rowsOrb (S Y0 : CPoly ℚ) (dp dq : ℕ) : List (List FR) :=
  let k := (CPoly.trim S).length - 1
  let red : CPoly ℚ → CPoly ℚ := fun c ↦ (CPoly.divMod c S).2
  let colsP : List (CPoly ℚ) := (List.range (dp + 1)).map fun i ↦
    red ((List.replicate i (0 : ℚ)) ++ [1])
  let colsQ : List (CPoly ℚ) := (List.range (dq + 1)).map fun i ↦
    red (CPoly.mul ((List.replicate i (0 : ℚ)) ++ [1]) Y0)
  (List.range k).map fun j ↦ (colsP ++ colsQ).map fun c ↦ fQ (c.getD j 0)

/-- `p` with the factor `S` taken out as often as it divides. -/
def stripK (S : KP) : ℕ → KP → KP
  | 0, p => p
  | n + 1, p =>
    let qr := kdivmod p S
    if qr.2.isEmpty then stripK S n qr.1 else p

/-- (`RelPE.tryU` with the norm allowed to contain the orbit `S_K`.) The constants `c`, the remainders `G = (e₁ − 2 c W) A` and `B` with `(B θ)′ = G/θ` when
found, for `U = p + q θ`. With poles, `c` is read at the first pole; without, `c` and `B` are
solved together, else `c` is the ratio of the leading or of the trailing coefficients. -/
def tryUM (SK : KP) (b' : FR) (A : KP) (e1 : Kt) (cs : List FR) (p q : KP) : List (ℚ × Kt × Option Kt) :=
  if q.isEmpty then [] else
  let n := ksub (kmul p p) (kmul A (kmul q q))
  if n.isEmpty then [] else
  if 1 < (stripRoot zero n.length (stripK SK n.length n)).length then [] else
  let Wn := kadd (kscale (fQ 2) (kmul A (ksub (kmul p (kD b' q)) (kmul (kD b' p) q))))
    (kmul (kmul p q) (kD b' A))
  if Wn.isEmpty then [] else
  -- `2 W`
  let V := tmk Wn (kmul A n)
  let rem : ℚ → Kt := fun c ↦ tmul (tadd e1 (tneg (tmul (tOfK [fQ c]) V))) (tOfK A)
  let withB : ℚ → List (ℚ × Kt × Option Kt) := fun c ↦
    let G := rem c
    if !(G.2.dropLast.all fz) then [] else
      if G.1.isEmpty then [(c, G, none)] else
        [(c, G, ((solveB b' A G []).filter fun r ↦ !r.1.1.isEmpty).map (·.1))]
  match tinv V with
  | none => []
  | some Vi =>
    let rho := tmul e1 Vi
    match cs.head? with
    | some c1 =>
      let dv := keval rho.2 c1
      if fz dv then [] else
        let cv := fdiv (keval rho.1 c1) dv
        if isCst cv && !fz cv then withB (cstOf cv) else []
    | none =>
      match (solveB b' A (tmul e1 (tOfK A)) [tmul V (tOfK A)]).filter
          fun r ↦ r.2.headD 0 != 0 with
      | some r =>
        let c := r.2.headD 0
        let G := rem c
        [(c, G, if G.1.isEmpty || r.1.1.isEmpty then none else some r.1)]
      | none =>
        let cands : List FR :=
          (if rho.1.length = rho.2.length then
            [fdiv (rho.1.getLastD zero) (rho.2.getLastD fone)] else []) ++
          (if fz (rho.2.headD zero) then [] else [fdiv (rho.1.headD zero) (rho.2.headD fone)])
        ((cands.filter fun cv ↦ isCst cv && !fz cv).map cstOf).eraseDups.flatMap fun c ↦
          let G := rem c
          if G.2.dropLast.all fz then [(c, G, none)] else []

/-- (`RelPE.propU` with `tryUM`.) The proposals from `U = p + q θ`: the logarithmic terms, the remainder, and `F = B θ` when
the remainder is `F′`. -/
def propUM (SK : KP) (T R : UE) (b' : FR) (A : KP) (e1 : Kt) (cs : List FR) (v : List FR) (dp : ℕ) :
    List (List (ℚ × UE) × UE × Option UE) :=
  let s := sclFR v
  let p := ktrim ((v.take (dp + 1)).map (fmul s))
  let q := ktrim ((v.drop (dp + 1)).map (fmul s))
  -- the sign: the leading coefficient of `q` positive
  let sg := if lead (q.getLastD fone).1 < 0 then fQ (-1) else fone
  let p := kscale sg p
  let q := kscale sg q
  (tryUM SK b' A e1 cs p q).map fun r ↦
    let pU := kpU T p
    let qR := if q == [fone] then R else UE.mul (kpU T q) R
    let Ls : List (ℚ × UE) := [(r.1, .add pU qR), (-r.1, .add pU (.neg qR))]
    if r.2.1.1.isEmpty then (Ls, UE.cst 0, none)
    else (Ls, UE.mul (ktU T r.2.1) (.inv R), r.2.2.map fun B ↦ UE.mul (ktU T B) R)

/-- The search for `U` vanishing on the orbit `(S, ±Y₀)` (the divisor once), the degrees as in
`searchU`. -/
def searchM (T R : UE) (b' : FR) (A : KP) (e1 : Kt) (S Y0 : CPoly ℚ) : List Prop3 :=
  let dA : ℕ := A.length - 1
  let g : ℕ := dA / 2
  let s0 : Option FR := if dA % 2 = 0 then fsqrt (A.getLastD zero) else none
  let M : ℕ := (CPoly.trim S).length - 1
  let trySys : ℕ → ℕ → List (List FR) → List Prop3 :=
    fun dp dq rows ↦
      if 16 < dp + dq + 2 then [] else
        (nullFR (dp + dq + 2) rows).flatMap fun v ↦ propUM (kOfQ S) T R b' A e1 [] v dp
  let sys : List (Unit → List Prop3) :=
    if 12 < M then []
    else if dA % 2 = 1 then
      if M < dA then [] else
        [fun _ ↦ trySys (M / 2) ((M - dA) / 2) (rowsOrb S Y0 (M / 2) ((M - dA) / 2))]
    else
      let d0 := max g ((M + 1) / 2)
      [d0, d0 + 1].flatMap fun (d : ℕ) ↦
        let dq := d - g
        if 2 * d = M then [fun _ ↦ trySys d dq (rowsOrb S Y0 d dq)]
        else match s0 with
          | none => []
          | some s => [s, fneg s].map fun (sg : FR) ↦ fun _ ↦
            trySys d dq (rowsOrb S Y0 d dq ++ rowsInf A g d dq sg ((M : ℤ) - d + 1) d)
  (sys.foldl (fun (st : Option Prop3) (th : Unit → List Prop3) ↦
    if st.isSome then st else (th ()).find? good) none).toList

/-- **The proposals** (untrusted): for each irreducible factor of degree at least 2 of the
denominator of `e₁ A` with a square root of `A` modulo it, the logarithmic terms and the
remainder of the first `U` found. -/
def relPropM (e : UE) : List Prop3 :=
  let nd := e.nodes.eraseDups
  if nd.length ≠ 2 then [] else
  match nd.find? (fun n ↦ match n with
    | .root 2 _ => true
    | _ => false), nd.find? (fun n ↦ match n with
    | .exp _ => true
    | _ => false) with
  | some (.root k aU), some (.exp b) =>
    let R := UE.root k aU
    let T := UE.exp b
    let r : Option (List Prop3) := do
      let bp ← polyOf b
      let b' ← ofQ ((bp.drop 1).zip (List.range bp.length) |>.map fun a ↦ a.1 * (a.2 + 1)) [1]
      if fz b' then none
      let Ae ← ev2 T .x [] aU
      if !(Ae.1.2 == [fone]) then none
      let A := Ae.1.1
      if A.length < 4 then none
      let Aq ← qOfK A
      let ev ← ev2 T R A e
      if !ev.1.1.isEmpty || ev.2.1.isEmpty then none
      let e1 := ev.2
      let eA := tmul e1 (tOfK A)
      let den ← qOfK eA.2
      let facs ← ZFB.factorZB (NFC.toZP (CPoly.trim den))
      let facsQ : List (CPoly ℚ) := facs.map fun Fz ↦ CPoly.trim (Fz.map fun a : ℤ ↦ (a : ℚ))
      pure (((facsQ.filter fun S ↦ 3 ≤ S.length).filterMap fun S ↦
        (sqrtMod S Aq).map fun Y0 ↦ (S, Y0)).flatMap fun SY ↦
          searchM T R b' A e1 SY.1 SY.2)
    r.getD []
  | _, _ => []

end RelPM

/-! ### The decider -/

open REL

/-- **The relation case on a Mumford pair**: the proposals of `relPropM` in turn, each checked;
*elementary* when the remainder is `0` (`relE`), else the decision of `dF D` on the remainder. -/
def uDecideRelM (D : UE → Option Bool) (e : UE) : Option Bool :=
  (RelPM.relPropM e).findSome? fun p ↦
    if p.2.1 = UE.cst 0 then relE p.1 e else relRun (dF D p.2.2) p.1 p.2.1 e

/-- **`uDecideRelM` is correct** for every correct decider of the remainder. -/
theorem uDecideRelM_ok (D : UE → Option Bool) (hD : UOK D) : UOK (uDecideRelM D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold uDecideRelM at h
  obtain ⟨p, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with h0
  · exact relE_spec p.1 e ans h x ρ hx hR
  · exact relRun_ok _ (dF_ok D hD p.2.2) p.1 p.2.1 e ans h K' F' hC hc x ρ hx hR hG

/-- **The relation case on a Mumford pair with the tool's deciders of the remainder**. -/
def uDecideRelMX (e : UE) : Option Bool := uDecideRelM relDE e

theorem uDecideRelMX_ok : UOK uDecideRelMX := uDecideRelM_ok _ relDE_ok

/-- **`uDecideRelMX` is correct** (the shape of `uDecideS_spec`). -/
theorem uDecideRelMX_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E] (e : UE)
    (ans : Bool) (h : uDecideRelMX e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : UE.Realizes x ρ e) (hG : UE.Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideRelMX_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
