import RischTragerBronstein.CLI.NK193
import RischTragerBronstein.CLI.NK219
import RischTragerBronstein.CLI.Eig193
import RischTragerBronstein.Mixed.Where202

/-!
# (a202) `where` curves: `Q(y) = log x` read in `y`; eigen-terms on a radical curve; a gate

* `a202LogSwapText`: a curve `c log x = F(y)` (`y³ + y = log x`) read in the variable `y`
  (`Uni.LS202.lsDecideD_spec`), the reading decided by the reference function `refTextE`;
  `a202NKText`: a193's `a193NKText` first, this reading when a193 refuses.
* `a202RadEigText`: a `where` curve `yⁿ = G(x)` read as `y = root(G, n)` and decided by the
  eigenfunction deciders of a193 (`Uni.radDecideD_spec` with `Uni.uDecideEigRed_correct`,
  `Uni.uDecideEigMix_correct`); before the general curve integrator, which does not end on
  `y³ where y⁶ = x²(x + 1)³`.
* `a202TowerGate`: one root over a tower of at least two exponentials and logarithms (the inputs
  that `rtb --ref`/`--nocert` run under a budget, `Main.lean`).
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- (a202) **An expression `F(y) + c log x`** (`F` a polynomial in the curve variable `y`, `c`
rational): `(F, c)`; `none` otherwise. Not trusted: it only reads the equation of the curve,
whose reading is stated in the answer. -/
def PE.a202LinLog : PE → Option (CPoly ℚ × ℚ)
  | .num q => some ([q], 0)
  | .root 0 .x => some ([0, 1], 0)
  | .log .x => some ([], 1)
  | .inv (.num q) => if q = 0 then none else some ([1 / q], 0)
  | .add a b => do
    let (p, c) ← a.a202LinLog
    let (q, d) ← b.a202LinLog
    pure (CPoly.add p q, c + d)
  | .neg a => do
    let (p, c) ← a.a202LinLog
    pure (CPoly.neg p, -c)
  | .mul a b => do
    let (p, c) ← a.a202LinLog
    let (q, d) ← b.a202LinLog
    if c = 0 ∧ d = 0 then pure (CPoly.mul p q, 0)
    else if c = 0 ∧ (CPoly.trim p).length ≤ 1 then
      pure (CPoly.smul (p.getD 0 0) q, p.getD 0 0 * d)
    else if d = 0 ∧ (CPoly.trim q).length ≤ 1 then
      pure (CPoly.smul (q.getD 0 0) p, q.getD 0 0 * c)
    else none
  | _ => none

/-- (a202) The integrand in `x`, `y` and `log x` as an expression `EE` (`Uni.LS202.evL`). -/
def PE.a202EE : PE → Option EE
  | .x => some .x
  | .num q => some (.cst q)
  | .add a b => do pure (.add (← a.a202EE) (← b.a202EE))
  | .mul a b => do pure (.mul (← a.a202EE) (← b.a202EE))
  | .neg a => do pure (.neg (← a.a202EE))
  | .inv a => do pure (.inv (← a.a202EE))
  | .root 0 .x => some .y
  | .log .x => some (.log .x)
  | _ => none

/-- (a232) **The antiderivative of a reading that is an expression in exponentials and
logarithms**: when the answer `r` of the reference function is *elementary* without
antiderivative and the total integrator `Front.integrateTF` answers on the tree of `pe`
(`lineTotal`: `integrateTF_some`, and `integrateTF_some_nat` in any field in which the nodes are
exponentials and logarithms of their arguments), its answer `elementary; tower: …` with its
certificate line replaces the line `elementary`; the lines of `r` are kept. Nothing is searched:
the integrator is total on the certified class, and `r` is returned unchanged outside it. -/
def a232TowerAnti (pe : PE) (r : List String) : List String :=
  if !r.contains "elementary" || r.any (fun (l : String) ↦
      l.startsWith "[certified: decision and antiderivative" ||
      l.startsWith "[certified antiderivative") then r
  else
    match pe.toEE.bind fun e ↦ lineTotal e true with
    | some (l0 :: ls) =>
      if l0.startsWith "elementary" then
        r.flatMap fun (l : String) ↦
          if l == "elementary" then
            "elementary; antiderivative of the reading, in the variable written x; tower:" :: ls
          else [l]
      else r
    | _ => r

/-- (a202) **A curve `log x = Q(y)` read in the variable `y`** (`1/(x*y) where y^3 + y =
log(x)`): `x = exp(Q(y))`, `dx/dy = exp(Q(y)) Q′(y)`; the integrand times `dx/dy`, an expression
in `u = y` (written `x`) and `exp(Q(u))`, is the reading `Uni.LS202.lsRead` (checked: the parsed
expression handed to `refTextE` is the reading itself), decided by the reference function
`refTextE` (every decider of which is correct for every realization of the expression); by
`Uni.LS202.lsDecideD_spec` the decision holds on the curve. `Q` of degree at least 2. `none`
when the input is not of this form or `refTextE` gives no decision. -/
def a202LogSwapText (s : String) (search : Bool := true) (cert : Bool := true)
    (bud : Option A161Bud := none) : Option (List String) :=
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr => do
        let (F, c) ← (PE.add pl (.neg pr)).a202LinLog
        if c = 0 then none
        let Q := CPoly.trim (CPoly.smul (-1 / c) F)
        if Q.length < 3 then none
        let e ← pe.a202EE
        let ue ← Uni.LS202.lsRead Q e
        let pe' := ueToPE ue
        if pe'.toUE != some ue then none
        let r := refTextE (.ok pe') search cert bud
        if !(r.any fun (l : String) ↦ l.startsWith "elementary" ||
            l.startsWith "not elementary") then none
        let r := a232TowerAnti pe' r
        let Qs := polyStr Q
        let dQs := polyStr (CPoly.trim (CPoly.deriv Q))
        -- (a292) `Uni.LS202.lsDecideD` of the decider named by the tag, run again with the
        -- typed equation checked (`a292Ls`, `a292Ls_spec`): the reading proved
        let pl292 : Option String :=
          match pl.a202EE, pr.a202EE, a292Which pe' r, a292Verdict r with
          | some Lh, some Rh, some d, some b =>
            if a292Ls d Q e Lh Rh == some b then
              some (a292Proved "Uni.LS202.lsDecideD" ("RTB.CLI.a292Ls_spec: " ++
                "Uni.CT292.lsDecide_typed, Uni.LS202.lsDecideD_spec; the expression is " ++
                "dx/dy times the integrand, for the derivation (dx/dy) d/dx, log x valued " ++
                "by a logarithm of x") d.name "x, a logarithm of x and y")
            else none
          | _, _, _, _ => none
        match pl292 with
        | some l292 =>
          pure ((s!"read in the variable y (written x below): the curve is log(x) = {Qs} " ++
            s!"in y, so x = exp({Qs}) and dx/dy = exp({Qs})*({dQs}); the integrand times " ++
            "dx/dy") :: l292 :: r)
        | none =>
        pure ((s!"read in the variable y (written x below): the curve is log(x) = {Qs} in y, " ++
          s!"so x = exp({Qs}) and dx/dy = exp({Qs})*({dQs}); the integrand times dx/dy " ++
          "(Uni.LS202.lsDecideD_spec: for the derivation (dx/dy) d/dx, y has derivative 1 " ++
          "and x is the exponential of Q(y); every model of the curve, a differential field " ++
          "generated over its constants by x, log x and y, realizes this expression, and the " ++
          "decision below is the decision for this expression: " ++
          a272CurveHolds "Uni.LS202.lsDecideD_spec, hasElementaryIntegral_rescale_iff" ++
          ")") :: r)
      | _, _, _ => none
    | _ => none
  | _ => none

/-- (a202) **a193's non-Kummer route, then the reading in `y`**: the answer of `a193NKText`
when it decides; when it refuses, the reading of `a202LogSwapText` if it decides, else a193's
refusal. -/
def a202NKText (s : String) (search : Bool := true) (cert : Bool := true)
    (bud : Option A161Bud := none) (lim : Bool := false) : Option (List String) :=
  match a219NKText s lim with
  | some r =>
    if r.any (fun (l : String) ↦ l.startsWith "elementary" || l.startsWith "not elementary")
    then some r
    else some ((a202LogSwapText s search cert bud).getD r)
  | none => none

/-- (a202) **A radical curve `yⁿ = G(x)` decided by the eigenfunction deciders of a193**
(`y^3 where y^6 = x^2*(x+1)^3`): the reading `y = root(G, n)` (`Uni.radRead`), then
`Uni.radDecideD Uni.uDecideEigRed` or `Uni.radDecideD (Uni.uDecideEigMix 6)`: the values of
verified functions, correct on the curve by `Uni.radDecideD_spec` (`Uni.uDecideEigRed_correct`,
`Uni.uDecideEigMix_correct`). As `a193EigRedText`: only on a radicand that is not squarefree and
where `Uni.uDecideEigSum` gives no answer. `none` otherwise. -/
def a202RadEigText (s : String) : Option (List String) := do
  let (_, Fq, e) ← whereParts s
  let (n, sh, p) ← Uni.radFind Fq
  -- (a272) not when `y^n - p` may be reducible (`a272RadRed`): the reading names one
  -- component of the curve
  if a272RadRed n p then none
  if !(CPoly.trim sh).isEmpty then none
  let pP := PE.ofPoly p
  let aU ← pP.toUE
  let ue ← Uni.radRead Fq n aU none e
  if a193RadSqfree ue then none
  if (Uni.uDecideEigSum ue).isSome then none
  let hd : String := s!"read as y = {(PE.root n pP).str}: the curve is y^{n} = {polyStr p} " ++
    "(radRead_real: every model of the curve realizes this expression, with the value of the " ++
    "integrand; the decision below holds on the curve by Uni.radDecideD_spec, the decider " ++
    "being correct for every realization: Uni.uDecideEigRed_correct, " ++
    "Uni.uDecideEigMix_correct)"
  -- (a292) the typed equation checked against the curve (`a292Rad`, `a292Rad_spec`): the
  -- reading proved when the verified function gives the verdict printed
  let fix292 : A292D → List String → List String := fun (d : A292D) (r : List String) ↦
    match (do
      let (Lh, Rh) ← a292Sides s
      let c ← a292Lead Lh Rh
      let b ← a292Verdict r
      if a292Rad d Fq n aU none e Lh Rh c == some b then
        some (a292Proved "Uni.radDecideD" ("RTB.CLI.a292Rad_spec: " ++
          "Uni.CT292.radDecide_typed, Uni.radDecideD_spec, Uni.radRead_real") d.name "x and y")
      else none : Option String) with
    | some l292 =>
      s!"read as y = {(PE.root n pP).str}: the curve is y^{n} = {polyStr p}" :: l292 :: r
    | none => hd :: r
  match Uni.radDecideD Uni.uDecideEigRed Fq n aU none e with
  | some _ =>
    let r ← a193EigRedOne ue
    pure (fix292 .eigRed r)
  | none =>
    let b ← Uni.radDecideD (Uni.uDecideEigMix 6) Fq n aU none e
    pure <| fix292 (.eigMix 6) [s!"integrand = {(ueToPE ue).str}", if b then "elementary" else "not elementary",
      "[certified decision: the value of Uni.radDecideD (Uni.uDecideEigMix 6) on the curve " ++
      "and the integrand (Uni.radDecideD_spec, Uni.uDecideEigMix_correct): the summands " ++
      "grouped by the gcd of the exponent of the radical and its order, the classes decided " ++
      "elementary split off one at a time, each on its radical of lower order (a193)]"]

/-- (a202) **One root over a tower of at least two exponentials and logarithms** (n007,
`x/(√(eˣ + log x) + 1)`): the inputs whose reference decision `rtb --ref`/`--nocert` runs under
a budget (`RTB_MSR`). Not trusted: it only chooses the budget. -/
def a202TowerGate (s : String) : Bool :=
  match parse s with
  | .ok p =>
    match p.toUE with
    | some ue =>
      match ue.nodes.eraseDups.filter (fun (n : Uni.UE) ↦ !n.isExpLog) with
      | [.root _ _] => decide (2 ≤ (ue.nodes.filter Uni.UE.isExpLog).eraseDups.length)
      | _ => false
    | none => false
  | .error _ => false

/-- (a202) **A radical `where` curve `yⁿ = G(x)` with `G` not squarefree** (`y^3 where y^6 =
x^2*(x+1)^3*(x+2)`): the inputs whose curve front end `rtb --ref`/`--nocert` run under a budget
(`RTB_MSR`; the general curve integrator `algText` computes an integral basis over number fields
there without end). Not trusted: it only chooses the budget. -/
def a202RadWhereGate (s : String) : Bool :=
  match whereParts s with
  | some (_, Fq, _) =>
    match Uni.radFind Fq with
    | some (_, sh, p) =>
      (CPoly.trim sh).isEmpty && decide (((EigU.sfChain 2 p).getD 1 []).length > 1)
    | none => false
  | none => false

end RTB.CLI
