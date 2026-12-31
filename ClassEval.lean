import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.Complete0K
import RischTragerBronstein.Mixed.CompleteRootG
import RischTragerBronstein.Mixed.CompleteX
import RischTragerBronstein.Mixed.CompleteNX
import RischTragerBronstein.Mixed.CompleteXY
import RischTragerBronstein.Mixed.CompleteXZ
import RischTragerBronstein.Mixed.CompleteZ250
import RischTragerBronstein.CLI.Where202
import RischTragerBronstein.CLI.EC215

/-!
# The class evaluator (a227): which inputs are in the classes decided totally

`clseval "<formula>"` parses the formula as `rtb` does (`RTB.CLI.parse`, no rewriting) and prints
the value of each sub-class of `Uni.Problem.cls`, `Problem.clsR/RP/RG/D`,
`Problem0.cls`, `Problem0.clsK` and `ProblemX.cls` (`X_…`) on the parsed input, one `name=0/1` token at a time (flushed, so a
time limit of the caller shows which checks were reached). No decider runs: the classes are checks
on the input. `clseval --run "<formula>"` prints the value of the total decision `ProblemX.run`
on an input of the class (`run=E`, `run=N`): the decision that `ProblemX.decideClass_spec`
certifies, to be compared with the expected answer of the test vector.
`clseval --nx "<formula>"` (a236) prints the class `NE.clsNX` of `Mixed/CompleteNX.lean` and
whether the route `nestQCert` of the tool answers.

* a formula without `sin`, `cos`: `Problem.uni e`, `e = PE.toUE`;
* with `sin`, `cos` of integer multiples of `x`: `Problem.trig e`, `e = PE.toTE`;
* with `sin`, `cos` of the multiples of one argument `b` (proportional polynomials, or one
  argument): `Problem0.trigB b e`, `e = PE.toUTrig`;
* `<e> where <F> = <G>`: `Problem.curve F e` (`curveOf`, `PE.toEExy`).

(a235) The classes added by `ProblemW.cls` (`Mixed/CompleteXY.lean`), printed as `W_…` on an input
outside the classes above:

* `W_pf`, `W_sq`, `W_sqr`: `clsOf pfRd clsU2` (a product of two square roots read as one fresh
  square root, then `clsU2`), `clsSQC` and `clsSQR` (the two parts of `clsSQ`), on one of the
  readings `uniReads`: the unified expression `PE.toUE`, the same with the products of two square
  roots grouped (`PE.a155Assoc`), and the expression with `exp(k b)` read as the `k`-th power of
  `exp(b)` (the reading on which the tool runs `uDecideSQ`: `PE.toUP`, `UP.read`);
* (a248) `W_sq3`: `clsSQ3` (`Mixed/CompleteXQ3.lean`: `e₁ √a` over one exponential, `a` of degree 3
  in it, `e₁` with poles; decided by the first answer of the complete cubic front end), on the
  same readings;
* `W_log`: `<e> where <F(y)> + c log(x) = …`, the curve `log x = Q(y)` read as the tool does
  (`PE.a202LinLog`, `PE.a202EE`), `CW.clsLog Q e`;
* `W_exp`: `<e> where <A(y)> + exp(x) <B(y)> = 0`, the coefficients read as the tool does
  (`PE.a179YC`, `PE.a197Lin`), the integrand an expression in `x`, `y`, `exp(j x)`
  (`peToEEx`), `CW.clsExp N M e`.

(a250) `clseval --z "<formula>"` prints the classes added by `ProblemZ.cls`
(`Mixed/CompleteZ250.lean`), each on the reading on which the tool runs the route:

* `Z_nq`: `clsNQ` on `PE.toUE` (a root over a conic read in its value, then `clsW`);
* `Z_akz`, `Z_akc`, `Z_mob`, `Z_eig`, `Z_hexp`: `clsAKZ`, `clsAKC`, `clsMob`, `clsEigSum`,
  `clsHexp` on `PE.toUE`;
* `Z_lam`: `clsLam` on the reading of a154 (`lcRw`, `cbRw`: the constant logarithms over one
  base; the first candidate that passes the tool's guards);
* `Z_tq`, `Z_astq`, `Z_asmore`, `Z_tl`: `clsTQR`, `clsAsTq`, `clsAsMore`, `clsTLR` on
  `PE.trigNestUE` (sines and cosines read through `exp(i a)` at every depth);
* `Z_np`: `clsNPR` on `PE.toUE` (towers of logarithms and arctangents);
* `Z_trigN`: sines and cosines of several arguments, `(runTrigN (ofCls clsZ) bs e).isSome`
  (`ProblemZ.trigA` with the arguments as parsed);
* `Z_sf`: the same after `PE.sfRead` (constant summands of the arguments that are not rational
  replaced by rationals, a constant factor split off: `ProblemZ.trigA`).

* `Z_trigD`: the same as `Z_trigN` after the normalization of dependent nodes (`trigDep`:
  `ProblemZ.trigD`).

* `Z_frac`, `Z_fracG`: fractional powers of a sine or a cosine (the reading of
  `a184FracPowText`: `ProblemZ.frac`), of a hyperbolic or scaled pair (the reading of
  `a199FracPowText`: `ProblemZ.fracG`).

`clseval --runz "<formula>"` prints the value of `ProblemZ.run` on the first of these problems
in the class.
-/

open RTB.CLI Uni Uni.CX Curves.MT.Front

def put (n : String) (b : Bool) : IO Unit := do
  IO.print s!"{n}={if b then 1 else 0} "
  (← IO.getStdout).flush

/-- `put`, returning the value. -/
def putB (n : String) (b : Bool) : IO Bool := do
  put n b
  pure b

def uniFlags (e : UE) : IO Unit := do
  -- the classes of faf1f18 (each its own theorem)
  let mut old := false
  for (n, c) in [("uClass", fun (_ : Unit) ↦ uClass e), ("clsE0", fun _ ↦ clsE0 e),
      ("clsL0", fun _ ↦ clsL0 e), ("clsA0", fun _ ↦ clsA0 e), ("clsL", fun _ ↦ clsL e),
      ("clsInv", fun _ ↦ clsInv e), ("clsR2", fun _ ↦ clsR2 e), ("uClass0", fun _ ↦ uClass0 e),
      ("klClass", fun _ ↦ klClass e), ("kkClass", fun _ ↦ kkClass e), ("clsRT", fun _ ↦ clsRT e),
      ("clsRTP", fun _ ↦ clsRTP e), ("clsRTG", fun _ ↦ clsRTG e)] do
    if ← putB n (c ()) then old := true
  put "depOK" (depOK e)
  if depOK e then
    if ← putB "clsDep" (uClassC (normDep e) || clsRT (normDep e)) then old := true
  -- the new sub-classes of `ProblemX.cls` (`clsU0` is the union of the flags above, `clsDep`
  -- apart, and `clsXP`), evaluated only outside the classes above (they contain them:
  -- `ProblemX.cls_ofP_RG`, `cls_ofP_D`, `cls_ofP0_K`)
  if old then IO.print "X=contained "
  else
    put "clsXP" (clsXP e)
    put "rd_twr" (clsOf twrRead clsU0 e)
    put "rd_da" (clsOf daPost clsU0 e)
    put "rd_mrg" (clsOf mrgRun clsU0 e)
    put "rd_as" (clsOf asRead clsU0 e)
    put "rd2" (clsOf rdX clsU1 e)
    if depOK e then
      put "depU2" (clsU2 (normDep e))

/-- (a235) The expression with `exp(k b)` read as the `k`-th power of `exp(b)`: the reading on
which the tool runs `uDecideSQ` (one square root, exponentials of the multiples of one
polynomial, one exponential or logarithm node after the reading). -/
def sqRead (p : PE) : Option UE := do
  if !p.trigArgs.isEmpty ∨ p.radicands.length ≠ 1 then none
  if p.radicands.any (fun (r : ℕ × PE) ↦ r.1 != 2) then none
  let es ← p.expArgs.mapM PE.polyArg?
  let bE ← polyBase es
  let kE : PE → Option ℚ := fun (e : PE) ↦ do polyRatio bE (← e.polyArg?)
  let bU ← (PE.ofPoly bE).toUE
  let up ← p.toUP kE
  let ue := up.read bU
  if (ue.nodes.eraseDups.filter fun (s : Uni.UE) ↦ s.isExpLog).length ≠ 1 then none
  pure ue

/-- (a235) The readings of a formula without `sin`, `cos` as a unified expression on which the
classes of `ProblemW.uni` are evaluated: `PE.toUE`; the same after the products of two square
roots are grouped (`PE.a155Assoc`, the tree on which the tool looks for a fresh product); the
reading `sqRead`. -/
def uniReads (p : PE) : List UE :=
  [p.toUE, p.a155Assoc.toUE, sqRead p].filterMap id

/-- (a235) The problem `ProblemW.uni` of a formula without `sin`, `cos`: the first reading of
`uniReads` in `clsW`. -/
def uniProblem (p : PE) : Option UE := (uniReads p).find? clsW

/-- (a235) An integrand in `x`, `y` and exponentials as an expression `EE` (`CW.evX`). -/
def peToEEx : PE → Option EE
  | .x => some .x
  | .num q => some (.cst q)
  | .add a b => do pure (.add (← peToEEx a) (← peToEEx b))
  | .mul a b => do pure (.mul (← peToEEx a) (← peToEEx b))
  | .neg a => do pure (.neg (← peToEEx a))
  | .inv a => do pure (.inv (← peToEEx a))
  | .root 0 .x => some .y
  | .exp a => do pure (.exp (← peToEEx a))
  | _ => none

/-- (a235) The curve `log x = Q(y)` and the integrand, read as `a202LogSwapText` does. -/
def logCurveOf (pe pl pr : PE) : Option (CPoly ℚ × EE) := do
  let (F, c) ← (PE.add pl (.neg pr)).a202LinLog
  if c = 0 then none
  let Q := CPoly.trim (CPoly.smul (-1 / c) F)
  if Q.length < 3 then none
  let e ← pe.a202EE
  pure (Q, e)

/-- (a235) The curve `N(y) = exp(x) M(y)` and the integrand: the coefficients read as
`a215ExpCurvePre` does (`N = −A`, `M = B` for the equation `A(y) + exp(x) B(y) = 0`). -/
def expCurveOf (pe pl pr : PE) : Option (CPoly ℚ × CPoly ℚ × EE) := do
  let cs0 ← (PE.add pl (.neg pr)).a179YC
  let lins0 ← cs0.mapM PE.a197Lin
  let lins := (lins0.reverse.dropWhile fun (l : ℚ × ℚ) ↦ l.1 = 0 ∧ l.2 = 0).reverse
  if lins.length < 3 then none
  let pn : CPoly ℚ := CPoly.trim (lins.map fun (l : ℚ × ℚ) ↦ -l.1)
  let pm : CPoly ℚ := CPoly.trim (lins.map fun (l : ℚ × ℚ) ↦ l.2)
  if pm.isEmpty || pn.isEmpty then none
  let e ← peToEEx pe
  pure (pn, pm, e)

/-- (a235) The problem of `ProblemW` that is not one of `ProblemX`, read from the input. -/
def problemW (s : String) : Option ProblemW :=
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr =>
        match logCurveOf pe pl pr with
        | some (Q, e) => some (.logCurve Q e)
        | none => (expCurveOf pe pl pr).map fun (c : CPoly ℚ × CPoly ℚ × EE) ↦
            .expCurve c.1 c.2.1 c.2.2
      | _, _, _ => none
    | _ => none
  | _ =>
    match parse s with
    | .ok p => if p.trigArgs.isEmpty then (uniProblem p).map ProblemW.uni else none
    | .error _ => none

def trigBase (p : PE) : Option (PE × (PE → Option ℚ)) :=
  match p.trigArgs.mapM PE.polyArgC? with
  | some ts =>
    (polyBase ts).map fun (bT : CPoly ℚ) ↦
      (PE.ofPoly bT, fun (e : PE) ↦ (PE.polyArgC? e).bind (polyRatio bT))
  | none =>
    p.trigArgs.head?.bind fun (b0 : PE) ↦
      if p.trigArgs.all fun (a : PE) ↦ decide (a = b0) then
        some (b0, fun (e : PE) ↦ if e = b0 then some 1 else none)
      else none

def trigFlags (p : PE) : IO Unit := do
  let mut old := false
  let te? := p.toTE
  match te? with
  | some te =>
    put "TE" true
    if ← putB "clsHalf" (clsHalf te) then old := true
    if ← putB "clsTan" (clsTan te) then old := true
  | none => put "TE" false
  let ub? : Option (UE × UT) := (trigBase p).bind fun bk ↦
    match bk.1.toUE, PE.toUTrig bk.2 p with
    | some bU, some ut => some (bU, ut)
    | _, _ => none
  match ub? with
  | some (bU, ut) =>
    put "UT" true
    if ← putB "tClass0" (tClass0 bU ut) then old := true
    if ← putB "tClassKL" (tClassKL bU ut) then old := true
    if ← putB "tClassKK" (tClassKK bU ut) then old := true
  | none => put "UT" false
  if old then IO.print "X=contained "
  else
    match ub? with
    | some (bU, ut) => put "X_trigB" (runTrigG (ofCls clsU2) bU ut).isSome
    | none => pure ()
    let bkN := trigBasesOf p.trigArgs
    match bkN.1.mapM PE.toUE, p.toUTN bkN.2 with
    | some bs, some e =>
      put "UTN" true
      put "X_trigN" (runTrigN (ofCls clsU2) bs e).isSome
    | _, _ => put "UTN" false
    match te? with
    | some te =>
      put "X_half" (hDecideG (ofCls clsU2) te).isSome
      put "X_tan" (tDecTanG (ofCls clsU2) te).isSome
    | none => pure ()

/-- The problem of `ProblemX` read from the input: the first reading whose class holds
(a unified expression; `sin x`, `cos x`; one argument; several arguments; a curve). -/
def problemOf (s : String) : Option ProblemX :=
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr =>
        match curveOf pl pr, pe.toEExy with
        | some Fq, some e => some (.curve Fq e)
        | _, _ => none
      | _, _, _ => none
    | _ => none
  | _ =>
    match parse s with
    | .ok p =>
      if p.trigArgs.isEmpty then p.toUE.map ProblemX.uni
      else
        let c1 : Option ProblemX := p.toTE.map ProblemX.trig
        let c2 : Option ProblemX := (trigBase p).bind fun bk ↦
          match bk.1.toUE, PE.toUTrig bk.2 p with
          | some bU, some ut => some (.trigB bU ut)
          | _, _ => none
        let bkN := trigBasesOf p.trigArgs
        let c3 : Option ProblemX :=
          match bkN.1.mapM PE.toUE, p.toUTN bkN.2 with
          | some bs, some e => some (.trigN bs e)
          | _, _ => none
        [c1, c2, c3].findSome? fun c ↦ c.bind fun q ↦ if q.cls then some q else none
    | .error _ => none

/-- (a235) `--run` on a problem of `ProblemW` outside `ProblemX.cls`. -/
def runW (s : String) : IO Unit := do
  match problemW s with
  | some q =>
    if q.cls then
      IO.print "cls=1 clsW=1 "
      (← IO.getStdout).flush
      match q.run with
      | some true => IO.println "run=E done=1"
      | some false => IO.println "run=N done=1"
      | none => IO.println "run=none done=1"
    else IO.println "cls=0 done=1"
  | none => IO.println "cls=0 done=1"

/-! ### (a249) The classes added by `ProblemV.cls` (`Mixed/CompleteXZ.lean`)

`clseval --v "<formula>"` prints, for an input outside the classes above, the new sub-classes:

* `V_xr`: `<e> where <A(y)> + x <B(y)> = 0`, the integrand with exponentials and logarithms
  (`peToEEn`), `CV.clsXr N M e`;
* `V_expN`: `<e> where <A(y)> + exp(x) <B(y)> = 0`, the integrand with further nodes,
  `CV.clsExpN N M e`;
* `V_sqh`, `V_rth`: the root of a perfect power in a homogeneous integrand (`clsOf CH.sqRdH
  clsW`, `clsOf CH.rtRdH clsW`), on one of the readings `uniReads`;
* `V_scls`, `V_sum`: a sum part by part: the check on the input (`CT.sCls clsH`) and the class
  `clsS` (at most one part decided not elementary; this runs the decider on the parts);
* `V_trigB`, `V_trigN`: sines and cosines of one argument, of several arguments, over `clsS`.

`clseval --runv "<formula>"` prints the value of `ProblemV.run` on an input of the class. -/

/-- (a249) An integrand in `x`, `y` with exponentials and logarithms as an expression `EE`. -/
def peToEEn : PE → Option EE
  | .x => some .x
  | .num q => some (.cst q)
  | .add a b => do pure (.add (← peToEEn a) (← peToEEn b))
  | .mul a b => do pure (.mul (← peToEEn a) (← peToEEn b))
  | .neg a => do pure (.neg (← peToEEn a))
  | .inv a => do pure (.inv (← peToEEn a))
  | .root 0 .x => some .y
  | .exp a => do pure (.exp (← peToEEn a))
  | .log a => do pure (.log (← peToEEn a))
  | _ => none

/-- (a249) The curve `N(y) = x M(y)` and the integrand: the coefficients read as
`a215XCurvePre` does (`N = −A`, `M = B` for the equation `A(y) + x B(y) = 0`). -/
def xCurveOf (pe pl pr : PE) : Option (CPoly ℚ × CPoly ℚ × EE) := do
  let cs0 ← (PE.add pl (.neg pr)).a179YC
  let lins0 ← cs0.mapM PE.a215LinX
  let lins := (lins0.reverse.dropWhile fun (l : ℚ × ℚ) ↦ l.1 = 0 ∧ l.2 = 0).reverse
  if lins.length < 3 then none
  let pn : CPoly ℚ := CPoly.trim (lins.map fun (l : ℚ × ℚ) ↦ -l.1)
  let pm : CPoly ℚ := CPoly.trim (lins.map fun (l : ℚ × ℚ) ↦ l.2)
  if pm.isEmpty || pn.isEmpty then none
  let e ← peToEEn pe
  pure (pn, pm, e)

/-- (a249) The curve `N(y) = exp(x) M(y)` and an integrand with further nodes. -/
def expCurveNOf (pe pl pr : PE) : Option (CPoly ℚ × CPoly ℚ × EE) := do
  let cs0 ← (PE.add pl (.neg pr)).a179YC
  let lins0 ← cs0.mapM PE.a197Lin
  let lins := (lins0.reverse.dropWhile fun (l : ℚ × ℚ) ↦ l.1 = 0 ∧ l.2 = 0).reverse
  if lins.length < 3 then none
  let pn : CPoly ℚ := CPoly.trim (lins.map fun (l : ℚ × ℚ) ↦ -l.1)
  let pm : CPoly ℚ := CPoly.trim (lins.map fun (l : ℚ × ℚ) ↦ l.2)
  if pm.isEmpty || pn.isEmpty then none
  let e ← peToEEn pe
  pure (pn, pm, e)

/-- (a249) The trigonometric readings of a formula as problems of `ProblemV`. -/
def trigProblemsV (p : PE) : List ProblemV :=
  let c2 : Option ProblemV := (trigBase p).bind fun bk ↦
    match bk.1.toUE, PE.toUTrig bk.2 p with
    | some bU, some ut => some (.trigB bU ut)
    | _, _ => none
  let bkN := trigBasesOf p.trigArgs
  let c3 : Option ProblemV :=
    match bkN.1.mapM PE.toUE, p.toUTN bkN.2 with
    | some bs, some e => some (.trigN bs e)
    | _, _ => none
  [c2, c3].filterMap id

/-- (a249) The problems of `ProblemV` that are not problems of `ProblemW`, read from the
input. -/
def problemsV (s : String) : List ProblemV :=
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr =>
        ((xCurveOf pe pl pr).map fun (c : CPoly ℚ × CPoly ℚ × EE) ↦
            ProblemV.xCurve c.1 c.2.1 c.2.2).toList ++
          ((expCurveNOf pe pl pr).map fun (c : CPoly ℚ × CPoly ℚ × EE) ↦
            ProblemV.expCurveN c.1 c.2.1 c.2.2).toList
      | _, _, _ => []
    | _ => []
  | _ =>
    match parse s with
    | .ok p =>
      if p.trigArgs.isEmpty then (uniReads p).map ProblemV.uni else trigProblemsV p
    | .error _ => []

/-- (a249) `--v`: the flags of the new sub-classes. -/
def flagsV (s : String) : IO Unit := do
  match s.splitOn " where " with
  | [es, cs] =>
    IO.print "kind=where "
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr =>
        match xCurveOf pe pl pr with
        | some (pn, pm, e) =>
          put "V_xrOK" (CV.okXr pn pm e)
          put "V_xr" (CV.clsXr pn pm e)
        | none => put "V_xr" false
        match expCurveNOf pe pl pr with
        | some (pn, pm, e) =>
          put "V_expNOK" (CV.okEN pn pm e)
          put "V_expN" (CV.clsExpN pn pm e)
        | none => put "V_expN" false
      | _, _, _ => put "V_read" false
    | _ => put "V_read" false
  | _ =>
    match parse s with
    | .ok p =>
      if p.trigArgs.isEmpty then
        IO.print "kind=uni "
        (← IO.getStdout).flush
        let rs := uniReads p
        if ← putB "V_sqh" (rs.any fun e ↦ clsOf CH.sqRdH clsW e) then pure ()
        else if ← putB "V_rth" (rs.any fun e ↦ clsOf CH.rtRdH clsW e) then pure ()
        else if ← putB "V_scls" (rs.any fun e ↦
            decide (2 ≤ (CT.terms e).length) && CT.sCls clsH (CT.terms e).length e) then
          put "V_sum" (rs.any clsS)
        else pure ()
      else
        IO.print "kind=trig "
        (← IO.getStdout).flush
        for q in trigProblemsV p do
          match q with
          | .trigB b e =>
            if ← putB "V_trigB0" (runTrigG (ofCls fun u ↦ CT.sCls clsH (CT.terms u).length u) b e).isSome then
              put "V_trigB" q.cls
          | .trigN bs e =>
            if ← putB "V_trigN0" (runTrigN (ofCls fun u ↦ CT.sCls clsH (CT.terms u).length u) bs e).isSome then
              put "V_trigN" q.cls
          | _ => pure ()
    | .error _ => IO.print "kind=parse-error "
  IO.println "done=1"

/-- (a249) `--runv`: the total decision `ProblemV.run` on the first problem of the class. -/
def runV (s : String) : IO Unit := do
  match (problemsV s).find? ProblemV.cls with
  | some q =>
    IO.print "cls=1 "
    (← IO.getStdout).flush
    match q.run with
    | some true => IO.println "run=E done=1"
    | some false => IO.println "run=N done=1"
    | none => IO.println "run=none done=1"
  | none => IO.println "cls=0 done=1"

/-- (a248) The degree of the radicand of the one square root of `e` in the one exponential or
logarithm (a diagnostic of `--sq`; untrusted). -/
def sqDeg (e : UE) : Option ℕ :=
  match e.nodes.eraseDups.filter fun (s : Uni.UE) ↦ !s.isExpLog with
  | [.root 2 aU] =>
    match aU.toEEt with
    | some ae =>
      match ae.nodesOf with
      | [T] => (Uni.TW.eeToT T ae).map fun (p : Uni.TW.TP × Uni.TW.TP) ↦
          (Uni.TW.tpTrim p.1).length - 1
      | _ => none
    | none => none
  | _ => none

/-- (a248) `--sq`: on the first reading of `uniReads` with data of `sqrtRedQ`, the degree of the
radicand, the number of poles, the classes `clsSQC`, `clsSQR`, `clsSQ3`, and the first route of
`uDecideSQ` that answers (`L`, `D`, `E`: the Manin certificates with poles; `K`: the pole-free
deciders). -/
def runSq (s : String) : IO Unit := do
  match parse s with
  | .ok p =>
    match (uniReads p).find? fun (e : UE) ↦ (sqrtRedQ e).isSome with
    | some e =>
      let c := sqrtRedQ e
      IO.print s!"sq_deg={(sqDeg e).getD 0} sq_poles={(c.map fun (d : UE × EE × List EE) ↦ d.2.2.length).getD 0} "
      put "sq_heavy" (sqrtHeavy e)
      put "sq_c" (clsSQC e)
      put "sq_r" (clsSQR e)
      put "sq_3" (clsSQ3 e)
      if sqrtHeavy e then IO.println "sq_route=heavy done=1"
      else
        let rt := if (uSPPLq c e).isSome then "L" else if (uSPPD1q c e).isSome then "D"
          else if (uSPPEq c e).isSome then "E" else if (uKq c e).isSome then "K" else "none"
        IO.println s!"sq_route={rt} done=1"
    | none => IO.println "sq=none done=1"
  | .error _ => IO.println "kind=parse-error done=1"

/-- (a250) The sines and cosines of several arguments read through `exp(i b)`. -/
def trigNOf (p : PE) : Option (List UE × UTN) :=
  let bk := trigBasesOf p.trigArgs
  match bk.1.mapM PE.toUE, p.toUTN bk.2 with
  | some bs, some e => some (bs, e)
  | _, _ => none

/-- (a250) The problems of `ProblemZ` beyond `ProblemW` read from a formula (no `where`), with
the names of their flags: the readings on which the tool runs the routes. -/
def problemsZ (p : PE) : List (String × Option ProblemZ) :=
  let nq : Option ProblemZ :=
    if p.trigArgsAll.isEmpty then
      p.toUE.bind fun e ↦ if (nqFind e).isSome && clsNQ e then some (.uni e) else none
    else none
  let tw (c : UE → Bool) : Option ProblemZ :=
    p.trigNestUE.bind fun e ↦ if c e then some (.uni e) else none
  let tn : Option ProblemZ :=
    if p.trigArgs.isEmpty then none
    else (trigNOf p).map fun be ↦ ProblemZ.trigA be.1 be.2
  let td : Option ProblemZ :=
    if p.trigArgs.isEmpty then none
    else (trigNOf p).map fun be ↦ ProblemZ.trigD be.1 be.2
  let qsOf (te : Uni.TE) (b : Bool) : List ℕ :=
    (1 :: te.nodes.filterMap fun (n : Uni.TE) ↦
      match n with
      | .root k m => if 2 ≤ k && m == Uni.TE.vAtom b then some k else none
      | _ => none).eraseDups
  -- the reading of `a184FracPowText`
  let fr : Option ProblemZ := do
    if p.trigArgs.isEmpty || !p.expArgs.isEmpty || !p.logArgs.isEmpty || !p.atanArgs.isEmpty then
      none
    if !p.radicands.any (fun (r : ℕ × PE) ↦ !r.2.trigArgs.isEmpty) then none
    let ts ← p.trigArgs.mapM PE.polyArgC?
    let bT0 ← polyBase ts
    let bT := CPoly.trim bT0
    if bT.length != 2 then none
    let a := bT.getD 1 0
    if a == 0 then none
    let te ← p.a171ToTE bT
    let cands : List (Bool × ℕ) :=
      ((qsOf te false).map fun (q : ℕ) ↦ (false, q)) ++ (qsOf te true).map fun (q : ℕ) ↦ (true, q)
    cands.findSome? fun (bq : Bool × ℕ) ↦
      let q := ProblemZ.frac bq.1 bq.2 a te
      if q.cls then some q else none
  -- the reading of `a199FracPowText`
  let frG : Option ProblemZ := do
    let R ← (a199HypRead p).orElse fun _ ↦ a199ScRead p
    if !a199Guard p (a199TEtoPE R.sP R.cP R.te) R.sP R.cP then none
    let cands : List (Bool × ℕ) :=
      ((qsOf R.te true).map fun (q : ℕ) ↦ (true, q)) ++
        (qsOf R.te false).map fun (q : ℕ) ↦ (false, q)
    cands.findSome? fun (bq : Bool × ℕ) ↦
      let q := ProblemZ.fracG R.c R.μ bq.1 bq.2 R.a R.te
      if q.cls then some q else none
  let sf : Option ProblemZ :=
    p.sfRead.bind fun r ↦ (trigNOf r.2.2).map fun be ↦ ProblemZ.trigA be.1 be.2
  let np : Option ProblemZ :=
    if p.trigArgs.isEmpty then
      p.toUE.bind fun e ↦ if npGate e && clsNPR e then some (.uni e) else none
    else none
  let ur (c : UE → Bool) : Option ProblemZ :=
    if p.trigArgsAll.isEmpty then p.toUE.bind fun e ↦ if c e then some (.uni e) else none
    else none
  let lam : Option ProblemZ :=
    if p.trigArgsAll.isEmpty then
      p.toUE.bind fun ue ↦
        let e1 := lcRw ue
        (a154Base (a154CLogs e1)).bind fun b ↦
          ([cbRw b e1, cbRw b ue].find? fun c ↦
            (a154CLogs c).all (fun (q : ℚ) ↦ decide (0 < q)) && ueGuard p c && clsLam c).map
            ProblemZ.uni
    else none
  [("Z_nq", nq), ("Z_lam", lam), ("Z_akz", ur clsAKZ), ("Z_akc", ur clsAKC), ("Z_mob", ur clsMob),
    ("Z_eig", ur clsEigSum), ("Z_hexp", ur clsHexp), ("Z_tq", tw clsTQR),
    ("Z_astq", tw clsAsTq), ("Z_asmore", tw clsAsMore), ("Z_tl", tw clsTLR), ("Z_np", np),
    ("Z_trigN", tn), ("Z_sf", sf), ("Z_trigD", td), ("Z_frac", fr), ("Z_fracG", frG)]


def main (args : List String) : IO UInt32 := do
  match args with
  | ["--z", s] =>
    -- (a250) the classes of `ProblemZ` beyond `ProblemW`
    match parse s with
    | .ok p =>
      for (n, q) in problemsZ p do
        match q with
        | some q => put n q.cls
        | none => put n false
      IO.println "done=1"
    | .error _ => IO.println "kind=parse-error done=1"
    return 0
  | ["--runz", s] =>
    -- (a250) the value of the total decision `ProblemZ.run` on the first problem in the class
    match parse s with
    | .ok p =>
      match (problemsZ p).findSome? fun nq ↦ nq.2.bind fun q ↦
          if q.cls then some (nq.1, q) else none with
      | some (n, q) =>
        IO.print s!"cls=1 by={n} "
        (← IO.getStdout).flush
        match q.run with
        | some true => IO.println "run=E done=1"
        | some false => IO.println "run=N done=1"
        | none => IO.println "run=none done=1"
      | none => IO.println "cls=0 done=1"
    | .error _ => IO.println "kind=parse-error done=1"
    return 0
  | ["--sq", s] =>
    runSq s
    return 0
  | ["--run", s] =>
    -- the value of the total decision `ProblemX.run` (`ProblemX.decideClass` on the class)
    match problemOf s with
    | some q =>
      if q.cls then
        IO.print "cls=1 "
        (← IO.getStdout).flush
        match q.run with
        | some true => IO.println "run=E done=1"
        | some false => IO.println "run=N done=1"
        | none => IO.println "run=none done=1"
      else runW s
    | none => runW s
    return 0
  | ["--v", s] =>
    -- (a249) the new sub-classes of `ProblemV.cls`
    flagsV s
    return 0
  | ["--runv", s] =>
    -- (a249) the value of the total decision `ProblemV.run`
    runV s
    return 0
  | ["--nx", s] =>
    -- (a236) the class `NE.clsNX` of `Mixed/CompleteNX.lean` (the exact search for an exact
    -- derivative, no floating point), then whether the route of the tool (`nestQCert`) answers
    match parse s with
    | .ok p =>
      put "clsNX" (NE.clsNX p.toNE)
      put "nestQ" (NE.nestQCert p.toNE).isSome
      IO.println "done=1"
    | .error _ => IO.println "kind=parse-error done=1"
    return 0
  | [s] =>
    match s.splitOn " where " with
    | [es, cs] =>
      IO.print "kind=where "
      match cs.splitOn "=" with
      | [ls, rs] =>
        match parseXY es, parseXY ls, parseXY rs with
        | .ok pe, .ok pl, .ok pr =>
          match curveOf pl pr, pe.toEExy with
          | some Fq, some e =>
            put "curveRead" true
            put "curveCert" (curveCertC Fq).isSome
            put "clsCurve" (clsCurve Fq e)
          | _, _ => put "curveRead" false
          -- (a235) the curves read in the variable `y`
          match logCurveOf pe pl pr with
          | some (Q, e) => put "W_log" (CW.clsLog Q e)
          | none => put "W_log" false
          match expCurveOf pe pl pr with
          | some (pn, pm, e) => put "W_exp" (CW.clsExp pn pm e)
          | none => put "W_exp" false
        | _, _, _ => put "curveRead" false
      | _ => put "curveRead" false
    | _ =>
      match parse s with
      | .ok p =>
        if p.trigArgs.isEmpty then
          IO.print "kind=uni "
          (← IO.getStdout).flush
          match p.toUE with
          | some e => uniFlags e
          | none => put "UE" false
          -- (a235) the classes of `ProblemW.uni` beyond `clsU2`, on the readings `uniReads`
          -- (the table counts them only outside the classes above)
          put "W_pf" ((uniReads p).any fun e ↦ clsOf pfRd clsU2 e)
          put "W_sq" ((uniReads p).any clsSQC)
          put "W_sqr" ((uniReads p).any clsSQR)
          -- (a248) a cubic radicand over one exponential with poles (`Mixed/CompleteXQ3.lean`)
          put "W_sq3" ((uniReads p).any clsSQ3)
        else
          IO.print "kind=trig "
          (← IO.getStdout).flush
          trigFlags p
      | .error _ => IO.print s!"kind=parse-error "
    IO.println "done=1"
    return 0
  | _ =>
    IO.eprintln "usage: clseval \"<formula>\""
    return 1
