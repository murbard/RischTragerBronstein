import RischTragerBronstein.CLI.EC197
import RischTragerBronstein.Mixed.ExpCurve215

/-!
# (a215) `where` curves read in the variable `u = y`, and quadratics with a leading `q xʲ`

* `a215ExpCurvePre` reads `f where A(y) + eˣ B(y) = 0` (the equation a polynomial in `y` whose
  coefficients are `q + k eˣ`, `q, k ∈ ℚ`, of degree at least 2 in `y`, `A` and `B` coprime) as
  the integral in `u = y`, `g(u) · W(u)/(N(u) M(u))` with `N = −A`, `M = B`, `W = N′M − N M′`,
  `g` the integrand with `x ↦ log(N(u)/M(u))`, `exp(j x) ↦ (N(u)/M(u))ʲ`, `y ↦ u` (`u` written
  `x`); the other logarithms, exponentials, roots and arctangents of the integrand keep their
  place, their arguments read the same way (`log x ↦ log(log(N/M))`). The printed text is parsed
  back (a sanity guard at sample points) and its tree checked by `Uni.EC215.ecrOK` (an integrand
  rational in `x`, `eˣ`, `y`: `Uni.EC215.ecrSpec`) or `Uni.EC215.ecrOKN` (further nodes:
  `Uni.EC215.ecrSpecN`), with a Bézout certificate for `N`, `M`. Tried after a197's
  `a197ExpCurvePre` (`B` a constant and no further node).
* `a215SqPre`: a quadratic curve whose leading coefficient is `q xʲ` read as a square root
  (`Uni.EC215.whereSqNM_spec`).
* `a215XCurvePre`: a curve `A(y) + x B(y) = 0` with an integrand that has logarithms,
  exponentials or arctangents, read in `u = y` (`x = N(u)/M(u)`, `Uni.EC215.xrSpecN`).
-/

namespace RTB.CLI

/-- (a215) The integrand in `u = y` (written `x`): `x ↦ X`, `exp(j x) ↦ Pʲ` when `P` is given,
`y ↦ u`; the other logarithms, exponentials, roots and arctangents keep their place, with the
argument read the same way. Not trusted: the tree is checked by `ecrOKN`/`xrOKN` and the reading
is stated in the answer. -/
def PE.a215Sub : PE → PE → Option PE → Option PE
  | .x, X, _ => some X
  | .num q, _, _ => some (.num q)
  | .add a b, X, P => (a.a215Sub X P).bind fun a' ↦ (b.a215Sub X P).map fun b' ↦ .add a' b'
  | .mul a b, X, P => (a.a215Sub X P).bind fun a' ↦ (b.a215Sub X P).map fun b' ↦ .mul a' b'
  | .neg a, X, P => (a.a215Sub X P).map .neg
  | .inv a, X, P => (a.a215Sub X P).map .inv
  | .root n a, X, P => if n = 0 then some .x else (a.a215Sub X P).map (.root n)
  | .exp a, X, P =>
    match P, a.a197ExpK with
    | some Pe, some j => some (a197Pow Pe j)
    | _, _ => (a.a215Sub X P).map .exp
  | .log a, X, P => (a.a215Sub X P).map .log
  | .atan a, X, P => (a.a215Sub X P).map .atan
  | .sin _, _, _ | .cos _, _, _ => none

/-- (a215) Does the expression contain a logarithm, an exponential or an arctangent? -/
def PE.a215HasTr : PE → Bool
  | .x | .num _ => false
  | .add a b | .mul a b => a.a215HasTr || b.a215HasTr
  | .neg a | .inv a | .root _ a | .sin a | .cos a => a.a215HasTr
  | .exp _ | .log _ | .atan _ => true

/-- (a215) A coefficient of the curve as `q₀ + k x`. -/
def PE.a215LinX : PE → Option (ℚ × ℚ)
  | .num q => some (q, 0)
  | .x => some (0, 1)
  | .add a b => do
    let u ← a.a215LinX
    let v ← b.a215LinX
    pure (u.1 + v.1, u.2 + v.2)
  | .neg a => do
    let u ← a.a215LinX
    pure (-u.1, -u.2)
  | .mul a b => do
    let u ← a.a215LinX
    let v ← b.a215LinX
    if u.2 = 0 then pure (u.1 * v.1, u.1 * v.2)
    else if v.2 = 0 then pure (u.1 * v.1, u.2 * v.1) else none
  | .inv a => do
    let u ← a.a215LinX
    if u.2 = 0 ∧ u.1 ≠ 0 then pure (1 / u.1, 0) else none
  | _ => none

/-- (a215) **A `where` curve `A(y) + eˣ B(y) = 0` over `ℚ`, read in the variable `u = y`, before
every mode** (survey208 cause 1: `… where y³ + eˣ y = 1`). `none` unless the input is of this
form. -/
def a215ExpCurvePre (s : String) : Option (String × String) :=
  if (whereParts s).isSome then none
  else
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr => do
        let cs0 ← (PE.add pl (.neg pr)).a179YC
        let lins0 ← cs0.mapM PE.a197Lin
        let lins := (lins0.reverse.dropWhile fun (l : ℚ × ℚ) ↦ l.1 = 0 ∧ l.2 = 0).reverse
        let n := lins.length - 1
        if n < 2 then none
        let pn0 : CPoly ℚ := CPoly.trim (lins.map fun (l : ℚ × ℚ) ↦ -l.1)
        let pm0 : CPoly ℚ := CPoly.trim (lins.map fun (l : ℚ × ℚ) ↦ l.2)
        -- `A`, `B` not zero (`B` a constant: a197's class, read here when the integrand has
        -- further nodes)
        if pm0.isEmpty || pn0.isEmpty then none
        -- integer coefficients (the lcm of the denominators of both), `M` of positive leading
        -- coefficient
        let sc : ℚ := (if pm0.getLastD 1 < 0 then -1 else 1) *
          (((pn0 ++ pm0).map fun (c : ℚ) ↦ c.den).foldl Nat.lcm 1 : ℕ)
        let pn := CPoly.smul sc pn0
        let pm := CPoly.smul sc pm0
        -- the Bézout certificate `α N + β M = 1` (checked by `ecrOK`)
        let (g0, s0, t0) := CPoly.egcd pn pm
        let g0 := CPoly.trim g0
        if g0.length != 1 then none
        let c0 := g0.headD 0
        if c0 = 0 then none
        let ca := CPoly.smul (1 / c0) s0
        let cb := CPoly.smul (1 / c0) t0
        let nstr := a197PolyStr pn
        let mstr := a197PolyStr pm
        let pstr := s!"({nstr}*{mstr})"
        let dstr := a197PolyStr (Uni.EC215.wronsk pn pm)
        let estr := s!"({nstr}/{mstr})"
        let dP ← (parse dstr).toOption
        let pP ← (parse pstr).toOption
        let eP ← (parse estr).toOption
        let gP ← pe.a215Sub (.log eP) (some eP)
        let s' := "(" ++ gP.str ++ ")*(" ++ dstr ++ "/" ++ pstr ++ ")"
        let q ← (parse s').toOption
        if !peGuard (.mul gP (.mul dP (.inv pP))) q then none
        let e ← q.toUE
        -- the argument of the logarithm standing for `x`: a logarithm of the tree (as parsed
        -- back) that passes the checks, else that of `N/M`
        let a0 ← eP.toUE
        let a := match e.nodes.find? (fun (n : Uni.UE) ↦ match n with
            | .log b => Uni.EC215.ecrOKN pn pm ca cb 1 b e
            | _ => false) with
          | some (.log b) => b
          | _ => a0
        let eu := estr.replace "x" "u"
        let hd := s!"read as {s'}: the integral in u = y (written x), the curve being " ++
          s!"{nstr.replace "x" "y"} = exp(x)*{mstr.replace "x" "y"}, so that exp(x) = {eu}, " ++
          s!"x = log{eu} + constant, dx = {dstr.replace "x" "u"}/{pstr.replace "x" "u"} du "
        if Uni.EC215.ecrOK pn pm ca cb 1 a e then
          some (s', hd ++
          "(Uni.EC215.ecrSpec, Mixed/ExpCurve215.lean, the change of variable u = y: for every " ++
          "root y of the curve in every differential field generated over its constants by x, " ++
          "exp(x) and y, the decision below, for the integrand in u, is the decision for the " ++
          "input, for a decider proved UOK, the tree checked by ecrOK with a Bezout certificate " ++
          s!"for the two polynomials; an antiderivative below is in u, written x, log{estr} " ++
          "standing for x + constant)")
        else if Uni.EC215.ecrOKN pn pm ca cb 1 a e then
          some (s', hd ++
          "(Uni.EC215.ecrSpecN, Mixed/ExpCurve215.lean, the change of variable u = y with the " ++
          "other logarithms, exponentials and roots of the integrand kept, their arguments " ++
          "read in u: for every root y of the curve in every differential field generated " ++
          "over its constants by y and the values of the nodes of the read integrand, each " ++
          s!"node realized for d/dx (log{estr} by x + constant, a logarithm log(b) by an " ++
          "element of derivative b'/b, an exponential exp(b) by a nonzero element of " ++
          "logarithmic derivative b'), the decision below, for the integrand in u, is the " ++
          "decision for the input, for a decider proved UOK, the tree checked by ecrOKN with a " ++
          "Bezout certificate for the two polynomials; an antiderivative below is in u, " ++
          "written x)")
        else none
      | _, _, _ => none
    | _ => none
  | _ => none

/-- (a215) **A quadratic `where` curve whose leading coefficient is `q xʲ` (`j ≥ 1`), before every
mode** (survey208 cause 1: `… where x y² + y = eˣ`; a179's `a179WherePre` asks for a rational
leading coefficient): `c y² + c₁ y + c₀ = 0` read as `y = (root(c₁²/4 − c c₀, 2) − c₁/2)/c`
(`Uni.EC215.sqNM_root`: `c y + c₁/2` is a root of the radical's equation; `c = q xʲ ≠ 0`,
`Uni.EC215.monoX_val_ne_zero`). The integrand with this `y` is printed, parsed back (a sanity
guard at sample points) and handed to the mode as an ordinary input; `Uni.EC215.whereSqNM_spec`:
its decision holds for every root `y` of the curve. `none` unless the input is of this form. -/
def a215SqPre (s : String) : Option (String × String) :=
  if (whereParts s).isSome then none
  else
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr => do
        let cs0 ← (PE.add pl (.neg pr)).a179YC
        let cs1 := cs0.map PE.a179Simp
        let cs := (cs1.reverse.dropWhile PE.isZeroS).reverse
        if cs.length != 3 then none
        let c := cs.getD 2 (.num 0)
        let c₁ := cs.getD 1 (.num 0)
        let c₀ := cs.getD 0 (.num 0)
        -- the leading coefficient `q xʲ`, `j ≥ 1`, `q ≠ 0`
        let cU ← c.toUE
        let pc ← Uni.UE.polyOf cU
        let pc := CPoly.trim pc
        if pc.length < 2 then none
        if (pc.dropLast).any (· ≠ 0) then none
        let R := PE.a179Simp (.add (.mul (.num (1 / 4)) (.mul c₁ c₁)) (.neg (.mul c c₀)))
        let σ : PE := .mul (PE.a179Simp (.add (.root 2 R) (.neg (.mul (.num (1 / 2)) c₁))))
          (.inv c)
        let pe' := PE.a179SubY σ pe
        if pe'.hasY then none
        let s' := pe'.str
        let q ← (parse s').toOption
        if !peGuard pe' q then none
        some (s', s!"read as {s'}, with y = {σ.str}: the curve is ({c.str})*y^2 + " ++
          s!"({c₁.str})*y + ({c₀.str}) = 0, so that (({c.str})*y + ({c₁.str})/2)^2 = {R.str} " ++
          "(Uni.EC215.sqNM_root; the leading coefficient is nonzero, x being nonzero: " ++
          "Uni.EC215.monoX_val_ne_zero, Mixed/ExpCurve215.lean); the decision below, for the " ++
          "integrand with this y, is the decision for every root y of the curve in every " ++
          "differential field generated over its constants by x, the logarithms and " ++
          "exponentials of the input and y: Uni.EC215.whereSqNM_spec, for a decider proved UOK)")
      | _, _, _ => none
    | _ => none
  | _ => none

/-- (a215) **A `where` curve `A(y) + x B(y) = 0` over `ℚ` (`x` a rational function of `y`) with
an integrand that has logarithms, exponentials or arctangents, read in the variable `u = y`,
before every mode** (`exp(x)*y where y^3 + x*y = 1`; without such a node the curve integrator
decides the input: `linDecide_spec`): `x = N(u)/M(u)` (`N = −A`, `M = B`, coprime),
`dx = W(u)/M(u)² du`, `W = N′M − N M′`; the integrand with `x ↦ N(u)/M(u)`, `y ↦ u`, times
`W/M²`, is printed (`u` written `x`), parsed back (a sanity guard at sample points) and its tree
checked by `Uni.EC215.xrOKN`; `Uni.EC215.xrSpecN`: the decision of a correct decider on it is the
decision for the input. `none` unless the input is of this form. -/
def a215XCurvePre (s : String) : Option (String × String) :=
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr => do
        if !pe.a215HasTr then none
        let cs0 ← (PE.add pl (.neg pr)).a179YC
        let lins0 ← cs0.mapM PE.a215LinX
        let lins := (lins0.reverse.dropWhile fun (l : ℚ × ℚ) ↦ l.1 = 0 ∧ l.2 = 0).reverse
        let n := lins.length - 1
        if n < 2 then none
        let pn0 : CPoly ℚ := CPoly.trim (lins.map fun (l : ℚ × ℚ) ↦ -l.1)
        let pm0 : CPoly ℚ := CPoly.trim (lins.map fun (l : ℚ × ℚ) ↦ l.2)
        if pm0.isEmpty || pn0.isEmpty then none
        let sc : ℚ := (if pm0.getLastD 1 < 0 then -1 else 1) *
          (((pn0 ++ pm0).map fun (c : ℚ) ↦ c.den).foldl Nat.lcm 1 : ℕ)
        let pn := CPoly.smul sc pn0
        let pm := CPoly.smul sc pm0
        let (g0, s0, t0) := CPoly.egcd pn pm
        let g0 := CPoly.trim g0
        if g0.length != 1 then none
        let c0 := g0.headD 0
        if c0 = 0 then none
        let ca := CPoly.smul (1 / c0) s0
        let cb := CPoly.smul (1 / c0) t0
        let nstr := a197PolyStr pn
        let mstr := a197PolyStr pm
        let pstr := s!"({mstr}*{mstr})"
        let dstr := a197PolyStr (Uni.EC215.wronsk pn pm)
        let estr := s!"({nstr}/{mstr})"
        let dP ← (parse dstr).toOption
        let pP ← (parse pstr).toOption
        let eP ← (parse estr).toOption
        let gP ← pe.a215Sub eP none
        let s' := "(" ++ gP.str ++ ")*(" ++ dstr ++ "/" ++ pstr ++ ")"
        let q ← (parse s').toOption
        if !peGuard (.mul gP (.mul dP (.inv pP))) q then none
        let e ← q.toUE
        if !Uni.EC215.xrOKN pn pm ca cb 1 e then none
        let eu := estr.replace "x" "u"
        some (s', s!"read as {s'}: the integral in u = y (written x), the curve being " ++
          s!"{nstr.replace "x" "y"} = x*{mstr.replace "x" "y"}, so that x = {eu}, " ++
          s!"dx = {dstr.replace "x" "u"}/{pstr.replace "x" "u"} du " ++
          "(Uni.EC215.xrSpecN, Mixed/ExpCurve215.lean, the change of variable u = y, the " ++
          "logarithms, exponentials and roots of the integrand kept with their arguments read " ++
          "in u: for every root y of the curve in every differential field generated over its " ++
          "constants by y and the values of the nodes of the read integrand, each node " ++
          "realized for d/dx, the decision below, for the integrand in u, is the decision for " ++
          "the input, for a decider proved UOK, the tree checked by xrOKN with a Bezout " ++
          "certificate for the two polynomials; an antiderivative below is in u, written x)")
      | _, _, _ => none
    | _ => none
  | _ => none

end RTB.CLI
