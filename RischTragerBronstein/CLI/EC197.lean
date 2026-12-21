import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.ExpCurve197

/-!
# (a197) `where` curves `P(y) = c eˣ` read in the variable `u = y`

`a197ExpCurvePre` reads `f(x, eˣ, y) where P(y) = c eˣ` (`P ∈ ℚ[y]` of degree at least 2, not a
radical or a quadratic read by `a179WherePre`, `c ∈ ℚ` nonzero; the integrand rational in `x`,
`exp(j x)` for small integers `j`, and `y`) as the integral in `u = y`,
`g(u) · pc′(u)/pc(u)` with `pc = P/c`, `g` the integrand with `x ↦ log(pc(u))`,
`exp(j x) ↦ pc(u)ʲ`, `y ↦ u` (`u` written `x`). The printed text is parsed back (a sanity guard
at sample points) and its tree checked by `Uni.EC197.ecOK`; then `Uni.EC197.ecSpec` says that
the decision of a correct decider on it is the decision for the input, for every root `y` of
the curve in every differential field generated over its constants by `x`, `eˣ` and `y`.
-/

namespace RTB.CLI

/-- (a197) A coefficient of the curve as `q₀ + k eˣ`. -/
def PE.a197Lin : PE → Option (ℚ × ℚ)
  | .num q => some (q, 0)
  | .exp .x => some (0, 1)
  | .add a b => do
    let u ← a.a197Lin
    let v ← b.a197Lin
    pure (u.1 + v.1, u.2 + v.2)
  | .neg a => do
    let u ← a.a197Lin
    pure (-u.1, -u.2)
  | .mul a b => do
    let u ← a.a197Lin
    let v ← b.a197Lin
    if u.2 = 0 then pure (u.1 * v.1, u.1 * v.2)
    else if v.2 = 0 then pure (u.1 * v.1, u.2 * v.1) else none
  | .inv a => do
    let u ← a.a197Lin
    if u.2 = 0 ∧ u.1 ≠ 0 then pure (1 / u.1, 0) else none
  | _ => none

/-- (a197) `j` when the argument of an exponential is `j x`, `j` a nonzero integer, `|j| ≤ 8`. -/
def PE.a197ExpK : PE → Option ℤ
  | .x => some 1
  | .neg a => a.a197ExpK.map (- ·)
  | .mul (.num q) .x | .mul .x (.num q) =>
    if q.den = 1 ∧ q ≠ 0 ∧ q.num.natAbs ≤ 8 then some q.num else none
  | _ => none

/-- (a197) `pʲ` as a product (an inverse for `j < 0`). -/
def a197Pow (p : PE) (j : ℤ) : PE :=
  let pos : PE := (List.range (j.natAbs - 1)).foldl (fun (acc : PE) _ ↦ .mul acc p) p
  if j < 0 then .inv pos else pos

/-- (a197) The integrand in `u = y` (written `x`): `x ↦ L`, `exp(j x) ↦ Pʲ`, `y ↦ u`. -/
def PE.a197Sub : PE → PE → PE → Option PE
  | .x, L, _ => some L
  | .num q, _, _ => some (.num q)
  | .add a b, L, P => (a.a197Sub L P).bind fun a' ↦ (b.a197Sub L P).map fun b' ↦ .add a' b'
  | .mul a b, L, P => (a.a197Sub L P).bind fun a' ↦ (b.a197Sub L P).map fun b' ↦ .mul a' b'
  | .neg a, L, P => (a.a197Sub L P).map .neg
  | .inv a, L, P => (a.a197Sub L P).map .inv
  | .root n _, _, _ => if n = 0 then some .x else none
  | .exp a, _, P => a.a197ExpK.map (a197Pow P)
  | .log _, _, _ | .sin _, _, _ | .cos _, _, _ | .atan _, _, _ => none

/-- (a197) A polynomial with rational coefficients as text, `(c₀ + c₁*x + c₂*x^2 …)`. -/
def a197PolyStr (p : CPoly ℚ) : String :=
  let ts := p.zipIdx.filterMap fun (ci : ℚ × ℕ) ↦
    if ci.1 = 0 then none
    else
      let m := if ci.2 = 0 then "" else if ci.2 = 1 then "x" else s!"x^{ci.2}"
      some (if ci.2 = 0 then s!"({qStr ci.1})" else if ci.1 = 1 then m
        else s!"({qStr ci.1})*{m}")
  "(" ++ (if ts.isEmpty then "0" else " + ".intercalate ts) ++ ")"

/-- (a197) **A `where` curve `P(y) = c eˣ` over `ℚ`, read in the variable `u = y`, before every
mode** (survey194 cause 1: `… where y⁵ + y = eˣ`, `… where y³ − 3y = eˣ`): the equation read
as a polynomial in `y` whose coefficients are rational numbers, the constant one `q₀ + k eˣ`
(`k ≠ 0`), of degree at least 2, so that `pc(y) = eˣ` with `pc = −(P − k eˣ)/k`; the integrand
rational in `x`, `exp(j x)` and `y`. The integrand `g(u) pc′(u)/pc(u)` in `u = y` is printed
(`u` written `x`), parsed back (a sanity guard at sample points) and its tree checked by
`Uni.EC197.ecOK`: the decision of the mode on it is the decision for the input
(`Uni.EC197.ecSpec`). `none` unless the input is of this form. -/
def a197ExpCurvePre (s : String) : Option (String × String) :=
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
        if (lins.drop 1).any fun (l : ℚ × ℚ) ↦ l.2 ≠ 0 then none
        let k := (lins.headD (0, 0)).2
        if k = 0 then none
        let pc : CPoly ℚ := lins.map fun (l : ℚ × ℚ) ↦ -l.1 / k
        -- `m pc` with integer coefficients (`m` the lcm of the denominators)
        let m : ℚ := ((pc.map fun (c : ℚ) ↦ c.den).foldl Nat.lcm 1 : ℕ)
        let pstr := a197PolyStr (CPoly.smul m pc)
        let dstr := a197PolyStr (CPoly.smul m (CPoly.deriv pc))
        let estr := if m = 1 then pstr else s!"({pstr}/{qStr m})"
        let pP ← (parse pstr).toOption
        let dP ← (parse dstr).toOption
        let eP ← (parse estr).toOption
        let gP ← pe.a197Sub (.log pP) eP
        let s' := "(" ++ gP.str ++ ")*(" ++ dstr ++ "/" ++ pstr ++ ")"
        let q ← (parse s').toOption
        if !peGuard (.mul gP (.mul dP (.inv pP))) q then none
        let e ← q.toUE
        -- the argument of the logarithm in the tree (as parsed back), else that of `pc`
        let a ← match e.nodes.find? (fun (n : Uni.UE) ↦ match n with
            | .log _ => true
            | _ => false) with
          | some (.log b) => some b
          | _ => pP.toUE
        if !Uni.EC197.ecOK pc m a e then none
        let pu := pstr.replace "x" "u"
        let eu := estr.replace "x" "u"
        some (s', s!"read as {s'}: the integral in u = y (written x), the curve being " ++
          s!"{estr.replace "x" "y"} = exp(x), so that exp(x) = {eu}, x = log{pu} + constant, " ++
          s!"dx = {dstr.replace "x" "u"}/{pu} du (Uni.EC197.ecSpec, Mixed/ExpCurve197.lean, the " ++
          "change of variable u = y: for every root y of the curve in every differential field " ++
          "generated over its constants by x, exp(x) and y, the decision below, for the " ++
          "integrand in u, is the decision for the input, for a decider proved UOK, the tree " ++
          s!"checked by ecOK; an antiderivative below is in u, written x, log{pstr} standing " ++
          "for x + constant)")
      | _, _, _ => none
    | _ => none
  | _ => none

end RTB.CLI
