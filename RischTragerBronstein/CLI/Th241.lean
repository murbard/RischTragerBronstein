import RischTragerBronstein.CLI.Th233
import RischTragerBronstein.Mixed.ThetaRead241
import RischTragerBronstein.Computable.RatRoots

/-!
# (a241) `where` curves `exp(a) = p ∏ (y − a_j)^{μ_j}`: the decision in the variable `y` with
several places above the exponential

`a241ThetaText`: the inputs of `a233ThetaText` (one node `exp(a)` in the curve and the integrand,
the curve of degree at most one in the node with the coefficient of the node free of `y`, the
integrand a polynomial in `y`), when the polynomial `P` of the curve `exp(a) = P(y)` splits over
`ℚ(x)` (`y^3 + y^2 = x^2*exp(x)`: `P = y²(y + 1)/x²`). The roots of `P` in `ℚ(x)` are found by
unverified code (`Curves.MT.P241.roots`: a rational root at a point, lifted as a power series,
checked) and handed to the verified function `Curves.MT.Front.frontThM`
(`frontThMLine_sound`), which checks the factorization and answers "elementary" with
`W(y) + ∑ γ_j log(y − a_j) + ∫ ρ` or "not elementary".
-/

namespace Curves.MT.P241

open Curves.MT.P223 Curves.MT.Front

/-- `p(z)` for `p ∈ ℚ[x][y]`, `z ∈ ℚ[x]`. -/
def bEval (p : BP) (z : QX) : QX :=
  p.foldr (fun a acc ↦ CPoly.add a (CPoly.mul z acc)) []

/-- `p(z)` modulo `x^k`. -/
def bEvalT (k : ℕ) (p : BP) (z : QX) : QX :=
  p.foldr (fun a acc ↦ (CPoly.add a (CPoly.mul z acc)).take k) []

/-- `p(x + c)`. -/
def qShift (c : ℚ) (p : QX) : QX :=
  p.foldr (fun a acc ↦ CPoly.add [a] (CPoly.mul [c, 1] acc)) []

/-- `p(c)`. -/
def qAt (p : QX) (c : ℚ) : ℚ := p.foldr (fun a acc ↦ a + c * acc) 0

def qPow (p : QX) : ℕ → QX
  | 0 => [1]
  | k + 1 => CPoly.mul p (qPow p k)

/-- The power series root of `C` (monic in `y`, already shifted) with value `z0` at `x = 0`, to
the order `D`; `d0 = ∂_yC(0, z0) ≠ 0`. -/
def lift (C : BP) (z0 d0 : ℚ) (D : ℕ) : QX :=
  (List.range D).foldl (fun z k ↦
    let e := (bEvalT (k + 2) C z).getD (k + 1) 0
    (z ++ (List.replicate (k + 1 - z.length) 0)) ++ [-e / d0]) [z0]

/-- The multiplicity of the root `z` of `C`. -/
def mult (C : BP) (z : QX) : ℕ → ℕ
  | 0 => 0
  | f + 1 => if qZ (bEval C z) then mult (bDy C) z f + 1 else 0

/-- **The roots in `ℚ(x)` of `∑ uᵢ yⁱ`, `uᵢ` the coefficients `cs` with the node read as `0`,
with their multiplicities** (unverified; `none` unless the polynomial splits over `ℚ(x)`). -/
def roots (node : EE) (cs : List EE) : Option (List (EE × ℕ)) := do
  let us ← cs.mapM fun c ↦ (evR node (rQ 0) c).map rNorm
  let nd : List (QX × QX) := us.map fun u ↦ (qT (u.1.getD 0 []), qT (u.2.getD 0 []))
  if nd.any (fun u ↦ qZ u.2) then none
  let L0 := nd.foldl (fun acc u ↦ CPoly.mul acc u.2) [1]
  let B : BP := bT (nd.map fun u ↦ qT (CPoly.mul u.1 (qDiv L0 u.2)))
  let n := B.length - 1
  if n < 1 then none
  let lc := B.getLastD []
  -- `z = lc · y` is a root of the monic `C`
  let C : BP := ((B.take n).zipIdx.map fun (ai : QX × ℕ) ↦
    qT (CPoly.mul ai.1 (qPow lc (n - 1 - ai.2)))) ++ [[1]]
  let D := ((C.take n).zipIdx.map fun (ai : QX × ℕ) ↦
    (qDeg ai.1 + (n - ai.2) - 1) / (n - ai.2)).foldl max 0
  let Cs : BP := match bDiv C (bGcd C (bDy C)) with
    | some q => bMonic q
    | none => C
  let c0 ← (List.range 40).find? fun (c : ℕ) ↦
    let p0 : QX := Cs.map fun a ↦ qAt a (c : ℚ)
    !(qZ lc) && qAt lc (c : ℚ) != 0 && qDeg (qGcd p0 (CPoly.deriv p0)) == 0
  let c : ℚ := (c0 : ℚ)
  let Csh : BP := Cs.map (qShift c)
  let p0 : QX := Csh.map fun a ↦ a.headD 0
  let dp0 := CPoly.deriv p0
  let zs : List QX := ((CPoly.ratRootsQ p0).eraseDups.filter fun z0 ↦ qAt p0 z0 == 0).filterMap
    fun z0 ↦
      let z := qT (qShift (-c) (lift Csh z0 (qAt dp0 z0) D))
      if qZ (bEval C z) then some z else none
  let rs : List (EE × ℕ) := zs.map fun z ↦
    let g := qGcd z lc
    let g := if qZ g then [1] else g
    let nu := qDiv z g
    let de := qDiv lc g
    let k := de.getLastD 1
    let nu := qT (CPoly.smul (1 / k) nu)
    let de := qT (CPoly.smul (1 / k) de)
    ((if de.length ≤ 1 then qEE nu else EE.mul (qEE nu) (EE.inv (qEE de))), mult C z (n + 1))
  if (rs.map Prod.snd).sum != n then none
  pure rs

end Curves.MT.P241

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- (a241) **The decision in the variable `y` on a `where` curve `exp(a) = P(y)`, `P` split over
`ℚ(x)`** (`y where y^3 + y^2 = x^2*exp(x)`). `none`, at once, unless `P` has all its roots in
`ℚ(x)` and at least two of them. -/
def a241ThetaText (s : String) : Option (List String) := do
  let r ← a223Read s
  if r.de.length > 1 then none
  let a ← match (nkE r.cs (r.nu ++ r.de)).nodesOf with
    | [EE.exp a] => some a
    | _ => none
  let rs ← P241.roots (EE.exp a) r.cs
  if rs.length < 2 then none
  let (b, ws, gs, ps) ← frontThM nkLine (thDispM nkLine 3) r.cs r.nu r.de rs 3
  let wS := ws.headD "0"
  let wS := if wS == "" then "0" else wS
  let rtS : List String := rs.map fun (x : EE × ℕ) ↦ x.1.toStr
  let lin : String → String := fun (a : String) ↦ if a == "0" then "y" else s!"y - ({a})"
  let facS := " ".intercalate (rs.map fun (x : EE × ℕ) ↦
    (if x.1.toStr == "0" then "y" else s!"(y - ({x.1.toStr}))") ++
      (if x.2 = 1 then "" else s!"^{x.2}"))
  if b then
    let logs := (gs.zip rtS).filterMap fun (ga : String × String) ↦
      if ga.1 == "0" || ga.1 == "" then none else some s!"({ga.1})*log({lin ga.2})"
    let pieces := ps.filterMap fun (l : String) ↦
      let v := ": ".intercalate ((l.splitOn ": ").drop 1)
      if v == "0" || v == "" then none else some v
    let all := (if wS == "0" then [] else [wS]) ++ logs ++ pieces
    let all := if all.isEmpty then ["0"] else all
    let note := if pieces.any (fun (p : String) ↦ (p.splitOn "t0").length > 1) then
      [s!"  (t0 := {(EE.exp a).toStr})"] else []
    some ([r.head, "elementary", s!"  antiderivative = {joinSum all}"] ++ note ++
      ["[certified: decision, the value true of the verified function " ++
      "Curves.MT.Front.frontThM on the coefficients of the curve and of the integrand as " ++
      "typed (frontThMLine_sound: for every root y of the curve in every differential field " ++
      "generated over its constants by x, the exponential t0 of the input and y, the " ++
      "integrand has an elementary integral; MTower.thTM_E: the curve is t0 = P(y), " ++
      s!"P = p {facS} with p free of y, the factorization proposed by unverified code and " ++
      "checked exactly, T241.mGate, so y is transcendental over Q(x) with y' = Gn(y)/Gd(y), " ++
      s!"and the integrand is the derivative of W(y) = {wS} plus sum g_j (y - a_j)'/(y - a_j) " ++
      "with constants g_j plus a term r without y, an identity of polynomials in y checked " ++
      "exactly, T241.finOK; the integral of r in the tower by elMWFR, its witness printed " ++
      "last; the coefficients of W found by Risch equations over Q(x), not trusted; the " ++
      "printing of W, of the logarithms and of the witness is not verified)]"])
  else
    some [r.head, "not elementary",
      "[certified decision: the value false of the verified function " ++
      "Curves.MT.Front.frontThM on the coefficients of the curve and of the integrand as " ++
      "typed (frontThMLine_sound: for every root y of the curve in every differential field " ++
      "generated over its constants by x, the exponential t0 of the input and y; the " ++
      s!"decision in the variable y: the curve is t0 = P(y), P = p {facS} with p free of y, " ++
      "the factorization proposed by unverified code and checked exactly, T241.mGate: the " ++
      "places above t0 = 0 are the y = a_j, all rational, the field is C(x)(y) with " ++
      "y' = Gn(y)/Gd(y), and by the Liouville theorem in the variable y with these special " ++
      "places, Differential.theta_liouville_multi, an elementary integral forces integrand = " ++
      "(W(y))' + sum g_j (y - a_j)'/(y - a_j) + r with W a polynomial in y over C(x), " ++
      "constants g_j and r in C(x) with an elementary integral, MTower.thTM_nec; the " ++
      "coefficients of W solve Risch equations over C(x) from the top down, " ++
      s!"Th241.rde_of_formE: here W(y) = {wS} is forced up to its term without y, and " ++
      "either the next equation has no solution, the solver prdeC refusing, or the remainder " ++
      "is not of that form, T241.finOK, or its term r without y has no elementary integral, " ++
      "elMWFR)]"]

end RTB.CLI
