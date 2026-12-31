import RischTragerBronstein.CLI.EC223
import RischTragerBronstein.Mixed.ThetaRead233

/-!
# (a233) `where` curves of degree one in one exponential: the decision in the variable `y`

`a233ThetaText`: an input `<integrand> where <F> = <G>` that `whereParts` does not read, the
equation a polynomial in `y` of degree at least 2, one node `exp(a)` in the curve and the
integrand, the curve of degree at most one in the node with the coefficient of the node free of
`y` (`exp(a) = P(y)`, `P` a polynomial in `y` over `ℚ(x)`), the integrand a polynomial in `y`
(its denominator free of `y`). The verified function `Curves.MT.Front.frontThG`
(`frontThGLine_sound`) answers:

* "elementary" with `W(y) + ∫ r`: the integrand is `(W(y))′ + r`, `r` without `y`, and `∫ r` is
  elementary in the tower (`MTower.thT_E`, `elMWFR`);
* "not elementary" when moreover `P = κ (α(y) + c + d·x)` (`κ ≠ 0` a constant, `α` monic with
  constant coefficients, `d ≠ 0` a constant; `thIrr`): the Liouville theorem in the variable `y`
  (`Differential.theta_liouville`, `MTower.thT_nec`).

Otherwise `none`, at once for an input without `where`, with another number of nodes, or with `y`
in the denominator of the integrand.
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- (a233) **The decision in the variable `y` on a `where` curve `exp(a) = P(y)`** (`y`, `y^2`,
`x*y where y^3 + y = x + exp(x)`: survey208). -/
def a233ThetaText (s : String) : Option (List String) := do
  let r ← a223Read s
  if r.de.length > 1 then none
  let a ← match (nkE r.cs (r.nu ++ r.de)).nodesOf with
    | [EE.exp a] => some a
    | _ => none
  let (b, ls) ← frontThG nkLine (thDisp nkLine 3) r.cs r.nu r.de 3
  let wS := ls.headD "0"
  if b then
    let pieces := (ls.drop 1).filterMap fun (l : String) ↦
      let v := ": ".intercalate ((l.splitOn ": ").drop 1)
      if v == "0" || v == "" then none else some v
    let all := (if wS == "0" then [] else [wS]) ++ pieces
    let note := if pieces.any (fun (p : String) ↦ (p.splitOn "t0").length > 1) then
      [s!"  (t0 := {(EE.exp a).toStr})"] else []
    some ([r.head, "elementary", s!"  antiderivative = {joinSum all}"] ++ note ++
      ["[certified decision: the value true of the verified function " ++
      "Curves.MT.Front.frontThG on the coefficients of the curve and of the integrand as " ++
      "typed (frontThGLine_sound: for every root y of the curve in every differential field " ++
      "generated over its constants by x, the exponential t0 of the input and y, the " ++
      "integrand has an elementary integral; MTower.thT_E: the curve is t0 = P(y), P a " ++
      "polynomial in y over Q(x), so y is transcendental over Q(x) with y' = Gn(y)/Gd(y), " ++
      s!"and the integrand is the derivative of W(y) = {wS} plus a term r without y, an " ++
      "identity of polynomials in y checked exactly, T233.thFin; the integral of r in the " ++
      "tower by elMWFR, its witness printed after W(y); the coefficients of W found by " ++
      "Risch equations over Q(x), not trusted; the printing of W and of the witness is not " ++
      "verified, and the antiderivative line above, assembled from that printing by " ++
      "unverified code, is not covered by a theorem)]"])
  else
    some [r.head, "not elementary",
      "[certified decision: the value false of the verified function " ++
      "Curves.MT.Front.frontThG on the coefficients of the curve and of the integrand as " ++
      "typed (frontThGLine_sound: for every root y of the curve in every differential field " ++
      "generated over its constants by x, the exponential t0 of the input and y; the " ++
      "decision in the variable y: the curve is t0 = P(y) with P = k (alpha(y) + c + d x), " ++
      "alpha monic with constant coefficients, k and d nonzero constants, irreducible over C(x) for " ++
      "every field of constants C, thIrr_spec: a single place above t0 = 0, the field is " ++
      "C(x)(y) with y' = Gn(y)/Gd(y), and by the Liouville theorem in the variable y, " ++
      "Differential.theta_liouville, an elementary integral forces integrand = (W(y))' + r " ++
      "with W a polynomial in y over C(x) and r in C(x) with an elementary integral, " ++
      "MTower.thT_nec; the coefficients of W solve Risch equations over C(x) from the top " ++
      s!"down, Th233.rde_of_form: here W(y) = {wS} is forced up to its term without y, and " ++
      "either the next equation has no solution, the solver prdeC refusing, or the remainder " ++
      "is not free of y, T233.thFin, or its term r without y has no elementary integral, " ++
      "elMWFR)]"]

end RTB.CLI
