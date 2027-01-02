import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.CLI.Exact211
import RischTragerBronstein.Mixed.TrigTop231

/-!
# (a231) Sines and cosines of an argument in several generators of a tower

The inputs of survey208's rows "trigonometric functions of these arguments" whose argument `u`
is a polynomial in the last generator of a tower of exponentials and logarithms over `ℚ(x)`,
with a derivative of positive degree in it (`sin(exp(x) + exp(x^2))`, `sin(x*log(x) + exp(x))`,
`cos(x*exp(x) + log(x))/x`): the expression in `sin u`, `cos u` is read through
`t = exp(i u)` (`Uni.UT.read`, the reading is inside `Uni.runTrigG_spec`), and decided by
`Uni.TT231.trigTopU` (`Uni.TT231.trigTopU_ok`): both answers are theorems.

* the input is first read as a211 reads it (`a211Read`: `exp(k b)` as `exp(b)^k`; the line
  `a183GermLine` states the reading);
* `a231Gate`: the cheap gate — one argument of the sines and cosines, without sines inside,
  at most four nodes, all exponentials or logarithms;
* `a231TrigTopText`: the decision, each node of the argument tried as the last generator.

Tried only on an input that the other routes leave undecided (`Main.lean`), in every mode.
-/

namespace RTB.CLI

open Uni

/-- (a231) The gate: the argument, its expression, the expression in its sine and cosine and the
nodes. -/
def a231Gate (p : PE) : Option (PE × Uni.UE × Uni.UT × List Uni.UE) := do
  let b0 ← p.trigArgs.head?
  if !(p.trigArgs.all fun (a : PE) ↦ decide (a = b0)) then none
  if !(p.trigArgsAll == [b0]) then none
  let bU ← b0.toUE
  if bU.nodes.isEmpty then none
  let ut ← PE.toUTrig (fun (e : PE) ↦ if e = b0 then some 1 else none) p
  let nds := (bU.nodes ++ (Uni.UT.shadow bU ut).nodes).eraseDups
  if nds.length > 4 then none
  if !(nds.all fun (s : Uni.UE) ↦ match s with
      | .exp _ | .log _ => true
      | _ => false) then none
  pure (b0, bU, ut, nds)

/-- (a231) The gate on the input string. -/
def a231GateS (s : String) : Bool :=
  match parse s with
  | .ok p => (a231Gate (a211Read p)).isSome
  | .error _ => false

/-- (a231) **The sine and the cosine of an argument in several generators of a tower of
exponentials and logarithms** (survey208, "trigonometric functions of these arguments"):
`Uni.runTrigG` over `Uni.TT231.trigTopU`, each node of the argument as the last generator in
turn; the bound `12` is the search bound of `elM` for the term without `exp(i u)`. -/
def a231TrigTopText (s : String) : Option (List String) :=
  match parse s with
  | .ok p0 => do
    -- the reading of a211: `log(a^(1/k)) = log(a)/k`, `exp(k b) = exp(b)^k`
    let p := a211Read p0
    let (b0, bU, ut, nds) ← a231Gate p
    let tops := bU.nodes.eraseDups.reverse
    let (top, b) ← tops.findSome? fun (top : Uni.UE) ↦
      let pre := (nds.filter fun (s : Uni.UE) ↦ s != top).foldl Uni.UE.add (.cst 0)
      (Uni.runTrigG (Uni.TT231.trigTopU bU pre 12) bU ut).map fun (b : Bool) ↦ (top, b)
    let rd := if p == p0 then [] else
      ["read as " ++ p.str ++ " (log(a^(1/k)) = log(a)/k and exp(k b) = exp(b)^k: identities " ++
        "of the complex functions at every point, principal branches, Uni.GE.UET.logRoot_fv, " ++
        "Uni.GE.UET.expInt_fv), then:"]
    pure <| rd ++ [s!"integrand = {p.str}, an expression in the sine and the cosine of {b0.str} over " ++
        "a tower of exponentials and logarithms",
      if b then "elementary" else "not elementary",
      "[certified decision: the value of Uni.TT231.trigTopU on the parsed expression, read " ++
        "through t = exp(i u), i = root(-1, 2), u = " ++ b0.str ++ ": a Laurent polynomial " ++
        "in t whose coefficients a + i b have a, b in the tower of the exponentials and " ++
        "logarithms of the input over Q(x), last generator " ++ (ueToPE top).str ++
        "; u is a polynomial in the last generator and u' has positive degree in it; " ++
        "certificate of the level t (indepOK, checked): u' is not a rational combination of " ++
        "the derivatives of the generators, so t is transcendental over the tower with i " ++
        "adjoined; elementary iff every equation y' + i n u' y = c_n (c_n the coefficient " ++
        "of t^n, n != 0) has a solution in the tower with i adjoined — decided by division " ++
        "from the top in the last generator (MTower.rdeTop_iff) — and the term without t " ++
        "is elementary (elM) (Uni.TT231.trigTopU_ok, MTower.trigTop_sound, " ++
        "Uni.runTrigG_spec: in every differential field with S' = u'C, C' = -u'S, " ++
        "S^2 + C^2 = 1; the reading through exp(i u) is inside the theorem; both answers " ++
        "are theorems)" ++ a295Read1 p.toUET bU ut
          "RTB.CLI.A295.runTrigG (Uni.TT231.trigTopU_ok b pre N)" ++ "]"] ++ (if p == p0 then [] else [a183GermLine p0 p])
  | .error _ => none

end RTB.CLI
