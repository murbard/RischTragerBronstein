import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.CLI.Exact211
import RischTragerBronstein.Mixed.TrigMultiSpec240

/-!
# (a240) Sines and cosines of several arguments over a tower

The inputs of survey208's rows "trigonometric functions of these arguments" with **several**
arguments, or several multiples of one, each argument a polynomial in the last generator of a
tower of exponentials and logarithms over `ℚ(x)` (`sin(x*log(x) + exp(x))*cos(exp(x))`,
`log(x)*sin(exp(x))*cos(x*exp(x))`, `sin(exp(x) + log(x))*cos(2*exp(x) + 2*log(x))`): the
expression is read through `t_j = exp(i b_j)`, `b_j` the bases of the arguments
(`trigBasesOf`, `PE.toUTN`; the reading is inside `Uni.runTrigN_spec`), and the reading, a
Laurent polynomial in the `t_j`, is decided by `Uni.TM240.trigMultiU`
(`Uni.TM240.trigMultiU_ok`, `Uni.TM240.tDecideMulti_spec`): both answers are theorems.

* the input is first read as a211 reads it (`a211Read`; the line `a183GermLine` states the
  reading);
* `a240Gate`: the cheap gate — sines and cosines without sines inside, at most three bases, at
  most four nodes, all exponentials or logarithms, one of them in an argument;
* `a240TrigMultiText`: the decision, each node of the arguments tried as the last generator;
* `a240Race`: the two solvers of the equations side by side (the division loop of a231 with
  unreduced fractions, fast on small data, and the same loop with reduced fractions, which
  removes the "performance hole" of a231's report), the first answer.

Tried only on an input that the other routes leave undecided (`Main.lean`), in every mode.
-/

namespace RTB.CLI

open Uni

/-- (a240) The gate: the bases of the arguments, their expressions, the expression in their
sines and cosines and the nodes. -/
def a240Gate (p : PE) : Option (List PE × List Uni.UE × Uni.UTN × List Uni.UE) := do
  let args := p.trigArgs
  if args.isEmpty then none
  if !(p.trigArgsAll.length == args.length) then none
  let bk := trigBasesOf args
  if bk.1.length > 3 then none
  let bs ← bk.1.mapM PE.toUE
  if bs.all (fun (b : Uni.UE) ↦ b.nodes.isEmpty) then none
  let e ← p.toUTN bk.2
  let nds := (Uni.UTN.shadow bs e).nodes.eraseDups
  if nds.length > 4 then none
  if !(nds.all fun (s : Uni.UE) ↦ match s with
      | .exp _ | .log _ => true
      | _ => false) then none
  pure (bk.1, bs, e, nds)

/-- (a240) The gate on the input string. -/
def a240GateS (s : String) : Bool :=
  match parse s with
  | .ok p => (a240Gate (a211Read p)).isSome
  | .error _ => false

/-- (a240) **Sines and cosines of several arguments in the generators of a tower of
exponentials and logarithms**: `Uni.TM240.tDecideMulti` (`Uni.runTrigN` over
`Uni.TM240.trigMultiU`), each node of the arguments as the last generator in turn; the bound
`12` is the search bound of `elM` for the term without the `exp(i b_j)`; `fast` chooses the
solver of the equations (`Curves.MT.rdeTopB`: the two succeed on the same equations, and the
answer is a theorem for both). -/
def a240TrigMultiText (s : String) (fast : Bool) : Option (List String) :=
  match parse s with
  | .ok p0 => do
    let p := a211Read p0
    let (bases, bs, e, nds) ← a240Gate p
    let tops := (bs.flatMap fun (b : Uni.UE) ↦ b.nodes).eraseDups.reverse
    let (top, b) ← tops.findSome? fun (top : Uni.UE) ↦
      let pre := (nds.filter fun (s : Uni.UE) ↦ s != top).foldl Uni.UE.add (.cst 0)
      (Uni.TM240.tDecideMulti bs pre fast 12 e).map fun (b : Bool) ↦ (top, b)
    let as := ", ".intercalate (bases.map PE.str)
    let rd := if p == p0 then [] else
      ["read as " ++ p.str ++ " (log(a^(1/k)) = log(a)/k and exp(k b) = exp(b)^k: identities " ++
        "of the complex functions at every point, principal branches, Uni.GE.UET.logRoot_fv, " ++
        "Uni.GE.UET.expInt_fv), then:"]
    pure <| rd ++ [s!"integrand = {p.str}, an expression in the sines and the cosines of the " ++
        s!"multiples of {as} over a tower of exponentials and logarithms",
      if b then "elementary" else "not elementary",
      "[certified decision: the value of Uni.TM240.tDecideMulti on the parsed expression, read " ++
        "through t_j = exp(i b_j), i = root(-1, 2), b_j = " ++ as ++ ": a Laurent polynomial " ++
        "in the t_j whose coefficients a + i b have a, b in the tower of the exponentials and " ++
        "logarithms of the input over Q(x), last generator " ++ (ueToPE top).str ++
        "; the b_j are polynomials in the last generator; certificate of the levels t_j " ++
        "(indepM, checked): no rational relation among the b_j' and the derivatives of the " ++
        "generators involves a b_j', so the monomials in the t_j are independent " ++
        "exponentials over the tower with i adjoined; for each monomial t^m of the integrand " ++
        "(m . b)' has positive degree in the last generator (checked); elementary iff every " ++
        "equation y' + i (m . b)' y = c_m (c_m the coefficient of t^m, m != 0) has a " ++
        "solution in the tower with i adjoined — decided by division from the top in the " ++
        "last generator, by a231's solver or the same with reduced coefficients, run side " ++
        "by side (MTower.rdeTopB_iff') — and the term " ++
        "without the t_j is elementary " ++
        "(elM) (Uni.TM240.tDecideMulti_spec, Uni.TM240.trigMultiU_ok, " ++
        "MTower.trigMulti_sound, RTB240.liouP, Uni.runTrigN_spec: in every differential " ++
        "field with S_j' = b_j' C_j, C_j' = -b_j' S_j, S_j^2 + C_j^2 = 1; the reading " ++
        "through exp(i b_j) is inside the theorem; both answers are theorems)" ++
        a295ReadN p.toUET bs e
          "Uni.R295.tokm_of_tok (RTB.CLI.A295.tDecideMulti pre fast N)" ++ "]"] ++
      (if p == p0 then [] else [a183GermLine p0 p])
  | .error _ => none

/-- (a240) `a240TrigMultiText` with the two solvers, each in its own thread, for at most `ms`
milliseconds: the first answer (`none`: none in time), and whether a thread is left running
(the threads are not interrupted: the caller must not wait for them). -/
def a240Race (ms : Nat) (s : String) : IO (Option (Option (List String)) × Bool) := do
  let t1 := Task.spawn (prio := .dedicated) fun _ ↦ a240TrigMultiText s true
  let t2 := Task.spawn (prio := .dedicated) fun _ ↦ a240TrigMultiText s false
  let t0 ← IO.monoMsNow
  let mut step : UInt32 := 1
  repeat
    if ← IO.hasFinished t1 then return (some t1.get, !(← IO.hasFinished t2))
    if ← IO.hasFinished t2 then return (some t2.get, !(← IO.hasFinished t1))
    if (← IO.monoMsNow) - t0 > ms then return (none, true)
    IO.sleep step
    if step < 20 then step := step + 1
  return (none, true)

end RTB.CLI
