import RischTragerBronstein.CLI.KRed221
import RischTragerBronstein.Mixed.ExpRad253

/-!
# (a253) The text of `Uni.uDecideE0Eig`: a radical of a polynomial in `exp x`, radicand not squarefree

`a253ExpRadText s`: the input `s` (a root form; a `where` curve `yⁿ = p(exp x)` arrives here as a
root form, `a179WherePre`) is parsed, `exp(k x)` read as `exp(x)ᵏ`, and decided by
`Uni.uDecideE0Eig` (`Uni.uDecideE0Eig_ok`): `g(exp x)` as `g(v)/v`, an eigenfunction sum on
`yⁿ = p(v)`. Answers only when the radicand `p(v)` is **not squarefree** (the Kummer routes over
an exponential decide the squarefree ones, with their own texts) and, by default, only
*not elementary* (the elementary ones are answered by the other routes with an antiderivative
in the tower); `none` at once otherwise
(the gate: the words `exp` and a radical in the input, then the syntactic test of
`Uni.uDecideE0G`).
-/

namespace RTB.CLI

/-- (a296) The expression `Uni.uDecideE0Eig` is run on for the input `p` (the code of
`a253ExpRadText`, named so that `a296E0Eig` of `CLI/E0Eig296.lean` relates that very expression
to the typed tree). -/
def a253UE (p : PE) : Option Uni.UE := do
  if !p.trigArgs.isEmpty then none
  let ueA : Option Uni.UE := p.toUE
  let ueB : Option Uni.UE := do
    let es ← p.expArgs.mapM PE.polyArg?
    let bE ← polyBase es
    if CPoly.trim bE != [0, 1] then none
    let kE : PE → Option ℚ := fun (e : PE) ↦ do polyRatio bE (← e.polyArg?)
    let bU ← (PE.ofPoly bE).toUE
    let up ← p.toUP kE
    pure (up.read bU)
  ([ueA, ueB].filterMap id).find? fun (u : Uni.UE) ↦ (Uni.uDecideE0Eig u).isSome

/-- (a253) See the header. -/
def a253ExpRadText (s : String) (nonElemOnly : Bool := true) : Option (List String) :=
  if (s.splitOn "exp").length < 2 then none else
  match parse s with
  | .error _ => none
  | .ok p => do
    let ue ← a253UE p
    let b ← Uni.uDecideE0Eig ue
    -- an elementary one is left to the other routes (they print the antiderivative in the
    -- tower; `nonElemOnly = false` prints the antiderivative in `v` instead)
    if b && nonElemOnly then none
    let u0 := Uni.expSubE ue
    let (inner, _, nsq) ← a189EigSumText (ueToPE u0)
    if !nsq then none
    let verdict : String := if b then "elementary" else "not elementary"
    -- the text of a189 for `g(v)/v` (its verdict must be the one printed here)
    if !inner.contains verdict || inner.contains (if b then "not elementary" else "elementary")
    then none
    let innerB : List String := (inner.filter fun (l : String) ↦ l != verdict).map
      fun (l : String) ↦
        if l.startsWith "[" then l
        else s!"[in the variable v = exp(x), written x: {l}]"
    pure ([s!"integrand = {p.str}", verdict,
      "[certified decision: the value of Uni.uDecideE0Eig on the parsed expression, exp(k*x) " ++
        "read as the k-th power of exp(x) (Uni.uDecideE0Eig_ok): g(exp x) decided as g(v)/v in " ++
        "the variable v = exp(x) (Uni.uDecideE0G_ok), an eigenfunction sum on a radical curve " ++
        "whose radicand is not squarefree (Uni.uDecideEigSum_ok); the lines below are the " ++
        "decision for g(v)/v, with v written x" ++
        (if b then "; an antiderivative F(v) there gives the antiderivative F(exp(x)) here]"
          else "]")] ++ innerB)

end RTB.CLI
