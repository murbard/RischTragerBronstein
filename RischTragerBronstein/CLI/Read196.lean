import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.Read196

/-!
# (a196) Two cheap normalizations before every mode

`a196Pre` is applied by `Main.answer` after a179's readings, in every mode: the input read with

* `root(∏ aᵢ^{n jᵢ}, n) = ∏ aᵢ^{jᵢ}` for a radicand with an exponential whose factors, grouped,
  have exponents multiple of the order (`(tanh(u)²)^(3/2) = tanh(u)³`, survey194 r6002);
* `root(exp u, n) = exp(u/n)` when every root is such a node (`√(exp(x(x² + 2))) =
  exp(x(x² + 2)/2)`, survey194 w470, w496);
* two radicals of one order of radicands with the same exponentials, `root(A, n)^p root(B, n)^q`
  with `n | p + q`, merged: `root(A/B, n)^p B^((p+q)/n)` (`sinh(u)^a cosh(u)^b =
  tanh(u)^a cosh(u)^(a+b)`, survey194 w289, r6000),

each an identity of the complex functions near a real point where the arguments named are
positive reals (`Mixed/Read196.lean`), checked at one rational point `z₀` for all the steps:
the input and the reading have an elementary integral together at `z₀`, each over the
differential field of its own node functions (`Uni.GE.hei_rootProdRad`, `Uni.GE.hei_rootExp`,
`Uni.GE.hei_mrg`). The read expression is printed, parsed back and checked against the printed
tree at sample points (`peGuard`), as a179's readings are.
-/

namespace RTB.CLI

open Uni Uni.GE Uni.RM Uni.CR179

/-- Does the expression have an exponential node? -/
def a196HasExp (a : UE) : Bool := a.nodes.any fun (s : UE) ↦ s matches .exp _

/-- The exponential nodes of an expression, without repetition. -/
def a196Exps (a : UE) : List UE := (a.nodes.filter fun (s : UE) ↦ s matches .exp _).eraseDups

/-- The root nodes of an expression, without repetition. -/
def a196Roots (a : UE) : List UE := (a.nodes.filter fun (s : UE) ↦ s matches .root _ _).eraseDups

/-- (a196) The candidate points `z₀` of the checks. -/
def a196Pts : List ℚ := [1, 2, 1 / 2, 3, 1 / 3, 5, 1 / 5, 10, -1, -2, -1 / 2, -3, -1 / 3, -5]

/-- (a196) Step 1, `root(∏ aᵢ^{n jᵢ}, n) = ∏ aᵢ^{jᵢ}`, for a radicand with an exponential:
the replacement made, with the conditions to check at a point (`rposChk` of the factors of the
radicand, `goodChk` before and after). -/
def a196PowRad (e : UE) : Option (UE × List (ℚ → Bool)) :=
  (a196Roots e).findSome? fun (o : UE) ↦
    match o with
    | .root n R => do
      if n < 2 || !a196HasExp R then none
      let r ← rootProdRad n R
      let e' := replU o r e
      if e' = e then none
      pure (e', [fun (t : ℚ) ↦ (fl R).all (fun (ak : UE × ℤ) ↦ rposChk t ak.1) &&
        goodChk [] t e && goodChk [] t e'])
    | _ => none

/-- (a196) Step 2, `root(exp u, n) = exp(u/n)`, every such node in turn; only when every root of
the expression is such a node (with other roots the reading of a product of roots under
`ProdBranch`, `Mixed/ProdBranch.lean`, applies to the input as typed:
`2x eˣ/(√(eˣ + 2) √(eˣ)) + acosh(eˣ + 1)` is N with it, without an answer after this step). -/
def a196RootExp (e : UE) : UE × List (ℚ → Bool) :=
  if !(a196Roots e).all (fun (o : UE) ↦ o matches .root _ (.exp _)) then (e, []) else
  (a196Roots e).foldl (fun (acc : UE × List (ℚ → Bool)) (o : UE) ↦
    match o with
    | .root n (.exp u) =>
      if n = 0 then acc
      else
        let e' := replU o (.exp (.mul (.cst (1 / (n : ℚ))) u)) acc.1
        if e' = acc.1 then acc
        else (e', acc.2 ++ [fun (t : ℚ) ↦ realChk t u && goodChk [] t acc.1 && goodChk [] t e'])
    | _ => acc) (e, [])

/-- (a196) Step 3: two radicals of one order, their radicands without roots and with the same
exponentials, only as factors of the expression, merged into one. -/
def a196Merge (e : UE) : Option (UE × List (ℚ → Bool)) := do
  match a196Roots e with
  | [.root n A, .root m B] =>
    if n ≠ m || n < 2 || !a196HasExp A || a196Exps A != a196Exps B ||
        !(a196Roots A).isEmpty || !(a196Roots B).isEmpty then none
    let rA : UE := .root n A
    let rB : UE := .root n B
    let others := restE rB (restE rA (fl e))
    if others.any (fun (ak : UE × ℤ) ↦ ak.1.nodes.contains rA || ak.1.nodes.contains rB) then none
    let e' ← mrg n A B e
    if (a196Roots e').length != 1 then none
    pure (e', [fun (t : ℚ) ↦ rposChk t A && rposChk t B && goodChk [] t e && goodChk [] t e'])
  | _ => none

/-- (a196) **The readings before every mode**: the input read by the three steps that apply, at
one rational point `z₀` where all their checks pass; the read expression printed and parsed back
(`peGuard`). -/
def a196Pre (s : String) : Option (String × String) := do
  let p ← (parse s).toOption
  let e ← p.toUE
  let (e1, c1, n1) := match a196PowRad e with
    | some (e', cs) => (e', cs, ["root(prod a_i^(n j_i), n) = prod a_i^(j_i) " ++
        "(Uni.GE.rootProdRad_fv, the a_i positive reals near z0: Uni.GE.rposChk_spec; " ++
        "Uni.GE.hei_rootProdRad)"])
    | none => (e, [], [])
  let (e2, c2) := a196RootExp e1
  let n2 := if c2.isEmpty then [] else ["root(exp(u), n) = exp(u/n) (Uni.GE.rootExp_fv, u " ++
    "real and continuous at z0: Uni.GE.realChk_spec; Uni.GE.hei_rootExp)"]
  let (e3, c3, n3) := match a196Merge e2 with
    | some (e', cs) => (e', cs, ["root(A, n)^p root(B, n)^q = root(A/B, n)^p B^((p+q)/n) for " ++
        "n | p + q (Uni.GE.mrg_fv, A and B positive reals near z0: Uni.GE.rposChk_spec; " ++
        "Uni.GE.hei_mrg)"])
    | none => (e2, [], [])
  let cs := c1 ++ c2 ++ c3
  if cs.isEmpty then none
  let t ← a196Pts.find? fun (t : ℚ) ↦ cs.all fun (c : ℚ → Bool) ↦ c t
  let q0 := a155ToPE e3
  let s' := q0.str
  let q ← (parse s').toOption
  if !peGuard q0 q then none
  pure (s', "read as " ++ s' ++ " with " ++ ", ".intercalate (n1 ++ n2 ++ n3) ++
    ": identities of the complex functions near the real point z0 = " ++ qStr t ++
    " (Mixed/Read196.lean), each a reading of the whole expression or of a subterm " ++
    "(Uni.GE.fv_replU); Uni.RM.goodChk at z0 passed on the input and on each reading " ++
    "(Uni.RM.goodChk_spec), so HasElementaryIntegral holds for the input and the reading " ++
    "together at z0, each over the differential field generated by its own node functions " ++
    "(Uni.GE.hei_germ_eq'); the printed reading parsed back agrees with it at sample points " ++
    "(peGuard); the decision below is the decision for the read expression")

end RTB.CLI
