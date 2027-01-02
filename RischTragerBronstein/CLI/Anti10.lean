import RischTragerBronstein.Mixed.RelAnti232

/-!
# (a232) Printing the antiderivatives of the relation routes

`Uni.RA232.uRelTXA`, `uRelXEWKA`, `uRelXA` return, with the decision of `uDecideRelTX`,
`uDecideRelXEWK`, `uDecideRelX`, an antiderivative `G + ∑ c log D` (`Uni.RA232.Anti`) when the
checks of the decision prove one (`uRelTXA_anti`, `uRelXEWKA_anti`, `uRelXA_anti`). Here the
text of the answer; the printer `sh` of an expression is a parameter (it lives in
`CLI/Parse.lean`, which imports this file). Display only: nothing here is trusted.
-/

namespace Anti10

/-- (Display only.) An expression without its factors `1` and its terms `0`, inside the
nodes too. -/
def tidy : Uni.UE → Uni.UE
  | .mul a b =>
    let a' := tidy a
    let b' := tidy b
    if a' = .cst 0 || b' = .cst 0 then .cst 0
    else if a' = .cst 1 then b' else if b' = .cst 1 then a'
    else if a' = .cst (-1) then .neg b' else .mul a' b'
  | .add a b =>
    let a' := tidy a
    let b' := tidy b
    if a' = .cst 0 then b' else if b' = .cst 0 then a' else .add a' b'
  | .inv a => .inv (tidy a)
  | .neg a => .neg (tidy a)
  | .root n a => .root n (tidy a)
  | .exp a => .exp (tidy a)
  | .log a => .log (tidy a)
  | .atan a => .atan (tidy a)
  | e => e

def qS (q : ℚ) : String := if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

/-- The text of `G + ∑ c log D`. -/
def antiStr (sh : Uni.UE → String) (A : Uni.RA232.Anti) : String :=
  let gs := sh A.1
  let g := if gs == "0" then "" else gs
  let s := (A.2.filter fun (cD : ℚ × Uni.UE) ↦ decide (cD.1 ≠ 0)).foldl
    (fun (acc : String) (cD : ℚ × Uni.UE) ↦
      let t := (if cD.1 = 1 ∨ cD.1 = -1 then "" else qS |cD.1| ++ "*") ++
        "log(" ++ sh cD.2 ++ ")"
      if acc.isEmpty then (if cD.1 < 0 then "-" ++ t else t)
      else acc ++ (if cD.1 < 0 then " - " else " + ") ++ t) g
  if s.isEmpty then "0" else s

/-- The answer lines after the line of the integrand: the decision, and the antiderivative
with its theorem `thm` when there is one. (a294) `rs`: the end of the tag of the antiderivative
when it is also proved for the function typed (`RTB.CLI.a294AntiS`, `CLI/Read294.lean`). -/
def relAns (sh : Uni.UE → String) (b : Bool) (A : Option Uni.RA232.Anti) (thm : String)
    (rs : String := "") : List String :=
  match b, A with
  | true, some A =>
    ["elementary; antiderivative:", "  " ++ antiStr sh A,
      -- (a290) the expression the theorem is applied to: the one of the decision tag that
      -- follows (`Uni.UP.read` of the parse, `exp(k b)` the `k`-th power of the node `exp b`;
      -- `uRel…A_fst`: the decision is the first component of the same value)
      "[certified antiderivative: " ++ thm ++ " on the expression with exp(k*b) the k-th " ++
        "power of exp(b), the expression of the decision tag below: the integrand equals " ++
        "G' + sum c D'/D for " ++
        "the printed G + sum c log(D), in every differential field of characteristic zero " ++
        "with x' = 1 realizing its nodes, any choice of the roots; these are the identities " ++
        "of the checks the decision makes (relCheck_eq / relCheckT_eq: e = sum c D'/D + e'; " ++
        "exactKQ_eq: e' = (q F)' with q the ratio of the cross multiplication), nothing is " ++
        "differentiated or compared again" ++ rs ++ "]"]
  | b, _ => [if b then "elementary" else "not elementary"]

end Anti10
