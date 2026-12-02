import RischTragerBronstein.Mixed.UnifiedBirat
import RischTragerBronstein.Mixed.UnifiedSqrtQuick

/-!
# A gate for the constant curves whose poles are irrational (untrusted, no decision)

`g(exp x)` with one square root of a polynomial with rational coefficients in `exp x` of degree
at least 4 (a constant curve of genus at least 1): the route of the constant quartics
(`uDecideCQ4`, session 17) refuses at its gate `q4FieldOK` when the poles of the coefficient
are not small rationals with at most two classes of non-square values (`√(e⁴ˣ + eˣ + 2)/(e²ˣ − 2)`:
the field of the poles has degree 8), and the route of degree at least 5 (`uDecideCH`) works
over the field of the ordinates of rational poles. On such inputs every route after them ran
without end (the torsion oracles over the tower in `depDecide`, `uDecideCH` over the field of
the ordinates). `constRefuse` names them; the tool answers *no answer* at once. Nothing is
proved and no decision depends on it.
-/

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC GenAnti

/-- The poles of `t` on `y² = p` outside the branch points are small rationals (`n/d`,
`|n| ≤ 12`, `d ≤ 4`, found by evaluation). -/
def ratPolesOK (p : CPoly ℚ) (t : EE) : Bool :=
  match kumData 2 p t with
  | some AD =>
    let S := sqfreePart (CPoly.trim (Jac.nbPartK p AD.2))
    let cands : List ℚ := ((List.range 25).flatMap fun i ↦ [1, 2, 3, 4].map fun d ↦
      (((i : ℤ) - 12 : ℤ) : ℚ) / d).dedup
    let rs := cands.filter fun c ↦ Kron.evalC AD.2 c = 0 ∧ Kron.evalC p c ≠ 0
    decide (rs.length + 1 = (CPoly.trim S).length)
  | none => false

end Curves.MT.Front

namespace Uni

open UE Curves.MT.Front

/-- `P` on the curve of `g(v)/v` (`uDecideE0G`'s reading of `g(exp x)`): `false` when the
reading does not apply. -/
def onConstCurve (P : CPoly ℚ → Curves.MT.Front.EE → Bool) (e : UE) : Bool :=
  (uDecideE0G (fun e' ↦ match e'.nodes.eraseDups with
    | [.root 2 a] => (polyOf a).bind fun q ↦ (toEE (.root 2 a) e').map (P (CPoly.trim q))
    | _ => none) e) == some true

/-- **The gate**: a constant curve of degree 4 whose poles fail `q4FieldOK`, or of degree at
least 5 whose poles are not small rationals. -/
def constRefuse (e : UE) : Bool :=
  if sqrtConstRad 4 e && !sqrtConstRad 5 e then
    onConstCurve (fun q t ↦ !q4FieldOK q t) e
  else if sqrtConstRad 5 e then
    onConstCurve (fun q t ↦ !ratPolesOK q t) e
  else false

end Uni
