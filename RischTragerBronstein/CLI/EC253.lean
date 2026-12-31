import RischTragerBronstein.CLI.EC230
import RischTragerBronstein.Mixed.FrontNKE253
import RischTragerBronstein.Mixed.FrontNKC253

/-!
# (a253) A non-Kummer curve over an exponential: the bases reordered; constant curves by `exactTRE`

* `a253NKExpText`: the reading and the answer of `a230NKExpText` (`CLI/EC230.lean`), on the
  verified function `Curves.MT.Front.frontNKExp253W` (`Mixed/FrontNKE253.lean`: `frontNKExp230W`
  with the bases in the order of `basesG253`). Same class and same statements
  (`frontNKExp253WLine_sound`, `frontNKExp253WLine_valid`).
* `a253NKExpCText`: the same reading decided by the front end for **constant** curves
  `Curves.MT.Front.frontNKExpC253` (`Mixed/FrontNKC253.lean`: the exact test `exactTRE`, a
  different test and theorem, on candidates tried on the fast rows; `frontNKExpC253Line_sound`;
  under `frontNKExpC253Gate` the function answers for every large bound,
  `frontNKExpC253Line_decides`). Decision only (no antiderivative). `none` at once when the
  curve is not constant or not of the two shapes (`constPre253`).
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- The reading shared by the two routes: the head line, the coefficients of the curve and of
the integrand (the powers `yᵏ`, `k ≥ n`, reduced by the curve), as in `a230NKExpText`. -/
def a253Read (s : String) : Option (String × List EE × List EE) := do
  let (es, pe, _, _, ps) ← a210Read s
  let n := ps.length
  let head := s!"integrand = {es.trim}, y a root of y^{n} + " ++
    " + ".intercalate (ps.zipIdx.reverse.filterMap fun (ai : PE × ℕ) ↦
      if ai.1.isZeroS then none
      else some (if ai.2 = 0 then s!"({ai.1.str})" else if ai.2 = 1 then s!"({ai.1.str})*y"
        else s!"({ai.1.str})*y^{ai.2}")) ++ " = 0"
  let f0 ← pe.a179YC
  let f1 := ((f0.map PE.a179Simp).reverse.dropWhile PE.isZeroS).reverse
  let fs := (List.range f1.length).foldl (fun (f : List PE) _ ↦
    if f.length ≤ n then f
    else
      let top := f.getLastD (.num 0)
      let k := f.length - 1
      (a179AddC f.dropLast (List.replicate (k - n) (PE.num 0) ++
        ps.map fun (a : PE) ↦ PE.neg (PE.mul top a))).map PE.a179Simp) f1
  let psE ← ps.mapM PE.toEE
  let fsE ← fs.mapM PE.toEE
  pure (head, psE, fsE)

/-- (a253) **A non-Kummer curve over an exponential, with the antiderivative, the bases
reordered**: the reading and the answer of `a230NKExpText`, computed by
`Curves.MT.Front.frontNKExp253W` (decision: `frontNKExp253WLine_sound`; antiderivative:
`frontNKExp253WLine_valid`). -/
def a253NKExpText (s : String) : Option (List String) := do
  let (head, psE, fsE) ← a253Read s
  let (b, w) ← Curves.MT.Front.frontNKExp253W Curves.MT.Front.nkLine psE fsE 3
  let anti : List String := match w with
    | none => []
    | some w =>
      (Curves.MT.Front.nkExpWShow Curves.MT.Front.nkLine psE fsE 3 w).map
          (fun (l : String) ↦ "  " ++ l.replace "theta" "y") ++
        ["  [the antiderivative: integrand = tau + (exact part)', the pieces an " ++
          "antiderivative of the trace part tau (frontNKExp253WLine_valid: the solution of " ++
          "the exact test, exactTLEVSWQ_valid, and the witness of elMWFR, elMWFR_validE)]"]
  some ([head, if b then "elementary" else "not elementary"] ++ anti ++
    ["[certified decision: the value of the verified function Curves.MT.Front.frontNKExp253 " ++
    "on the coefficients of the curve and of the integrand as typed " ++
    "(frontNKExp253Line_sound: for every root y of the curve in every differential field " ++
    "generated over its constants by x, the exponentials and y; a single place above " ++
    "t = infinity and above t = 0, t the top exponential, nkShape, nkShape0; the power " ++
    "sums by traceCodes, checked by traceCRQ; the exact part by exactTEVQ, nk_iffTEVQ, on " ++
    "candidates proposed by candsE253 in the bases of basesG253 (unverified, checked by " ++
    "exactTEVQ: searchTEV253_sound); the derivation matrix on fractions reduced by the " ++
    "checked reduction redFZ, exactTGQ_correct; the trace part by elM, elM_sound; computed " ++
    "by frontNKExp253W, frontNKExp253W_dec)]"])

/-- (a253) **A constant non-Kummer curve over an exponential, by the exact test `exactTRE`**:
the reading of `a230NKExpText` decided by `Curves.MT.Front.frontNKExpC253`
(`frontNKExpC253Line_sound`). `none` at once outside the constant curves of the two shapes
(`constPre253`, a filter). -/
def a253NKExpCText (s : String) : Option (List String) := do
  let (head, psE, fsE) ← a253Read s
  if !Curves.MT.Front.constPre253 Curves.MT.Front.nkLine psE fsE then none
  let b ← Curves.MT.Front.frontNKExpC253 Curves.MT.Front.nkLine psE fsE 3
  some [head, if b then "elementary" else "not elementary",
    "[certified decision: the value of the verified function " ++
    "Curves.MT.Front.frontNKExpC253 on the coefficients of the curve and of the integrand as " ++
    "typed (frontNKExpC253Line_sound: for every root y of the curve in every differential " ++
    "field generated over its constants by x, the exponentials and y; a single place above " ++
    "t = infinity and above t = 0, t the top exponential, nkShape, nkShape0; the power " ++
    "sums by traceCodes, checked on the fast rows by traceCRQ, traceC_of_traceCRQ; the " ++
    "exact part by exactTREQ, nk_iffTREQ, or exactTRE, nk_iffTRE, on the candidates preTRE " ++
    "(unverified, checked: searchTREP253_sound); the trace part by elM, elM_sound; the " ++
    "curve is constant, constCurveC: for every large bound the function answers, " ++
    "frontNKExpC253Line_decides)]"]

end RTB.CLI
