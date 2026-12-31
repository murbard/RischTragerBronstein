import RischTragerBronstein.CLI.EC218
import RischTragerBronstein.Mixed.FrontNKE230

/-!
# (a230) A non-Kummer curve over an exponential, on fast rows

`a230NKExpText`: the reading and the answer of `a218NKExpText` (`CLI/EC218.lean`), on the
verified function `Curves.MT.Front.frontNKExp230W` (`Mixed/FrontNKE230.lean`): the front end
`frontNKExpW` with the derivation matrix of each basis computed on fractions reduced by the
checked fast reduction (`Mixed/NKExactTGQ230.lean`) and the candidates of `candsE230`
(`Mixed/NKCand230.lean`: those of a210 with the basis normal at `t = 0` and the shifts read on
the degrees). Same class and same statements (`frontNKExp230WLine_sound`,
`frontNKExp230WLine_valid`); `Main` calls it in the place of `a218NKExpText`.
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- (a230) **A non-Kummer curve over an exponential, with the antiderivative, on fast rows**:
the reading of `a210NKExpText` and the answer of `a218NKExpText`, computed by
`Curves.MT.Front.frontNKExp230W` (decision: `frontNKExp230WLine_sound`; antiderivative:
`frontNKExp230WLine_valid`). -/
def a230NKExpText (s : String) : Option (List String) := do
  let (es, pe, _, _, ps) ← a210Read s
  let n := ps.length
  let head := s!"integrand = {es.trim}, y a root of y^{n} + " ++
    " + ".intercalate (ps.zipIdx.reverse.filterMap fun (ai : PE × ℕ) ↦
      if ai.1.isZeroS then none
      else some (if ai.2 = 0 then s!"({ai.1.str})" else if ai.2 = 1 then s!"({ai.1.str})*y"
        else s!"({ai.1.str})*y^{ai.2}")) ++ " = 0"
  let f0 ← pe.a179YC
  let f1 := ((f0.map PE.a179Simp).reverse.dropWhile PE.isZeroS).reverse
  -- the powers `yᵏ`, `k ≥ n`, reduced by the curve
  let fs := (List.range f1.length).foldl (fun (f : List PE) _ ↦
    if f.length ≤ n then f
    else
      let top := f.getLastD (.num 0)
      let k := f.length - 1
      (a179AddC f.dropLast (List.replicate (k - n) (PE.num 0) ++
        ps.map fun (a : PE) ↦ PE.neg (PE.mul top a))).map PE.a179Simp) f1
  let psE ← ps.mapM PE.toEE
  let fsE ← fs.mapM PE.toEE
  let (b, w) ← Curves.MT.Front.frontNKExp230W Curves.MT.Front.nkLine psE fsE 3
  let anti : List String := match w with
    | none => []
    | some w =>
      (Curves.MT.Front.nkExpWShow Curves.MT.Front.nkLine psE fsE 3 w).map
          (fun (l : String) ↦ "  " ++ l.replace "theta" "y") ++
        ["  [the antiderivative: integrand = tau + (exact part)', the pieces an " ++
          "antiderivative of the trace part tau (frontNKExp230WLine_valid: the solution of " ++
          "the exact test, exactTLEVSWQ_valid, and the witness of elMWFR, elMWFR_validE)]"]
  some ([head, if b then "elementary" else "not elementary"] ++ anti ++
    ["[certified decision: the value of the verified function Curves.MT.Front.frontNKExp230 " ++
    "on the coefficients of the curve and of the integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) " ++
    "(frontNKExp230Line_sound: for every root y of the curve in every differential field " ++
    "generated over its constants by x, the exponentials and y; a single place above " ++
    "t = infinity and above t = 0, t the top exponential, nkShape, nkShape0; the power " ++
    "sums by traceCodes, checked by traceCRQ; the exact part by exactTEVQ, nk_iffTEVQ, on " ++
    "candidates proposed by candsE230 (unverified, checked by exactTEVQ: searchTEV230_sound); " ++
    "the derivation matrix on fractions reduced by the checked reduction redFZ, " ++
    "exactTGQ_correct; the trace part by elM, elM_sound; computed by frontNKExp230W, " ++
    "frontNKExp230W_dec)]"])

end RTB.CLI
