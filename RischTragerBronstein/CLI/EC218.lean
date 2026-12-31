import RischTragerBronstein.CLI.EC210
import RischTragerBronstein.Mixed.DrvRead218
import RischTragerBronstein.Mixed.FrontNKEW218

/-!
# (a218) The derivative reading without the condition `y′ ≠ 0`; the antiderivative over an exponential

`a218DrvText` is `a210DrvText` (`CLI/EC210.lean`) on the verified function
`Curves.MT.Front.frontDrvB` (`Mixed/DrvRead218.lean`): besides `f = R(y) y′` (`drvChk`) it checks
that no root of the curve has derivative `0` (`drvNZ`: the curve with its coefficients
differentiated has no root in common with the curve), so that the answer "elementary" holds for
every root `y` of the curve (`frontDrvBLine_sound`) and the certificate line no longer carries the
condition `y′ ≠ 0`. It also prints `∫ R(u) du` (the total integrator of rational functions,
`integrateText`, on `R`) read at `u = y`. When the check `drvNZ` does not pass (a factor of the
curve with constant coefficients), the answer is the conditional one of `a210DrvText`
(`frontDrvBLine_cond`), from the same computation.

`a218NKExpText` is `a210NKExpText` on `Curves.MT.Front.frontNKExpW`
(`Mixed/FrontNKEW218.lean`): the same decision, and the antiderivative of an elementary answer.
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- (a218) `∫ R(x) dx` as printed by the total integrator of rational functions, with `x`
written `u`; `none` if it prints no base part. -/
def a218RatAnti (rstr : String) : Option String :=
  let pre := "base (rational in x): "
  (integrateText rstr).findSome? fun (l : String) ↦
    let l' := l.trimLeft
    if l'.startsWith pre then some ((l'.drop pre.length).replace "x" "u") else none

/-- (a218) **The derivative reading, unconditional** (survey194 w015, w019; a210 Not done 6):
the input read as `a210DrvText` reads it, and the verified function
`Curves.MT.Front.frontDrvB` over the line (one computation): `f = R(y) y′` with `R ∈ ℚ(u)`
(`drvFind`, `drvChk`) and the outcome of the check `drvNZ` that no root of the curve has
`y′ = 0`. Then `∫ f = ∫ R(u) du` at `u = y`: elementary, for every root `y` of the curve when the
check passed (`frontDrvBLine_sound`), else for every root with `y′ ≠ 0`
(`frontDrvBLine_cond`, the certificate line of `a210DrvText`). -/
def a218DrvText (s : String) : Option (List String) := do
  let (es, pe, ls, rs, ps) ← a210Read s
  let nd ← pe.a189YQ
  let cl : List PE → List PE := fun (l : List PE) ↦
    ((l.map PE.a179Simp).reverse.dropWhile PE.isZeroS).reverse
  let psE ← ps.mapM PE.toEE
  let nuE ← (cl nd.1).mapM PE.toEE
  let deE ← (cl nd.2).mapM PE.toEE
  let (r, sd, nz) ← Curves.MT.Front.frontDrvB Curves.MT.Front.nkLine psE nuE deE
  let rstr := s!"{a210QPoly r}/{a210QPoly sd}"
  let anti := match a218RatAnti rstr with
    | some a => [s!"  antiderivative = {a}  (the integral of R(u) du as printed by the " ++
        "total integrator of rational functions integrateTF, x written u, to be read at " ++
        "u = y; a display by unverified code, not covered by a theorem: the certificate " ++
        "below is the decision alone)"]
    | none => []
  let cert :=
    if nz then
      "[certified decision: the value of the verified function Curves.MT.Front.frontDrvB " ++
        "on the coefficients of the curve and of the integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) " ++
        "(frontDrvBLine_sound, drv_elemU: R proposed by drvFind and checked by drvChk, " ++
        "Nu s(y) = r(y) y' De modulo the curve with y' = dTheta(y), s != 0; the curve " ++
        "with its coefficients differentiated has no root in common with the curve, " ++
        "checked by drvNZ, drvNZ_sound: no root of the curve has y' = 0; then R(y) y' has " ++
        "an elementary integral, by the change of " ++
        "derivation (1/y') d/dx and hasElementaryIntegral_rational_in; for every root y " ++
        "of the curve in every differential field generated over its constants by x, the " ++
        "exponentials and logarithms of the input and y)]"
    else
      "[certified decision: the value of the verified function Curves.MT.Front.frontDrvB " ++
        "on the coefficients of the curve and of the integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) " ++
        "(frontDrvBLine_cond, drv_elem: R proposed by drvFind and checked by drvChk, " ++
        "Nu s(y) = r(y) y' De modulo the curve with y' = dTheta(y), s != 0; then " ++
        "R(y) y' has an elementary integral, by the change of derivation (1/y') d/dx and " ++
        "hasElementaryIntegral_rational_in; for every root y of the curve with y' != 0 " ++
        "in every differential field generated over its constants by x, the exponentials " ++
        "and logarithms of the input and y)]"
  some ([s!"integrand = {es.trim}, y a root of the curve {ls.trim} = {rs.trim}",
    "elementary",
    s!"  the integrand is R(y) y' with R(u) = {rstr.replace "x" "u"}: the integral is " ++
      "that of the rational function R(u) du at u = y"] ++ anti ++ [cert])

/-- (a218) **A non-Kummer curve over an exponential, with the antiderivative**: the reading
and the answer of `a210NKExpText`, on the verified function `Curves.MT.Front.frontNKExpW`
(`Mixed/FrontNKEW218.lean`), which decides as `frontNKExp` (`frontNKExpW_dec`,
`frontNKExpWLine_sound`) and, for an elementary answer, returns the antiderivative carried by
the certificate: the antiderivative of the trace part (`elMWFR`) and the exact part
`∑ Yₖ yᵏ` (the solution of the exact test `exactWREVLSW` on the accepted candidate), valid by
`frontNKExpWLine_valid`. -/
def a218NKExpText (s : String) : Option (List String) := do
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
  let (b, w) ← Curves.MT.Front.frontNKExpW Curves.MT.Front.nkLine psE fsE 3
  let anti : List String := match w with
    | none => []
    | some w =>
      (Curves.MT.Front.nkExpWShow Curves.MT.Front.nkLine psE fsE 3 w).map
          (fun (l : String) ↦ "  " ++ l.replace "theta" "y") ++
        ["  [the antiderivative: integrand = tau + (exact part)', the pieces an " ++
          "antiderivative of the trace part tau (frontNKExpWLine_valid: the solution of " ++
          "the exact test, exactTLEVSW_valid, and the witness of elMWFR, elMWFR_validE)]"]
  some ([head, if b then "elementary" else "not elementary"] ++ anti ++
    ["[certified decision: the value of the verified function Curves.MT.Front.frontNKExp " ++
    "on the coefficients of the curve and of the integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) " ++
    "(frontNKExpLine_sound: for every root y of the curve in every differential field " ++
    "generated over its constants by x, the exponentials and y; a single place above " ++
    "t = infinity and above t = 0, t the top exponential, nkShape, nkShape0; the power " ++
    "sums by traceCodes, checked by traceC; the exact part by exactTEV, nk_iffTEV, on " ++
    "candidates proposed by candsE (unverified, checked by exactTEV: searchTEVQ_sound); " ++
    "the trace part by elM, elM_sound; computed by frontNKExpW, frontNKExpW_dec)]"])

end RTB.CLI
