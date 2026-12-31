import RischTragerBronstein.CLI.NK193
import RischTragerBronstein.Mixed.FrontNKRes219
import RischTragerBronstein.Mixed.FrontNK241

/-!
# (a219) Non-Kummer `where` curves over a logarithm or an exponential: one reduction, the residue
criterion for either kind, Hermite reduction on the curve

`a219NKText` replaces `a193NKText` in `a202NKText`: the same reading of the input, handed to the
verified front end `Curves.MT.Front.frontNK219` (`Mixed/FrontNKRes219.lean`), which runs the
routes of a193 (`frontNKLogP`) and a209 (`frontNKLogF`) on one reduction of the integrand modulo
the curve, applies the residue criterion over an exponential as well, and tries a Hermite
reduction on the curve before giving up.
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- (a219) **A non-Kummer curve over a logarithm or an exponential, from the command line; the
integrand a rational function of `y`** (`1/(x*(y - 1)) where y^3 + y = log(x)`,
`x/y - x/(3*(exp(x)^2 + exp(x))) where y^3 + y = exp(x)^2 + exp(x)`): the reading of
`a193NKText`, the coefficients handed to the verified front end `Curves.MT.Front.frontNK219`
over the line. Answers: "elementary" with the antiderivative (`frontNK219Line_valid`), "not
elementary" (`frontNK219Line_sound`), or a refusal naming the first check that fails. `none`
unless the input is a `where` input of degree at least 2 in `y`.

(a241) With `lim` (the command line under its time limit) the front end is
`Curves.MT.Front.frontNK241`: the same function without a189's exact part after a Hermite
reduction, which has no clock (`frontNK241Line_sound`, `frontNK241Line_valid`). -/
def a219NKTextL (s : String) (lim : Bool) : Option (List String) :=
  if (whereParts s).isSome then none
  else
  match s.splitOn " where " with
  | [es, cs] =>
    match cs.splitOn "=" with
    | [ls, rs] =>
      match parseXY es, parseXY ls, parseXY rs with
      | .ok pe, .ok pl, .ok pr => do
        let cs0 ← (PE.add pl (.neg pr)).a179YC
        let cs1 := cs0.map PE.a179Simp
        let cs := (cs1.reverse.dropWhile PE.isZeroS).reverse
        let n := cs.length - 1
        if n < 2 then none
        let c ← match cs.getLast? with
          | some (.num c) => if c = 0 then none else some c
          | some (.neg (.num c)) => if c = 0 then none else some (-c)
          | _ => none
        let nrm : PE → PE := fun (a : PE) ↦
          if c = 1 then a else PE.a179Simp (.mul (.num (1 / c)) a)
        let ps := cs.dropLast.map nrm
        let head := s!"integrand = {es.trim}, y a root of y^{n} + " ++
          " + ".intercalate (ps.zipIdx.reverse.filterMap fun (ai : PE × ℕ) ↦
            if ai.1.isZeroS then none
            else some (if ai.2 = 0 then s!"({ai.1.str})" else if ai.2 = 1 then s!"({ai.1.str})*y"
              else s!"({ai.1.str})*y^{ai.2}")) ++ " = 0"
        let refuse : String → List String := fun (why : String) ↦
          [head, s!"unsupported: a curve of degree {n} in y over logarithms or exponentials " ++
            "that is not read as a radical or a quadratic; the non-Kummer front end " ++
            "(Curves.MT.Front.frontNK219, a single place at infinity over a logarithm or an " ++
            "exponential; logarithms and polar parts at the rational roots of the " ++
            "denominator, the trace test, the residue criterion, Hermite reduction) does " ++
            "not apply: " ++ why]
        match pe.a189YQ with
        | none => some (refuse ("the integrand is not a rational function of y with " ++
            "coefficients free of y (y under a logarithm, an exponential or a radical)"))
        | some nd =>
          let cl : List PE → List PE := fun (l : List PE) ↦
            ((l.map PE.a179Simp).reverse.dropWhile PE.isZeroS).reverse
          let nu := cl nd.1
          let de := cl nd.2
          let poly := de.length ≤ 1
          let rd := if poly then "" else
            "; the integrand read as the quotient of the polynomials in y with the " ++
            "coefficients (lowest degree first) [" ++ ", ".intercalate (nu.map PE.str) ++
            "] and [" ++ ", ".intercalate (de.map PE.str) ++ "]"
          match ps.mapM PE.toEE, nu.mapM PE.toEE, de.mapM PE.toEE with
          | some psE, some nuE, some deE =>
            match (if lim then frontNK241 nkLine psE nuE deE 3
              else frontNK219 nkLine psE nuE deE 3) with
            | .ans o =>
              match nkPWShow nkLine psE nuE deE 3 o with
              | "elementary; tower:" :: rest =>
                some ([head, "elementary", "  tower:"] ++
                  (rest.map fun (l : String) ↦ "  " ++ l.replace "theta" "y") ++
                  ["[certified: decision and antiderivative, the verified function " ++
                  "Curves.MT.Front.frontNK219 on the coefficients of the curve and of the " ++
                  "integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) (frontNK219Line_sound: for every root y of the curve in " ++
                  "every differential field generated over its constants by x, the logarithms " ++
                  "and y; frontNK219Line_valid: the integrand is tau + (sum Y_k y^k)' + " ++
                  "sum c U'/U + sum (Wn/Wd)', tau the trace part with the antiderivative " ++
                  "above, Y the exact part, c log(U) the logarithmic parts and Wn/Wd the " ++
                  "polar parts printed above; the logarithmic and polar parts proposed by " ++
                  "unverified code (at the rational places, P193.nkProp, or by a Hermite " ++
                  "reduction on the curve, P219.hermProp) and subtracted by the function, " ++
                  "nkSubC_spec, nkSubW_spec; the reduction modulo the curve by unverified " ++
                  "code, checked exactly, nkTrChkP, nkRChk, nkR_eq)" ++ rd ++ "]"])
              | _ =>
                some [head, "not elementary",
                  "[certified decision: the value of the verified function " ++
                  "Curves.MT.Front.frontNK219 on the coefficients of the curve and of the " ++
                  "integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) (frontNK219Line_sound: for every root y of the curve in " ++
                  "every differential field generated over its constants by x, the logarithms " ++
                  "and exponentials and y; a single place at infinity over the top generator, " ++
                  "nkShape; either the integrand minus the logarithmic and polar parts " ++
                  "proposed by unverified code, formed by the function, nkSubC_spec, " ++
                  "nkSubW_spec, reduced modulo the curve and decided by the checked route: " ++
                  "nkTrChkP, nkRChk, nkR_eq, exactTLSWF_eq, nk_iffTVR, elMWFR; or the trace " ++
                  "test: the integrand, minus W' after a Hermite reduction, reduced modulo " ++
                  "the curve, checked, nkTrChkP, and its trace not elementary one level " ++
                  "down, nk_trace_nec)" ++ rd ++ "]"]
            | .res =>
              some [head, "not elementary",
                "[certified decision: the value res of the verified function " ++
                "Curves.MT.Front.frontNK219 on the coefficients of the curve and of the " ++
                "integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) (frontNK219Line_sound: for every root y of the curve in " ++
                "every differential field generated over its constants by x, the logarithms " ++
                "and exponentials and y; a single place at infinity over the top generator t, " ++
                "nkShape; the integrand reduced modulo the curve by unverified code, checked " ++
                "exactly, nkTrChkP; a finite place of the curve over a number field, proposed " ++
                "by unverified code and checked exactly, finResChkW: the place is unramified " ++
                "over t, t0 != 0 when t is an exponential, the pole of the integrand there is " ++
                "simple and its residue is not a constant, so no Liouville form exists: the " ++
                "Rothstein-Trager residue criterion on the curve, nk_not_elem_finResW, " ++
                "CurveData.residue_fin)" ++ rd ++ "]"]
            | .resH =>
              some [head, "not elementary",
                "[certified decision: the value resH of the verified function " ++
                "Curves.MT.Front.frontNK219 on the coefficients of the curve and of the " ++
                "integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) (frontNK219Line_sound: for every root y of the curve in " ++
                "every differential field generated over its constants by x, the logarithms " ++
                "and exponentials and y; a single place at infinity over the top generator t, " ++
                "nkShape; Hermite reduction on the curve: a polynomial W in y with " ++
                "coefficients rational in t proposed by unverified code, P219.hermProp, the " ++
                "integrand minus W' formed by the function, nkSubW_spec, and its " ++
                "coordinates modulo the curve checked exactly, nkTrChkP; then a finite place " ++
                "of the curve over a number field, proposed by unverified code and checked " ++
                "exactly, finResChkW: the place is unramified over t, t0 != 0 when t is an " ++
                "exponential, the pole of the integrand minus W' there is simple and its " ++
                "residue is not a constant, so no Liouville form exists: the " ++
                "Rothstein-Trager residue criterion on the curve, nk_not_elem_finResW, " ++
                "CurveData.residue_fin)" ++ rd ++ "]"]
            | .no why =>
              some (refuse (if why.isEmpty then frontNKRWhy nkLine psE nuE deE else why))
          | _, _, _ => none
      | _, _, _ => none
    | _ => none
  | _ => none

/-- (a219, a241) `a219NKTextL` with the name of the front end that ran. -/
def a219NKText (s : String) (lim : Bool := false) : Option (List String) :=
  (a219NKTextL s lim).map fun (r : List String) ↦
    if lim then r.map fun (l : String) ↦ l.replace "frontNK219" "frontNK241" else r

end RTB.CLI
