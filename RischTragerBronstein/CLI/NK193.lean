import RischTragerBronstein.CLI.NK189
import RischTragerBronstein.Mixed.FrontNKP193
import RischTragerBronstein.Mixed.FrontNKRes209

/-!
# (a193) Non-Kummer `where` curves over a logarithm: finite poles with residues

`a193NKText` replaces `a189NKText` in `Main.answer`: the same reading of the input, handed to
the verified front end `Curves.MT.Front.frontNKLogP` (`Mixed/FrontNKP193.lean`), which subtracts
proposed logarithmic and polar parts at the rational poles before the checked decision of a189,
and falls back on the trace test.
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- (a193) **A non-Kummer curve over a logarithm, from the command line; the integrand a rational
function of `y`, finite poles with residues** (`1/(x*(y - 1)) where y^3 + y = log(x)`): the
reading of `a189NKText`, the coefficients handed to the verified front end
`Curves.MT.Front.frontNKLogP` over the line (`Mixed/FrontNKP193.lean`). Unverified code proposes
logarithms `c log(y - a)` and polar parts `e/(y - a)^j` at the rational roots `a` of the
denominator (local expansions at the place); the function subtracts them
(`nkSubC`, `MTower.nkSubC_spec`) and decides what is left by the checked route of a189
(`nkRun`); with no proposal accepted, the trace test (`nkTrace`, `nk_trace_nec`) answers "not
elementary" when the trace of the integrand has no elementary integral. Answers: "elementary"
with the antiderivative (`frontNKLineP_valid`), "not elementary" (`frontNKLineP_sound`), or a
refusal naming the first check that fails (`frontNKRWhy`). `none` unless the input is a `where`
input of degree at least 2 in `y`. -/
def a193NKText (s : String) : Option (List String) :=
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
            "(Curves.MT.Front.frontNKLogP, a single place at infinity over a logarithm; " ++
            "logarithms and polar parts at the rational roots of the denominator, the trace " ++
            "test) does not apply: " ++ why]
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
            match frontNKLogPShow nkLine psE nuE deE 3 with
            | ["not elementary"] =>
              some [head, "not elementary",
                "[certified decision: the value of the verified function " ++
                "Curves.MT.Front.frontNKLogP on the coefficients of the curve and of the " ++
                "integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) (frontNKLineP_sound: for every root y of the curve in " ++
                "every differential field generated over its constants by x, the logarithms " ++
                "and y; a single place at infinity over the top logarithm, nkShape; either " ++
                "the integrand minus the logarithmic and polar parts proposed by unverified " ++
                "code, formed by the function, nkSubC_spec, reduced modulo the curve and " ++
                "decided by the checked route nkRun: nkRChk, nkR_eq, exactTLSWF_eq, " ++
                "nk_iffTVR, elMWFR; or the trace test, nkTrace: the integrand reduced modulo " ++
                "the curve, checked, and its trace not elementary one level down, " ++
                "nk_trace_nec)" ++ rd ++ "]"]
            | "elementary; tower:" :: rest =>
              some ([head, "elementary", "  tower:"] ++
                (rest.map fun (l : String) ↦ "  " ++ l.replace "theta" "y") ++
                ["[certified: decision and antiderivative, the verified function " ++
                "Curves.MT.Front.frontNKLogP on the coefficients of the curve and of the " ++
                "integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) (frontNKLineP_sound: for every root y of the curve in " ++
                "every differential field generated over its constants by x, the logarithms " ++
                "and y; frontNKLineP_valid: the integrand is tau + (sum Y_k y^k)' + " ++
                "sum c U'/U + sum (Wn/Wd)', tau the trace part with the antiderivative " ++
                "above, Y the exact part, c log(U) the logarithmic parts and Wn/Wd the " ++
                "polar parts printed above; the logarithmic and polar parts proposed by " ++
                "unverified code and subtracted by the function, nkSubC_spec; the " ++
                "reduction modulo the curve by unverified code, checked exactly, nkRChk, " ++
                "nkR_eq)" ++ rd ++ "]"])
            | _ =>
              -- (a209) the residue criterion at a finite place, before the refusal
              if frontNKLogF nkLine psE nuE deE then
                some [head, "not elementary",
                  "[certified decision: the value true of the verified function " ++
                  "Curves.MT.Front.frontNKLogF on the coefficients of the curve and of the " ++
                  "integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) (frontNKLineF_sound: for every root y of the curve in " ++
                  "every differential field generated over its constants by x, the logarithms " ++
                  "and y; a single place at infinity over the top logarithm, nkShape; the " ++
                  "integrand reduced modulo the curve by unverified code, checked exactly, " ++
                  "nkTrChk; a finite place of the curve over a number field, proposed by " ++
                  "unverified code and checked exactly, finResChk: the place is unramified " ++
                  "over the top logarithm, the pole of the integrand there is simple and its " ++
                  "residue is not a constant, so no Liouville form exists: the " ++
                  "Rothstein-Trager residue criterion on the curve, nk_not_elem_finRes, " ++
                  "CurveData.residue_fin)" ++ rd ++ "]"]
              else some (refuse (frontNKRWhy nkLine psE nuE deE ++
                "; and the trace test (nk_trace_nec) does not settle the question either"))
          | _, _, _ => none
      | _, _, _ => none
    | _ => none
  | _ => none

end RTB.CLI
