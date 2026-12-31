import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.FrontNKR189

/-!
# (a189) Non-Kummer `where` curves over a logarithm: denominators in `y`, a complete trace part

`a189NKText` replaces `a183NKText` in `Main.answer`: the integrand is read as a quotient of two
polynomials in the curve variable `y` (`PE.a189YQ`) and handed, with the coefficients of the
curve, to the verified front end `Curves.MT.Front.frontNKLogR` (`Mixed/FrontNKR189.lean`).
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- (a189) A tree as a quotient of two polynomials in the curve variable `y` (`.root 0 .x`), the
coefficients trees without `y`. -/
def PE.a189YQ : PE → Option (List PE × List PE)
  | .root 0 _ => some ([.num 0, .num 1], [.num 1])
  | .add a b => do
    let p ← a.a189YQ
    let q ← b.a189YQ
    if p.2 = q.2 then pure (a179AddC p.1 q.1, p.2)
    else pure (a179AddC (a179MulC p.1 q.2) (a179MulC q.1 p.2), a179MulC p.2 q.2)
  | .mul a b => do
    let p ← a.a189YQ
    let q ← b.a189YQ
    pure (a179MulC p.1 q.1, a179MulC p.2 q.2)
  | .neg a => a.a189YQ.map fun (p : List PE × List PE) ↦ (p.1.map PE.neg, p.2)
  | .inv a =>
    if (PE.inv a).hasY then a.a189YQ.map fun (p : List PE × List PE) ↦ (p.2, p.1)
    else some ([.inv a], [.num 1])
  | e => if e.hasY then none else some ([e], [.num 1])

/-- (a189) **A non-Kummer curve over a logarithm, from the command line; the integrand a rational
function of `y`** (`y^2/x where y^3 + y = log(x)`, `1/(x*(y^2 - 1)) where y^3 - 3*y = log(x)`,
survey174 n035): an input `<integrand> where <F> = <G>` that neither `whereParts` nor
`a179WherePre` reads. The equation is read as a polynomial in `y` with a rational leading
coefficient, made monic; the integrand as a quotient of two polynomials in `y` (`PE.a189YQ`).
The coefficients are handed to the verified front end `Curves.MT.Front.frontNKLogR` over the
line (`Mixed/FrontNKR189.lean`): tower compiled and certified, a single place at infinity over
the top logarithm (`nkShape`), the integrand reduced modulo the curve to `∑ (bⱼ(t)/D(t)) yʲ` by
unverified code and the reduction checked exactly (`nkRChk`: the denominator invertible, the
identity modulo the curve, `D` squarefree, the residue-free certificate of `nk_iffTVR`, the
power sums), the exact part on the basis of the shape (`exactTLSWF = exactTLSW`), the trace part
by `elMWFR` (always an answer on a line). The route is the same in every mode. Answers:
"elementary" with the antiderivative (`frontNKLineR_valid`), "not elementary"
(`frontNKLineR_sound`), or a refusal naming the first check that fails (`frontNKRWhy`). `none`
unless the input is a `where` input of degree at least 2 in `y`. -/
def a189NKText (s : String) : Option (List String) :=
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
            "(Curves.MT.Front.frontNKLogR, a single place at infinity over a logarithm, " ++
            "residue-free finite poles) does not apply: " ++ why]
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
            match frontNKLogRShow nkLine psE nuE deE 3 with
            | ["not elementary"] =>
              some [head, "not elementary",
                "[certified decision: the value of the verified function " ++
                "Curves.MT.Front.frontNKLogR on the coefficients of the curve and of the " ++
                "integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) (frontNKLineR_sound: for every root y of the curve in " ++
                "every differential field generated over its constants by x, the logarithms " ++
                "and y; a single place at infinity over the top logarithm, nkShape; the " ++
                "integrand reduced modulo the curve by unverified code, the reduction and the " ++
                "residue-free certificate checked exactly, nkRChk, nkR_eq; the exact part on " ++
                "the basis of the shape, exactTLSWF_eq, nk_iffTVR; the trace part by elMWFR, " ++
                "elMWFR_elM)" ++ rd ++ "]"]
            | "elementary; tower:" :: rest =>
              some ([head, "elementary", "  tower:"] ++
                (rest.map fun (l : String) ↦ "  " ++ l.replace "theta" "y") ++
                ["[certified: decision and antiderivative, the verified function " ++
                "Curves.MT.Front.frontNKLogR on the coefficients of the curve and of the " ++
                "integrand as the tool expands them from the typed input (the expansion in powers of y is not proved) (frontNKLineR_sound: for every root y of the curve in " ++
                "every differential field generated over its constants by x, the logarithms " ++
                "and y; frontNKLineR_valid: the integrand is tau + (sum Y_k y^k)', tau the " ++
                "trace part with the antiderivative above, Y the exact part; the reduction " ++
                "modulo the curve by unverified code, checked exactly, nkRChk, nkR_eq)" ++ rd ++
                "]"])
            | _ => some (refuse (frontNKRWhy nkLine psE nuE deE))
          | _, _, _ => none
      | _, _, _ => none
    | _ => none
  | _ => none

end RTB.CLI
