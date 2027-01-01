import RischTragerBronstein.CLI.NK193
import RischTragerBronstein.CLI.Where292
import RischTragerBronstein.Mixed.ExactRead223
import RischTragerBronstein.Mixed.ExProp223

/-!
# (a223) `where` curves of degree one in one exponential or logarithm

* `a223ExactText`: an input `<integrand> where <F> = <G>` that `whereParts` does not read, the
  equation a polynomial in `y` of degree at least 2 (any leading coefficient), the integrand
  a rational function of `y`, one node (`exp(a)` or `log(a)`) in the curve and the integrand,
  the curve of degree at most one in the node. Unverified code
  (`Curves.MT.P223.propose`) proposes `∑ c log U + A/B` with `U, A, B ∈ ℚ[x, y]`; the verified
  function `Curves.MT.Front.frontEx` checks it in the tower of the input (`frontExLine_valid`:
  the integrand is `∑ c U′/U + (A/B)′` for every root `y` of the curve; `frontExLine_sound`).
  It only ever answers "elementary". This is survey208's class `y³ + y = x + eˣ`,
  `y³ − y eˣ = x`, `x y² + y³ = log x`, … on its exact derivatives: curves with several places
  above `t = 0` or at infinity, outside the shapes of the deciders.
* `a223SplitText`: "not elementary" for a monic curve with a single place at infinity: an exact
  derivative on the curve plus terms without `y` whose integral is not elementary in the tower
  (`Curves.MT.Front.frontExTr`, `frontExTrLine_sound`).
* `a223TraceText`: the trace test of a193 for a curve over an exponential
  (`Curves.MT.Front.frontTr`, `frontTrLine_sound`), behind a cheap gate.
* `a223KumText`: a `where` curve read as a radical over one exponential and left undecided,
  given to the verified function `Uni.uDecideKumX` (a182), whose route has a gate that asks
  for two exponentials or logarithms.
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- (a223) The factors of a product. -/
def PE.a223MulFacs : PE → List PE
  | .mul a b => a.a223MulFacs ++ b.a223MulFacs
  | .neg a => a.a223MulFacs
  | e => [e]

/-- (a223) The factors of the denominators of a tree, as typed. -/
def PE.a223Facs : PE → List PE
  | .add a b | .mul a b => a.a223Facs ++ b.a223Facs
  | .neg a => a.a223Facs
  | .inv a => a.a223MulFacs ++ a.a223Facs
  | _ => []

/-- (a223) The terms of a sum. -/
def PE.a223Terms : PE → List PE
  | .add a b => a.a223Terms ++ b.a223Terms
  | .neg a => a.a223Terms.map PE.neg
  | e => [e]

/-- (a223) A tree as the quotient of two polynomials in `y` (`PE.a189YQ`), the coefficients
simplified and compiled; the factors of its denominators. -/
def PE.a223YQ (pe : PE) : Option (List EE × List EE × List (List EE × List EE)) := do
  let nd ← pe.a189YQ
  let cl : List PE → List PE := fun (l : List PE) ↦
    ((l.map PE.a179Simp).reverse.dropWhile PE.isZeroS).reverse
  let nuE ← (cl nd.1).mapM PE.toEE
  let deE ← (cl nd.2).mapM PE.toEE
  let facs := pe.a223Facs.filterMap fun (q : PE) ↦ do
    let fq ← q.a189YQ
    let a ← (cl fq.1).mapM PE.toEE
    let b ← (cl fq.2).mapM PE.toEE
    pure (a, b)
  pure (nuE, deE, facs)

/-- (a223) The reading of a `where` input: the head line, the coefficients `c₀ … cₙ` of the
curve as typed (`n ≥ 2`), the coefficients `a₀ … aₙ₋₁` of the curve made monic when the leading
coefficient is a rational number or a rational function of `x` alone (that division is stated
on the answer line), the numerator and the denominator of the integrand as polynomials in `y`,
the factors of the denominators as typed (each a quotient of two polynomials in `y`), the note
on the reading of the integrand. -/
structure A223Read where
  pe : PE
  head : String
  headM : String
  cs : List EE
  ps : Option (List EE)
  nu : List EE
  de : List EE
  facs : List (List EE × List EE)
  rd : String

def a223Read (s : String) : Option A223Read :=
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
        let poly : List PE → String := fun (l : List PE) ↦
          " + ".intercalate (l.zipIdx.reverse.filterMap fun (ai : PE × ℕ) ↦
            if ai.1.isZeroS then none
            else
              let c := if ai.1 == PE.num 1 then "" else s!"({ai.1.str})*"
              some (if ai.2 = 0 then s!"({ai.1.str})" else if ai.2 = 1 then s!"{c}y"
                else s!"{c}y^{ai.2}"))
        let head := s!"integrand = {es.trimAscii.toString}, y a root of {poly cs} = 0"
        -- the monic curve, when the leading coefficient is a rational number
        let c : Option ℚ := match cs.getLast? with
          | some (.num c) => if c = 0 then none else some c
          | some (.neg (.num c)) => if c = 0 then none else some (-c)
          | _ => none
        -- or a rational function of `x` alone that is not zero (the reading is stated on the
        -- answer line: the equation divided by it)
        let lcX : Option PE := do
          let lc ← cs.getLast?
          if c.isSome ∨ lc.hasY then none
          let e ← lc.toEE
          if !e.nodesOf.isEmpty then none
          let v ← P223.evR (.cst 0) P223.rY e
          if P223.bZ (P223.rNorm v).1 ∨ P223.bZ (P223.rNorm v).2 then none
          pure lc
        let psP : Option (List PE) := match c, lcX with
          | some c, _ => some (cs.dropLast.map fun (a : PE) ↦
              if c = 1 then a else PE.a179Simp (.mul (.num (1 / c)) a))
          | none, some lc => some (cs.dropLast.map fun (a : PE) ↦ PE.a179Simp (.mul a (.inv lc)))
          | none, none => none
        let headM := match psP with
          | some ps => s!"integrand = {es.trimAscii.toString}, y a root of y^{n} + {poly ps} = 0" ++
              (match lcX with
                | some lc => s!" (the equation divided by its leading coefficient {lc.str}, a " ++
                    "rational function of x that is not zero as a rational function, hence not " ++
                    "zero in a differential field where x' = 1: this step is not part of the " ++
                    "verified statement, which is about the roots of the monic equation)"
                | none => "")
          | none => head
        let nd ← pe.a189YQ
        let cl : List PE → List PE := fun (l : List PE) ↦
          ((l.map PE.a179Simp).reverse.dropWhile PE.isZeroS).reverse
        let nu := cl nd.1
        let de := cl nd.2
        let rd := if de.length ≤ 1 then "" else
          "; the integrand read as the quotient of the polynomials in y with the " ++
          "coefficients (lowest degree first) [" ++ ", ".intercalate (nu.map PE.str) ++
          "] and [" ++ ", ".intercalate (de.map PE.str) ++ "]"
        let csE ← cs.mapM PE.toEE
        let psE : Option (List EE) := psP.bind fun (ps : List PE) ↦ ps.mapM PE.toEE
        let nuE ← nu.mapM PE.toEE
        let deE ← de.mapM PE.toEE
        let facs := pe.a223Facs.filterMap fun (q : PE) ↦ do
          let fq ← q.a189YQ
          let a ← (cl fq.1).mapM PE.toEE
          let b ← (cl fq.2).mapM PE.toEE
          pure (a, b)
        pure ⟨pe, head, headM, csE, psE, nuE, deE, facs, rd⟩
      | _, _, _ => none
    | _ => none
  | _ => none

/-- (a223) **A `where` curve of degree at most one in its one exponential or logarithm: a
proposed antiderivative, checked on the curve** (`((-x - 1)*(exp(x) + 1) + (y - 1)*(3*y^2 + 1))/
((y - 1)^2*(3*y^2 + 1)) where y^3 + y = x + exp(x)`, survey208 x002). The proposal of
`Curves.MT.P223.propose` (unverified: the field of the curve is `ℚ(x, y)`, the node a rational
function of `x`, `y`; a linear system over `ℚ`) is checked by the verified function
`Curves.MT.Front.frontEx` in the tower of the input. "elementary" with the antiderivative, or
`none`. -/
def a223ExactText (s : String) : Option (List String) := do
  let r ← a223Read s
  let (node, isExp, arg) ← match (nkE r.cs (r.nu ++ r.de)).nodesOf with
    | [EE.exp a] => some (EE.exp a, true, a)
    | [EE.log a] => some (EE.log a, false, a)
    | _ => none
  let w ← P223.propose node isExp arg r.cs r.nu r.de r.facs
  let logs := w.logs.map fun (cU : ℚ × P223.BP) ↦ (cU.1, P223.bEE cU.2)
  let ders := if P223.bZ w.A then [] else [(P223.bEE w.A, P223.bEE w.B)]
  if frontEx nkLine r.cs r.nu r.de logs ders then
    some [r.head, "elementary", s!"  antiderivative = {w.str}",
      "[certified: decision and antiderivative, the value true of the verified function " ++
      "Curves.MT.Front.frontEx on the coefficients of the curve and of the integrand " ++
      a292Ph (a292ChkC s r.cs r.nu r.de) "frontEx_typed" ++ "" ++
      "and on the antiderivative above (frontExLine_valid: the integrand is the derivative of " ++
      "the antiderivative above, sum c U'/U + (A/B)', for every root y of the curve in every " ++
      "differential field with the tower of x and the exponential or logarithm t of the " ++
      "input; frontExLine_sound: it has an elementary integral; the antiderivative proposed " ++
      "by unverified code, Curves.MT.P223.propose, and checked exactly, exLin: the curve " ++
      "A0(y) + A1(y) t of degree one in t with A0, A1 coprime, so y is transcendental over " ++
      "Q(x), t = -A0/A1 and y' are rational functions of x and y, and the difference is a " ++
      "quotient of polynomials in y whose numerator is the zero polynomial, MTower.lin_eq, " ++
      "L223.hyp_of_chk; no condition on the places of the curve)" ++ r.rd ++ "]"]
  else none

/-- (a223) **A `where` curve over one exponential or logarithm: an exact derivative on the curve
plus terms without `y` that have no elementary integral** (`... + exp(x)/x where
y^3 + y = x + exp(x)`, survey208 x045), for a monic curve of degree at most one in its node with
a single place at infinity (`nkShape`). The integrand is a sum of terms with `y` and terms
without `y` (as typed; otherwise `none`, at once): an antiderivative `F` of the terms with `y`
is proposed (`Curves.MT.P223.propose`, unverified) and the identity
`integrand = h + sum c U'/U + (A/B)'`, `h` the terms without `y`, is checked by the verified
function `Curves.MT.Front.frontExTr`, with the trace test on `h` (`frontExTrLine_sound`).
"not elementary", or `none`. -/
def a223SplitText (s : String) : Option (List String) := do
  let r ← a223Read s
  let ps ← r.ps
  let ts := r.pe.a223Terms
  let hT := ts.filter fun (e : PE) ↦ !e.hasY
  let yT := ts.filter fun (e : PE) ↦ e.hasY
  if hT.isEmpty ∨ yT.isEmpty then none
  let sum : List PE → PE := fun (l : List PE) ↦
    match l with
    | [] => .num 0
    | a :: l => l.foldl PE.add a
  let hP := sum hT
  let hE ← hP.toEE
  let (nu1, de1, facs1) ← (sum yT).a223YQ
  let (node, isExp, arg) ← match (nkE r.cs (r.nu ++ r.de)).nodesOf with
    | [EE.exp a] => some (EE.exp a, true, a)
    | [EE.log a] => some (EE.log a, false, a)
    | _ => none
  let w ← P223.propose node isExp arg r.cs nu1 de1 facs1
  let logs := w.logs.map fun (cU : ℚ × P223.BP) ↦ (cU.1, P223.bEE cU.2)
  let ders := if P223.bZ w.A then [] else [(P223.bEE w.A, P223.bEE w.B)]
  if frontExTr nkLine ps r.nu r.de logs ders [hE] [EE.cst 1] 3 then
    some [r.headM, "not elementary",
      s!"[certified decision: the integrand is h + F', h = {hP.str} (the terms without y), " ++
      s!"F = {w.str}, and h has no elementary integral: the value true of the verified " ++
      "function Curves.MT.Front.frontExTr on the coefficients of the monic curve above and " ++
      "of the integrand, on h and on F (frontExTrLine_sound: for every root y of the " ++
      "curve in every differential field generated over its constants by x, the " ++
      "exponential or logarithm t of the input and y; the identity integrand = h + sum c " ++
      "U'/U + (A/B)' checked exactly, exLin, MTower.lin_eq: the curve A0(y) + A1(y) t of " ++
      "degree one in t, y transcendental over Q(x), F proposed by unverified code, " ++
      "Curves.MT.P223.propose; a single place at infinity over t, nkShape, and the trace " ++
      "of h, n h, has no elementary integral one level down, elMWFR: the trace test " ++
      "nkTrace_sound, nk_trace_nec)" ++ r.rd ++ "]"]
  else none

/-- (a223) **The trace test for a `where` curve over an exponential** (a193's `a193NKText` has it
over a logarithm), for a monic curve with a single place at infinity (`nkShape`): the verified
function `Curves.MT.Front.frontTr` (`frontTrLine_sound`). A cheap gate: the denominator of the
integrand of degree at most 3 in `y` (the reduction of the integrand modulo the curve, in the
arithmetic of the tower, takes 1 s at degree 2, 2 s at degree 3, 6 s at degree 4 on
`y^3 + y = exp(x) + x`, and more than 15 s on survey208 x045). "not elementary", or `none`. -/
def a223TraceText (s : String) : Option (List String) := do
  let r ← a223Read s
  let ps ← r.ps
  if r.de.length ≤ 4 ∧ frontTr nkLine ps r.nu r.de 3 then
    some [r.headM, "not elementary",
      "[certified decision: the value true of the verified function " ++
      "Curves.MT.Front.frontTr on the coefficients of the monic curve above and of the " ++
      "integrand (frontTrLine_sound: for every root y of the curve in every differential field " ++
      "generated over its constants by x, the exponentials and logarithms of the input and " ++
      "y; a single place at infinity over the top exponential or logarithm, nkShape; the " ++
      "integrand reduced modulo the curve by unverified code, checked exactly, nkTrChk; " ++
      "its trace has no elementary integral one level down, elMWFR, so the integrand has " ++
      "none: the trace test nkTrace_sound, nk_trace_nec)" ++ r.rd ++ "]"]
  else none

/-- (a223) **A `where` curve read as one radical over a tower** (`a179WherePre`, `a215SqPre`:
`1/(y + 1) where y^2 + y*exp(x) = x`, read with `root(exp(x)*exp(x)/4 + x, 2)`; survey208 x089)
**and left undecided**: the verified function `Uni.uDecideKumX` (a182, `Mixed/KumTower.lean`) on
the read expression. a182's route `PE.a182Kum?` calls it behind the untrusted gate
`Uni.kumGate` (one root over at least two exponentials or logarithms), which a radicand over one
exponential and `x` does not pass; the guard `a196KumOK` (one factor of the denominators with
the root) is kept. -/
def a223KumText (s : String) : Option (List String) := do
  let p ← (parse s).toOption
  if !p.trigArgs.isEmpty ∨ p.radicands.length != 1 then none
  let ue ← p.toUE
  if !a196KumOK ue then none
  let b ← Uni.uDecideKumX 3 ue
  pure [s!"integrand = {p.str}", if b then "elementary" else "not elementary",
    "[certified decision: the value of uDecideKumX on the parsed expression (the where-curve " ++
      "read as a radical, above): one root theta^n = A over a tower of exponentials and " ++
      "logarithms of any height, A squarefree of positive degree in the top t; the " ++
      "components e_j theta^j decouple (kl_componentsW) and one of them is not elementary: " ++
      "e_0 over the tower (elM_sound, frontRoot0Neg_sound), or, t an exponential, deg A " ++
      "prime to n, A(0) nonzero and neither A(0) nor A(0)^j a constant times an n-th power " ++
      "one level down, a component (B/A) theta^j with gcd(j, n) = 1, B nonzero, deg B < " ++
      "deg A, or deg B = deg A and B(0) = 0, whose Risch equation has no solution by the " ++
      "degree lemma (kumRde_no_sol, krNeg_correct; frontRootAutoNeg_sound, " ++
      "uDecideKumX_spec)]"]

end RTB.CLI
