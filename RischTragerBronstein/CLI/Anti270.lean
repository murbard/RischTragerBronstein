import RischTragerBronstein.CLI.Anti239
import RischTragerBronstein.Mixed.AxAnti270
import RischTragerBronstein.Mixed.TrigSubAnti270

/-!
# (a270) Antiderivatives for the arcsine routes and through `u = sin θ`, `cos θ`, `tan θ`

An answer "elementary" of one of the following routes, printed without a certified
antiderivative, is completed here after the answer is known, without changing it. Each added
line states a theorem about the input as parsed; none differentiates a printed answer.

* `a270Ax` — the arcsine routes (`axS`, `axB`, `axB2`, `axDQ`, `axQ1`, `axQ2`, `brDecide`, …):
  the identity `e − R − L − T = q F′` of their checks, recomputed with its ratio `q` and with
  `R`, `T` read as logarithmic derivatives and arctangent terms (`Uni.AN270.antiS_ok`,
  `antiQ_ok`, `antiAll_ok`). Where the route replaces a root by its real branch or fixes the
  sign of `√a = ± q √b`, the equality is printed as the condition of the antiderivative.
  For the answers after `x = uᵏ` (a root of `x` under sines and cosines) the certificate is
  `Uni.AN270.antiR_ok`, on the input read through `exp(i a)`, with the root of `x` as a node:
  no substitution is involved.
* `a270Trig` — `Uni.trigSinCosTan` with one reading in `u = sin θ`, `cos θ` or `tan θ`: an
  antiderivative of the read expression in `u` (`Uni.AN270.subSrc_ok`) carried to the typed
  integrand (`Uni.TS270.sinCos_anti`, `Uni.TS270.tan_anti`).

`a270Anti` is called from `Main.lean` on a finished answer, in its own thread with a clock.
-/

namespace RTB.CLI

open Uni Uni.AN270

/-- (a270) The text of `∫ k B′/(B² + c)`: an arctangent (`c > 0`) or two logarithms. -/
def a270AtStr (k : ℚ) (B : Uni.UE) (c : ℚ) : String :=
  let b := (ueToPE B).str
  if 0 < c then
    match Uni.qSqrt? c with
    | some s => s!"({qStr (k / s)})*atan(({b})/({qStr s}))"
    | none => s!"({qStr k})/root({qStr c}, 2)*atan(({b})/root({qStr c}, 2))"
  else
    match Uni.qSqrt? (-c) with
    | some r => s!"({qStr (k / (2 * r))})*log(({b}) - ({qStr r})) + " ++
        s!"({qStr (-k / (2 * r))})*log(({b}) + ({qStr r}))"
    | none => s!"({qStr (k / 2)})/root({qStr (-c)}, 2)*log(({b}) - root({qStr (-c)}, 2)) + " ++
        s!"({qStr (-k / 2)})/root({qStr (-c)}, 2)*log(({b}) + root({qStr (-c)}, 2))"

/-- (a270) The text of `q F + ∑ c log D + ∑ ∫ k B′/(B² + c)`. -/
def a270Str (A : Anti) : String :=
  let fS : List String := if A.F == Uni.UE.cst 0 || A.q == 0 then [] else
    [if A.q == 1 then (ueToPE A.F).str else s!"({qStr A.q})*({(ueToPE A.F).str})"]
  let lS := (A.Ls.filter fun (l : ℚ × Uni.UE) ↦ l.1 != 0).map fun (l : ℚ × Uni.UE) ↦
    s!"({qStr l.1})*log({(ueToPE l.2).str})"
  let tS := (A.Ts.filter fun (t : ℚ × Uni.UE × ℚ) ↦ t.1 != 0).map fun (t : ℚ × Uni.UE × ℚ) ↦
    a270AtStr t.1 t.2.1 t.2.2
  if fS.isEmpty && lS.isEmpty && tS.isEmpty then "0" else " + ".intercalate (fS ++ lS ++ tS)

/-- (a270) An elementary answer (at top level, not a sum of parts) without a certified
antiderivative. -/
def a270Wants (lines : List String) : Bool :=
  lines.any a239IsE && !lines.any a221IsAntiTag && !lines.any a239IsPart &&
    !lines.any (fun (l : String) ↦ !l.startsWith "[" && a221Has l "not elementary")

/-- (a270) The answer of a route with the check `e − R − L − T = q F′` of `axCheckF`. -/
def a270IsS (lines : List String) : Bool :=
  lines.any fun (l : String) ↦ l.startsWith "[certified" &&
    (a221Has l "the value of axS on" || a221Has l "the value of axB on" ||
      a221Has l "the value of axB2 on" || a221Has l "the value of axBX on")

/-- (a270) The answer of a route with the check of `axCheckK`. -/
def a270IsQ (lines : List String) : Bool :=
  lines.any fun (l : String) ↦ l.startsWith "[certified" &&
    (a221Has l "the value of axDQ on" || a221Has l "the value of axQ1 on" ||
      a221Has l "the value of axQ2 on")

/-- (a270) The answer of an arcsine route or of a route on a real branch. -/
def a270IsAx (lines : List String) : Bool :=
  a270IsS lines || a270IsQ lines || lines.any fun (l : String) ↦ l.startsWith "[certified" &&
    (a221Has l "RealBranch" || a221Has l "the value of ax" || a221Has l "the value of asBr on" ||
      a221Has l "the value of brDecide on")

/-- (a270) The answer of `Uni.trigSinCosTan` by one reading in `u`. -/
def a270IsTrig (lines : List String) : Bool :=
  lines.any fun (l : String) ↦ l.startsWith "[certified" &&
    a221Has l "the value of Uni.trigSinCosTan" && a221Has l "parity reading in u ="

/-- (a270) The answer of a route after `x = u^k` (roots of `x` under sines and cosines). -/
def a270IsRt (lines : List String) : Bool :=
  lines.any fun (l : String) ↦ l.startsWith "[certified decision: decideExp" &&
    a221Has l "_spec_subst"

/-- (a270) The gate of `a270Anti` (text only). -/
def a270Gate (lines : List String) : Bool :=
  a270Wants lines && (a270IsAx lines || a270IsTrig lines || a270IsRt lines)

/-- (a270) The parsed expression as `UE`; with sines and cosines, their reading through
`exp(i a)` (`true`). -/
def a270UE (s : String) : Option (Uni.UE × Bool) :=
  if (s.splitOn " where ").length != 1 then none else
  match parse s with
  | .error _ => none
  | .ok p =>
    if p.trigArgsAll.isEmpty then p.toUE.map (·, false) else p.trigNestUE.map (·, true)

/-- (a270) The text of the conditions of a case. -/
def a270Conds (cs : List Cond) : String :=
  " and ".intercalate (cs.map fun (c : Cond) ↦ s!"{(ueToPE c.1).str} = {(ueToPE c.2).str}")

/-- (a270) **The antiderivative of an answer of the arcsine routes**: the certificate of the
check of the route when the answer names it (`antiS`, `antiQ`), else of any of them
(`antiAll`). -/
def a270Ax (s : String) (lines : List String) : Option (List String) := do
  let (e, tr) ← a270UE s
  let (C, thm) ←
    if a270IsS lines then
      ((antiS e).map (·, "Uni.AN270.antiS_ok")).orElse fun _ ↦
        (antiAll e).map (·, "Uni.AN270.antiAll_ok")
    else if a270IsQ lines then
      ((antiQ e).map (·, "Uni.AN270.antiQ_ok")).orElse fun _ ↦
        (antiAll e).map (·, "Uni.AN270.antiAll_ok")
    else if a270IsRt lines then (antiR e).map (·, "Uni.AN270.antiR_ok")
    else (antiAll e).map (·, "Uni.AN270.antiAll_ok")
  if C.isEmpty then none
  let rd := if tr then " (in the reading through t = exp(i*a), i = root(-1, 2), of the " ++
    "sines and cosines)" else ""
  let cond := C.any fun (p : List Cond × Anti) ↦ !p.1.isEmpty
  let body : List String := C.map fun (p : List Cond × Anti) ↦
    if p.1.isEmpty then s!"antiderivative{rd} = " ++ a270Str p.2
    else s!"antiderivative{rd}, where {a270Conds p.1}: " ++ a270Str p.2
  pure (body ++
    [s!"[certified antiderivative: {thm} on the " ++ (if tr then "read" else "parsed") ++
      " expression (a certificate of its own, not the route of the decision; from the " ++
      "check of the arcsine routes, on a proposal of those routes or on a combination of " ++
      "powers of a root of x times the exponentials: " ++
      "e - R - L - T = q F' in normal forms reduced by the relations of the radicals, " ++
      "recomputed with the ratio q of its cross multiplication, Uni.AN270.axQ_eq; R read as " ++
      "logarithmic derivatives c D'/D, ldLogs_val, T as arctangent terms k B'/(B^2 + c), " ++
      "atTerms_val; or the certificate of a222's exact route, epCert_anti): in every " ++
      "differential field of characteristic zero with x' = 1 and values realizing the nodes" ++
      (if cond then ", where the stated equalities between the values of the radicals hold " ++
        "(a root on its real branch, the hypothesis RealBranch of the decision; or the sign " ++
        "of root(a, 2) = +/- q root(b, 2) for proportional radicands, one of the two in " ++
        "every realization: sameSqQ_val; Uni.AN270.replC_ok)" else "") ++
      ", the integrand is (q F)' + sum c D'/D + sum k B'/(B^2 + c) for the printed " ++
      "q F + sum c log D + the integrals of the terms k B'/(B^2 + c), which are " ++
      "(k/s) atan(B/s) with s^2 = c for c > 0 and (k/(2 r)) (log(B - r) - log(B + r)) " ++
      "with r^2 = -c for c < 0]"])

/-- (a270) **The antiderivative through `u = sin θ`, `cos θ` or `tan θ`** of an expression that
`a171TrigSubText` reads over one argument `θ = a x + b`: the first reading whose expression in
`u` has an antiderivative from `Uni.AN270.subSrc`. -/
def a270Trig (s : String) : Option (List String) :=
  if (s.splitOn " where ").length != 1 then none else
  match parse s with
  | .error _ => none
  | .ok p => do
    if p.trigArgs.isEmpty || !p.expArgs.isEmpty || !p.logArgs.isEmpty || !p.atanArgs.isEmpty then
      none
    let ts ← p.trigArgs.mapM PE.polyArgC?
    let bT0 ← polyBase ts
    let bT := CPoly.trim bT0
    if bT.length != 2 then none
    let a := bT.getD 1 0
    if a == 0 then none
    let te ← p.a171ToTE bT
    let bS := polyStr bT
    let rds : List (String × String × String × Option Uni.UE) :=
      [(s!"sin({bS})", s!" and root(1 - u^2, 2) = cos({bS})", "Uni.TS270.sinCos_anti",
          Uni.sinCosRead true a te),
        (s!"cos({bS})", s!" and root(1 - u^2, 2) = sin({bS})", "Uni.TS270.sinCos_anti",
          Uni.sinCosRead false a te),
        (s!"tan({bS})", "", "Uni.TS270.tan_anti", Uni.tanSubRead a te)]
    let (uN, vN, thm, A) ← rds.findSome? fun (r : String × String × String × Option Uni.UE) ↦
      r.2.2.2.bind fun (e0 : Uni.UE) ↦ (subSrc e0).map fun (A : Anti) ↦ (r.1, r.2.1, r.2.2.1, A)
    pure [s!"antiderivative, with u = {uN}{vN}:", "  " ++ renameVar "u" (a270Str A),
      s!"[certified antiderivative: {thm} on the parsed trigonometric expression over " ++
        s!"theta = {bS} (the reading of the decision in u = {uN}, sinCosRead / tanSubRead: " ++
        "the read expression in u is realized in the same field with the derivation " ++
        "rescaled by 1/u', with the value of the integrand divided by u', sinCosRead_core / " ++
        "tanSubRead_core; its antiderivative in u by Uni.AN270.subSrc_ok (the certificate " ++
        "of a222's exact route, epCert_anti, or of the checks axCheckF / axCheckK, " ++
        "Uni.AN270.axQ_eq); an identity for the rescaled derivation is the identity for " ++
        "d/dx with the same elements, Uni.TS270.holds_rescale): in every differential field " ++
        "over its constants with x' = 1, S' = a C, C' = -a S, S^2 + C^2 = 1 for the sine S " ++
        "and the cosine C of theta, and values realizing the nodes, the integrand is " ++
        "(q F)' + sum c D'/D + sum k B'/(B^2 + c) for the printed q F + sum c log D + the " ++
        "integrals of the terms k B'/(B^2 + c), at u = " ++ uN ++ ", each radical of u " ++
        "with the value of the radical of the input it is read from" ++
        (if vN == "" then "" else ", root(1 - u^2, 2) with the value of the other function") ++
        "]"]

/-- (a270) **The antiderivative of an answer "elementary" of the routes above**: the lines of
the answer with the antiderivative added after the verdict; `none` when no certificate is
found. -/
def a270Anti (s : String) (lines : List String) : Option (List String) :=
  if !a270Wants lines then none else
  let add : Option (List String) :=
    if a270IsTrig lines then a270Trig s
    else if a270IsAx lines || a270IsRt lines then a270Ax s lines
    else none
  add.map fun (add : List String) ↦
    match lines.findIdx? a239IsE with
    | some i => lines.take (i + 1) ++ add ++ lines.drop (i + 1)
    | none => lines ++ add

end RTB.CLI
