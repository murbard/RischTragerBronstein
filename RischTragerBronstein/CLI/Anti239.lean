import RischTragerBronstein.CLI.KRed221
import RischTragerBronstein.CLI.Exact222
import RischTragerBronstein.Mixed.KAAnti239
import RischTragerBronstein.Mixed.RatSubAnti239
import RischTragerBronstein.Mixed.ExactAnti239

/-!
# (a239) Antiderivatives for answers "elementary" printed without one

An answer of the tool that is "elementary" by a decision alone is completed here, after the
answer is known and without changing it, when one of the following certificates exists. Each is
a statement about the input itself, with its own theorem; none differentiates a printed answer
and compares.

* `a239ExactPE` — an answer of a222's route (`Uni.NZ222.epDecideG`: a proposal `F`, logarithmic
  terms `c D′/D`, checked `e − L = q F′` in normal forms): the proposal with the ratio `q` of
  the check, `q F + ∑ c log D` (`Uni.NZ222.epCert`, **`Uni.NZ222.epCert_anti`**). Also part by
  part in an answer that is a sum of parts decided apart (`a239Parts`).
* `a239Rad` — the expression read on one radical of a polynomial (`uAuto`: `.rad n a`, also the
  reading of a curve `(y + s(x))ⁿ = p(x)`): the candidate that `Uni.uDecideKA`
  (`KX.exactCand`) or `Uni.uDecideHLF` (`HL.hypLogCandF`) checks as the certificate
  `KumCert.antiR`. `Uni.KA239.radCert_anti`: the candidate is an antiderivative in every
  differential field generated over its constants by `x` and the radical.
* `a239Nest` — an exact derivative `(q F)′` found by the search of `nestXDecideN 1`
  (`Uni.NE.nestQCert`, a221) on the parsed expression, whichever route decided it
  (`Uni.NE.nestQ_spec`).
* `a239RatSub` — the binomial substitution `u = y/x` on `yⁿ = a + b xⁿ` to a rational
  integrand (`KumCert.ratSub`): `Curves.MT.Front.kum_ratSub_anti`, the integral of the rational
  function by the library's rational integrator, read at `u = y/x`.
* `a239Conic` — a conic or `yⁿ = c + b x` whose answer shows the antiderivative as a display
  through the rationalising substitution: the candidate of that substitution (`conicCand`
  without its size bound) checked on the input tree in `x`, `y` (`antiCheck_spec`,
  `antiCheckR_spec`); only when the input itself is an expression in `x` and one radical of a
  polynomial (no reading of the radical in between).

`a239Anti` is called from `Main.lean` on a finished answer, in its own thread with a clock.
-/

namespace RTB.CLI

open Curves Curves.MT Curves.MT.Front

/-- (a239) The line of the verdict "elementary" without an antiderivative. -/
def a239IsE (l : String) : Bool := l == "elementary" || l.startsWith "elementary (decided"

/-- (a239) An elementary answer (at top level) without any antiderivative. -/
def a239Wants (lines : List String) : Bool :=
  lines.any a239IsE && !lines.any a221IsAntiTag &&
    !lines.any (fun (l : String) ↦ !l.startsWith "[" && !l.startsWith "(" && !a239IsE l &&
      a221Has l "antiderivative")

/-- (a239) An elementary answer whose antiderivative is a display through a substitution, with
no certificate of an antiderivative. -/
def a239WantsDisp (lines : List String) : Bool :=
  !lines.any a221IsAntiTag &&
    !lines.any (fun (l : String) ↦ !l.startsWith "[" && a221Has l "not elementary") &&
    (lines.any (fun (l : String) ↦ a221Has l "with the certificate ratSub") ||
      lines.contains "antiderivative (display, through the substitution below):")

/-- (a239) The expression of the input: the parsed expression, or on a curve
`(y + s(x))ⁿ = p(x)` the reading `y = root(p, n) − s` of `radCurveParts`. -/
def a239UE (s : String) : Option Uni.UE :=
  if (s.splitOn " where ").length != 1 then do
    let (_, Fq, e) ← whereParts s
    let (n, sh, p) ← Uni.radFind Fq
    -- (a272) not when `y^n - p` may be reducible (`a272RadRed`): the reading names one
    -- component of the curve
    if a272RadRed n p then none
    let t := CPoly.trim (CPoly.neg sh)
    let aU ← (PE.ofPoly p).toUE
    let bU : Option Uni.UE ← (if t = [] then some none else (PE.ofPoly t).toUE.map some)
    Uni.radRead Fq n aU bU e
  else
    match parse s with
    | .error _ => none
    | .ok p => if p.trigArgs.isEmpty then p.toUE else none

/-- (a239) **The checked candidate on the radical curve of the expression**
(`Uni.KA239.kaCert`, `hlCert`): the lines of the antiderivative. -/
def a239RadUE (ue : Uni.UE) : Option (List String) := do
  let (c, nm) ← ((Uni.KA239.kaCert ue).map fun c ↦ (c, "KX.exactCand")).orElse fun _ ↦
    (Uni.KA239.hlCert ue).map fun c ↦ (c, "HL.hypLogCandF")
  let (n, a, sp, _, A) := c
  pure [s!"antiderivative, y being the radical {(PE.root n (ueToPE a)).str} " ++
      s!"(y^{n} = {polyStr sp}):", "  " ++ antiStr n sp A,
    "[certified antiderivative: Uni.KA239.radCert_anti on the expression above (the candidate " ++
      s!"of {nm}, run as the certificate antiR: antiCheckR on the tree in x and the radical, " ++
      "the check that Uni.uDecideKA / Uni.uDecideHLF make (Uni.KA239.kaCert_dec, hlCert_dec); " ++
      "in every differential field generated over its constants by x and the radical, the " ++
      "integrand is v' + sum c u'/u + sum U' r(U)/s(U) for the printed v + sum c log u + " ++
      "sums over the roots of s: Curves.MT.Front.antiCheckR_spec, " ++
      "hasElementaryIntegral_rootSum)]"]

/-- (a239) `a239RadUE` on the expression of the input (`a239UE`). -/
def a239Rad (s : String) : Option (List String) := (a239UE s).bind a239RadUE

/-- (a239) The text of `q F + ∑ c log D`. -/
def a239FLStr (q : ℚ) (F : Uni.UE) (Ls : List (ℚ × Uni.UE)) : String :=
  let fS : List String := if F == Uni.UE.cst 0 then [] else
    [if q == 1 then (ueToPE F).str else s!"({qStr q})*({(ueToPE F).str})"]
  let lS := Ls.map fun (l : ℚ × Uni.UE) ↦ s!"({qStr l.1})*log({(ueToPE l.2).str})"
  if fS.isEmpty && lS.isEmpty then "0" else " + ".intercalate (fS ++ lS)

/-- (a239) **The antiderivative of a222's route** (`a222ExactText`): the same reading, the same
proposals (`Uni.EP222.cands`, the first eight behind the same gates), the first that has a
certificate `Uni.NZ222.epCert` (the check of `Uni.NZ222.epDecideG` on that proposal, returning
the ratio `q`; `Uni.NZ222.epCert_dec`): `q F + ∑ c log D`, `Uni.NZ222.epCert_anti`. `own`: the
answer above is the answer of that route. -/
def a239ExactPE (p : PE) (own : Bool) : Option (List String) := do
  let q := a211Read p
  let ue ← if q.trigArgsAll.isEmpty then q.toUE else q.trigNestUE
  if !a211Gate ue then none
  let cs := (Uni.EP222.cands ue).filter (a222PropGate ue)
  let (c, F, Ls) ← (cs.take 8).findSome? fun (c : Uni.NZ222.Prop222) ↦ Uni.NZ222.epCert c ue
  let tr := if q.trigArgsAll.isEmpty then "" else
    " (in the reading through t = exp(i*a), i = root(-1, 2), of the sines and cosines)"
  let rd := if q == p then "" else
    " of the read expression " ++ q.str ++ " (log(a^(1/k)) = log(a)/k and exp(k b) = " ++
      "exp(b)^k: identities of the complex functions at every point)"
  pure [s!"antiderivative{rd}{tr} = " ++ a239FLStr c F Ls,
    "[certified antiderivative: Uni.NZ222.epCert_anti on the " ++
      (if q == p then "parsed" else "read") ++ " expression (" ++
      (if own then "the check of the decision, Uni.NZ222.epDecideG, on a proposal of " ++
        "Uni.EP222.cands" else
        "a certificate of its own: the check of the route Uni.NZ222.epDecideG on a " ++
        "proposal of Uni.EP222.cands") ++
      ": e - L = q F' in normal forms with L the logarithmic terms c D'/D, returning " ++
      s!"the rational ratio q = {qStr c} of the cross multiplication, Uni.NZ222.rtQ222_eq, or " ++
      "with q = 1 the identity as a polynomial in the inverse of a sum, " ++
      "Uni.NZ222.rtCheckH_eq; on this proposal Uni.NZ222.epDecideG answers elementary, " ++
      "Uni.NZ222.epCert_dec; in every differential field of characteristic zero with x' = 1 " ++
      "and values realizing the nodes, the integrand is (q F)' + sum c D'/D for the printed " ++
      "q F + sum c log D)]"]

/-- (a239) **An exact derivative `(q F)′`** by the search of `nestXDecideN 1` on the
expression (`Uni.NE.nestQCert`): the lines of the antiderivative. A certificate of its own
(the route `nestXDecideN 1` run on the input, `Uni.NE.nestQ_spec`), whichever route answered. -/
def a239NestPE (p : PE) : Option (List String) := do
  let (F, q) ← Uni.NE.nestQCert p.toNE
  let Fs := (neToPE F).str
  pure ["antiderivative = " ++ (if q == 1 then Fs else s!"({qStr q})*({Fs})"),
    "[certified antiderivative: Uni.NE.nestQ_spec on the parsed expression (a certificate of " ++
      "its own: an exact derivative found by the search of the route nestXDecideN 1, " ++
      s!"rational factor q = {qStr q}: in every differential field with x' = 1 and values " ++
      "of the nodes realizing them, the integrand is (q F)', q the ratio of the identity " ++
      "check: Uni.NE.idCheckA_valQ)]"]

/-- (a239) `a239NestPE` on the parsed input. -/
def a239Nest (s : String) : Option (List String) :=
  if (s.splitOn " where ").length != 1 then none else
  match parse s with
  | .error _ => none
  | .ok p => a239NestPE p

/-- (a239) `a239ExactPE` on the parsed input. -/
def a239Exact (s : String) (own : Bool) : Option (List String) :=
  if (s.splitOn " where ").length != 1 then none else
  match parse s with
  | .error _ => none
  | .ok p => a239ExactPE p own

/-- (a239) The text of the integral of `A/D` in the variable `u` (the library's rational
integrator, `ratInt`). -/
def a239RatStr (A D : CPoly ℚ) : String :=
  let I := ratInt A D
  let ratS : List String := if I.1.isZ then [] else [(rfStr I.1).replace "x" "u"]
  let lgS : List String := if CPoly.isZero I.2.1 then [] else
    ["sum over the roots a of " ++ (polyStr I.2.2).replace "x" "a" ++ " of (" ++
      (polyStr I.2.1).replace "x" "a" ++ ")/(" ++
      (polyStr (CPoly.deriv I.2.2)).replace "x" "a" ++ ") * log(u - a)"]
  if ratS.isEmpty && lgS.isEmpty then "0" else " + ".intercalate (ratS ++ lgS)

/-- (a239) The reading of the radicals that `integratePE` decides (`simpRad`, the roots of one
radicand merged), with its one radical `yⁿ = sp` when **the input itself** is an expression in
`x` and this one radical of the polynomial `sp` (the condition `treeOK` of `integratePE`: then
the certificates speak of the input tree `p0.toEEy`). -/
def a239Tree (p0 : PE) : Option (PE × ℕ × CPoly ℚ) :=
  let p1 := (radFlip255 p0).1.simpRad
  let p := match p1.radicands with
    | (n, a) :: rest =>
      if !rest.isEmpty && rest.all (fun (mb : ℕ × PE) ↦ mb.2 = a) then
        (PE.mergeRoots (rest.foldl (fun (N : ℕ) (mb : ℕ × PE) ↦ Nat.lcm N mb.1) n) a p1).simpRad
      else p1
    | [] => p1
  match p.radicands with
  | [(n, a)] =>
    match a.rat? with
    | some (sp, _) =>
      let treeOK : Bool := (match p0.radicands with
        | [(n0, a0)] => n0 == n &&
            (a0.rat?.map fun (nd : CPoly ℚ × CPoly ℚ) ↦ (CPoly.trim nd.1, CPoly.trim nd.2)) ==
              some (CPoly.trim sp, [1])
        | _ => false) && p0.trigArgs.isEmpty && p0.atanArgs.isEmpty
      if treeOK && p0.toEEy.nodesOf.isEmpty then some (p, n, sp) else none
    | none => none
  | _ => none

/-- (a239) **The binomial substitution `u = y/x`** on `yⁿ = a + b xⁿ` to a rational integrand,
checked by `ratSubCheck` on the input tree: the lines of the antiderivative
(`kum_ratSub_anti`). -/
def a239RatSub (s : String) : Option (List String) :=
  if (s.splitOn " where ").length != 1 then none else
  match parse s with
  | .error _ => none
  | .ok p0 => do
    let (p, n, sp0) ← a239Tree p0
    let v ← PE.canon n sp0 p
    let (_, r, _, q') ← binomSub n sp0 v
    if r != 0 then none
    let sp := CPoly.trim sp0
    let AD ← q'.rat?
    let A := CPoly.trim AD.1
    let D := CPoly.trim AD.2
    let a := sp.headD 0
    let U : EE := EE.mul EE.y (EE.inv EE.x)
    let C : EE := EE.mul (EE.cst (-1 / a)) (EE.mul (EE.pow U (n - 1)) (EE.pow EE.x (n + 1)))
    let e := p0.toEEy
    if !ratSubCheck n sp (ksOf (kumC n sp) e) e U C A D then none
    -- (a296) the check of `CLI/Curve296.lean` on the arguments of `ratSubCheck` above: then
    -- the identity is stated for the typed expression (`a296Chk_ratSub`)
    let onE : Bool := match p0.radicands with
      | [(_, a)] =>
        match a.toUE, p0.toUE with
        | some aU, some ue => (a296Chk n sp aU ue e).isSome
        | _, _ => false
      | _ => false
    pure [s!"antiderivative, with u = y/x, y^{n} = {polyStr sp}:", "  " ++ a239RatStr A D,
      "[certified antiderivative: Curves.MT.Front.kum_ratSub_anti" ++
        (if onE then a296EndAnti else " on the input tree (the ") ++
        "change of variables that the decision checks, ratSubCheck: c u' = 1 and " ++
        "c e D(u) = A(u) by the zero test of the curve, so the integrand is (A/D)(u) u'; " ++
        "A/D = (gn/gd + Q)' + r/s by Hermite's reduction, CPoly.integrateRational, " ++
        "rationalCheck_integrateRational; the sum over the roots of s by " ++
        "hasElementaryIntegral_rootSum; printed in lowest terms)]"]

/-- (a239) `conicCand` without its size bound (the canonical form of a large candidate takes
seconds; here the caller has a clock). Untrusted: checked by `checkCand`. -/
def a239ConicCand (n : ℕ) (sp : CPoly ℚ) (q : PE) : Option KAntiR :=
  match (curveParam n sp).orElse fun _ ↦ twoParam n sp with
  | none => none
  | some par =>
    match (PE.mul (PE.subst par.X par.Y q) par.D).rat? with
    | none => none
    | some (num, den) =>
      let I0 := CPoly.integrateRational num den
      let g := qgcd I0.r I0.s
      let g2 := qgcd I0.gn I0.gd
      let I : CPoly.RationalIntegral ℚ :=
        { I0 with r := CPoly.trim (qdiv I0.r g), s := CPoly.trim (qdiv I0.s g),
                  gn := CPoly.trim (qdiv I0.gn g2), gd := CPoly.trim (qdiv I0.gd g2) }
      let roots := (ptCands.filter fun (a : ℚ) ↦ CPoly.Kron.evalC I.s a = 0).dedup
      let hE (c : CPoly ℚ) : EE :=
        c.foldr (fun (a : ℚ) (acc : EE) ↦ EE.add (EE.cst a) (EE.mul par.U acc)) (EE.cst 0)
      let v := canonEE n sp (EE.add (EE.mul (hE I.gn) (EE.inv (hE I.gd))) (hE I.Q))
      if CPoly.isZero I.r then some ⟨v, [], []⟩
      else if roots.length + 1 == (CPoly.trim I.s).length then
        some ⟨v, roots.map fun (a : ℚ) ↦
          (CPoly.Kron.evalC I.r a / CPoly.Kron.evalC (CPoly.deriv I.s) a,
            canonEE n sp (EE.sub par.U (EE.cst a))), []⟩
      else some ⟨v, [], [(I.r, I.s, canonEE n sp par.U)]⟩

/-- (a239) **A conic, or `yⁿ = c + b x`**, the input itself an expression in `x` and the one
radical (`a239Tree`): the candidate of the rationalising substitution checked on the input
tree (`checkCand`: `antiCheck_spec`, or `antiCheckR` with sums over roots). -/
def a239Conic (s : String) : Option (List String) :=
  if (s.splitOn " where ").length != 1 then none else
  match parse s with
  | .error _ => none
  | .ok p0 => do
    let (_, n, sp) ← a239Tree p0
    let e0 := p0.toEEy
    let A ← a239ConicCand n sp p0
    let tags ← checkCand n sp A e0
    if tags.isEmpty then none
    let thm := if A.rs.isEmpty then "antiCheck_spec" else
      "Curves.MT.Front.antiCheckR_spec, sums over roots by hasElementaryIntegral_rootSum"
    pure [s!"antiderivative, on the curve y^{n} = {polyStr sp}:", "  " ++ antiStr n sp A,
      s!"[certified antiderivative: {thm}, on the input tree in x and y: the candidate of " ++
        "the rationalising substitution of the display, checked on the curve by the zero test]"]

/-- (a239) The line of a part of a sum decided part by part: `part k: <expr>: elementary`. -/
def a239IsPart (l : String) : Bool := l.startsWith "part " && l.endsWith ": elementary"

/-- (a239) The lines of the part that begins at line `i` (indented by two spaces). -/
def a239Block (lines : List String) (i : ℕ) : List String :=
  (lines.drop (i + 1)).takeWhile fun (b : String) ↦ b.startsWith "  "

/-- (a239) A sum decided part by part with an elementary part without its antiderivative. -/
def a239WantsParts (lines : List String) : Bool :=
  !lines.any (fun (l : String) ↦ a221IsAntiTag l) &&
  !lines.any (fun (l : String) ↦ !l.startsWith "[" && !l.startsWith "  " &&
    a221Has l "not elementary") &&
  (List.range lines.length).any fun (i : ℕ) ↦
    a239IsPart (lines.getD i "") &&
      !(a239Block lines i).any fun (b : String) ↦ a221IsAntiTag b.trimLeft

/-- (a239) The expressions that the routes of the sums print as parts: the groups of terms
without common nodes (`termGroups`), one term, the sum of the others. -/
def a239PartPEs (p : PE) : List PE :=
  let ts := p.terms
  let ix := ts.zipIdx
  ((termGroups ts).map fun (g : List PE × List PE) ↦ sumPE g.1) ++
    ix.flatMap fun (ti : PE × ℕ) ↦
      [ti.1, sumPE ((ix.filter fun (tj : PE × ℕ) ↦ tj.2 != ti.2).map (·.1))]

/-- (a239) The antiderivative of one part: the certificate of a222's route when the part was
decided by it, the checked candidate on a radical curve, an exact derivative. -/
def a239PartAnti (pe : PE) (block : List String) : Option (List String) :=
  let own := block.any fun (b : String) ↦ a221Has b "the value of Uni.NZ222.epDecideG"
  (((if own then a239ExactPE pe true else none).orElse fun _ ↦
    if pe.trigArgs.isEmpty then pe.toUE.bind a239RadUE else none).orElse fun _ ↦
      if own then none else a239ExactPE pe false).orElse fun _ ↦ a239NestPE pe

/-- (a239) **A sum decided part by part**: the antiderivative of each elementary part that has
none, after the line of the part (the part is recognised by its printed expression). `none`
when no part gains one. -/
def a239Parts (s : String) (lines : List String) : Option (List String) :=
  if (s.splitOn " where ").length != 1 then none else
  match parse s with
  | .error _ => none
  | .ok p =>
    let cands := a239PartPEs p
    let out := (List.range lines.length).foldl (fun (acc : List String × Bool) (i : ℕ) ↦
      let l := lines.getD i ""
      let acc1 : List String × Bool := (acc.1 ++ [l], acc.2)
      if a239IsPart l then
        let block := a239Block lines i
        if block.any (fun (b : String) ↦ a221IsAntiTag b.trimLeft) then acc1 else
        let X := ": ".intercalate (((l.dropRight ": elementary".length).splitOn ": ").drop 1)
        match cands.find? (fun (c : PE) ↦ c.str == X) with
        | some pe =>
          match a239PartAnti pe block with
          | some add => (acc1.1 ++ add.map fun (a : String) ↦ "  " ++ a, true)
          | none => acc1
        | none => acc1
      else acc1) (([] : List String), false)
    if out.2 then some out.1 else none

/-- (a239) **The antiderivative of an answer "elementary" printed without a certified one**:
the lines of the answer with the antiderivative added; `none` when no certificate is found. -/
def a239Anti (s : String) (lines : List String) : Option (List String) :=
  if a239WantsDisp lines then
    ((a239RatSub s).orElse fun _ ↦ a239Conic s).map fun (add : List String) ↦
      match lines.findIdx? (fun (l : String) ↦ l.startsWith "[") with
      | some i => lines.take i ++ add ++ lines.drop i
      | none => lines ++ add
  else if lines.any a239IsPart then
    if a239WantsParts lines then a239Parts s lines else none
  else if a239Wants lines then
    let own := lines.any fun (l : String) ↦ a221Has l "the value of Uni.NZ222.epDecideG"
    ((((if own then a239Exact s true else none).orElse fun _ ↦ a239Rad s).orElse fun _ ↦
      if own then none else a239Exact s false).orElse fun _ ↦ a239Nest s).map
        fun (add : List String) ↦
      match lines.findIdx? a239IsE with
      | some i => lines.take (i + 1) ++ add ++ lines.drop (i + 1)
      | none => lines ++ add
  else none

/-- (a239) The answer is one of the routes whose own check gives the antiderivative
(a222's exact route, `uDecideKA`, `uDecideHL`, the binomial substitution, a conic shown through
its substitution): the longer clock of `Main.lean`. The other answers get the certificates of
their own (`a239Exact … false`, `a239Nest`) under the shorter one. -/
def a239Own (lines : List String) : Bool :=
  a239WantsDisp lines || lines.any fun (l : String) ↦
    a221Has l "the value of Uni.NZ222.epDecideG" ||
    a221Has l "the value of uDecideKA on the parsed expression" ||
    a221Has l "the value of uDecideHLF / uDecideNegF"

/-- (a239) The gate of `a239Anti` (text only). -/
def a239Gate (lines : List String) : Bool :=
  a239Wants lines || a239WantsDisp lines || a239WantsParts lines

end RTB.CLI
