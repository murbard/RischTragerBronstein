import RischTragerBronstein.CLI.KRed212
import RischTragerBronstein.CLI.RadSign
import RischTragerBronstein.Mixed.KRed221
import RischTragerBronstein.Mixed.KMix221
import RischTragerBronstein.Mixed.ProjTrace295

/-!
# (a221) The antiderivative of an elementary answer of `Uni.KR212.uDecideKRT`

a212's route decides a sum `∑ Rⱼ(x) yʲ` on `yⁿ = G` on its readings on radicals of lower order
(`Uni.KR212.kredRead`) and printed the decision alone. Here the readings that the decision
uses are recomputed (`Uni.KR221.kmixLeaves`, not trusted), each is answered as an input of its
own (`a221LeafAnti`: a189's eigen text, else `integrateText`), and when every reading comes back
with a certified antiderivative the answer prints them (`a221Anti`). A reading has the value of
its part of the input in every model of the input, its radical being a stated function of the
radical of the input (`Uni.KR221.kredRead_real`; `Uni.rnSig_val` for a rational radicand
normalized first; `ES.splitM_val` for the parts of a sum over several classes), so the sum of the
antiderivatives of the readings is an antiderivative of the input.
-/

namespace RTB.CLI

/-- (a221) `sub` occurs in `l`. -/
def a221Has (l sub : String) : Bool := (l.splitOn sub).length > 1

/-- (a221) The expression that a212's routes decide for the input `s`: the parsed expression,
or on a radical `where` curve the reading `y = root(G, n)` of `a212WhereText`. -/
def a221UE (s : String) : Option Uni.UE :=
  if (s.splitOn " where ").length != 1 then do
    if !a202RadWhereGate s then none
    let (_, Fq, e) ← whereParts s
    let (n, sh, p) ← Uni.radFind Fq
    -- (a272) not when `y^n - p` may be reducible (`a272RadRed`): the reading names one
    -- component of the curve
    if a272RadRed n p then none
    if !(CPoly.trim sh).isEmpty then none
    let aU ← (PE.ofPoly p).toUE
    Uni.radRead Fq n aU none e
  else
    match parse s with
    | .error _ => none
    | .ok p => if p.trigArgs.isEmpty then p.toUE else none

/-- (a221) A line of an answer that certifies an antiderivative. -/
def a221IsAntiTag (l : String) : Bool :=
  l.startsWith "[certified antiderivative" ||
    l.startsWith "[certified: decision and antiderivative" ||
    l.startsWith "[the antiderivative: the rational part" ||
    l.startsWith "[antiderivative assembled by unverified code"

/-- (a221) **A radicand `c qᵏ`, `gcd(k, n) = 1`** (`∛(x²)`): the reduction to the squarefree
radicand of `integrateCore` (`powRadDecide`, decided on the input tree), with the checked
antiderivative on the parametrised curve (`paramAnti`) of the reduced integrand, where
`integrateCore` runs `integratePE` (3 s on `(1 + x) ∛(x²)/(3 + x)`; 0.1 s here). -/
def a221PowRad (p : PE) : Option (List String) :=
  match p.radicands with
  | [(n, a0)] => do
    let (sp, den) ← a0.rat?
    if CPoly.trim den != [1] || !p.toEEy.nodesOf.isEmpty || !p.trigArgs.isEmpty ||
        !p.atanArgs.isEmpty then none
    let bq ← powRadDecide n sp a0 p p.toEEy
    if !bq.1 then none
    let ls ← paramAnti bq.2
    -- the new radical in terms of the radical of the reading, as `powRadDecide` defines it
    -- (display): `y = v^a/q^b`, `a k = 1 + b n`, the radicand being `c q^k`
    let spT := CPoly.trim sp
    let q0 := Curves.MT.Front.KS.qdiv spT (Curves.MT.Front.KS.qgcd spT (CPoly.deriv spT))
    let q := CPoly.smul (CPoly.lead q0)⁻¹ q0
    let k := (spT.length - 1) / (q.length - 1)
    let rel : String := match (List.range n).find? fun (a : ℕ) ↦ a * k % n = 1 with
      | some a => s!" (y = {(PE.root n a0).str}^{a}/({polyStr (CPoly.trim q)})^{(a * k - 1) / n})"
      | none => ""
    pure ((s!"integrand = {p.str}; the radical is written with a squarefree radicand{rel}:") ::
        ls ++
      [a296TP p ("[certified decision: kumDecide_spec with a certificate sub (a birational " ++
        "change of the curve, checked by substCheck), on the input tree]")])
  | _ => none

/-- (a221) **A reading answered as an input of its own**, with a certified antiderivative:
a189's text for a sum of eigen-terms (with a212's rational part), else the checked
antiderivative on a parametrised radical curve (`paramAnti`), else the default answer
`integrateText` (with the definition of `y` from the radical, `radSignLines`; `none` when the
printed antiderivative holds on a part of the domain only, `radSignBranch`). The lines without
the words of the decision. -/
def a221LeafAnti (u : Uni.UE) : Option (List String) :=
  let str := (ueToPE u).str
  let good : List String → Bool := fun (ls : List String) ↦
    !ls.any (fun (l : String) ↦ a221Has l "not elementary") && ls.any a221IsAntiTag &&
      ls.any (fun (l : String) ↦ !l.startsWith "[" && a221Has l "antiderivative")
  let viaEig : Option (List String) :=
    ((a189EigSumText (ueToPE u)).map fun (r : List String × Bool × Bool) ↦
      a212RatAnti r.1).filter good
  let fin : List String → Option (List String) := fun (ls0 : List String) ↦
    let ls := radSignLines str ls0
    if good ls && (radSignBranch str ls).isNone then some ls else none
  -- the parametrised radical curves first (`paramAnti`: 0.1 s on `(1 + x) ∛(x²)/(3 + x)`,
  -- where `integrateText` takes 3 s before it reaches the same answer)
  let r : Option (List String) :=
    ((viaEig.orElse fun _ ↦ (paramAnti (ueToPE u)).bind fin).orElse fun _ ↦
      (a221PowRad (ueToPE u)).bind fin).orElse fun _ ↦ fin (integrateText str)
  r.map fun (ls : List String) ↦
    (ls.filter fun (l : String) ↦ l != "elementary").map fun (l : String) ↦
      if l.startsWith "elementary; " then (l.drop 12).toString else l

/-- (a221) **The rational summands of a reading, integrated apart** by the library's rational
integrator (`ratInt`: `CPoly.integrateRational`, `integrateRational_correct`), as a212's
`a212RatAnti`; the lines, and the reading without these summands (`none`: no rational summand,
or nothing else). -/
def a221RatSplit (u : Uni.UE) : Option (List String × Uni.UE) :=
  let ss := Uni.summands u
  let rs := ss.filter fun (t : Uni.UE) ↦ t.nodes.isEmpty
  let ws := ss.filter fun (t : Uni.UE) ↦ !t.nodes.isEmpty
  if rs.isEmpty || ws.isEmpty then none else
  let rU := Uni.KR212.sumU rs
  match Uni.UE.ratOf rU with
  | some (N, D) =>
    if CPoly.isZero (CPoly.trim D) then none else
    let I := ratInt (CPoly.trim N) (CPoly.trim D)
    let ratS : List String := if I.1.isZ then [] else [rfStr I.1]
    let lgS : List String := if CPoly.isZero I.2.1 then [] else
      ["sum over the roots a of " ++ (polyStr I.2.2).replace "x" "a" ++ " of (" ++
        (polyStr I.2.1).replace "x" "a" ++ ")/(" ++
        (polyStr (CPoly.deriv I.2.2)).replace "x" "a" ++ ") * log(x - a)"]
    let body := if ratS.isEmpty && lgS.isEmpty then "0" else " + ".intercalate (ratS ++ lgS)
    some ([s!"the rational summands {(ueToPE rU).str}:", "  antiderivative:", "    " ++ body,
      "  [certified antiderivative: the library's rational integrator " ++
        "(CPoly.integrateRational: Hermite's reduction, the logarithmic part as the sum over " ++
        "the roots of its squarefree denominator; integrateRational_correct)]"],
      Uni.KR212.sumU ws)
  | none => none

/-- (a221) The head line of a reading: the part of the input, and what its radical is. -/
def a221LeafHead (many : Bool) (l : Uni.KR221.Leaf) : String :=
  let nm : String := match l.norm with
    | some (n, a, r0, sn, sd) =>
      s!"; {(PE.root n (ueToPE a)).str} = root({polyStr r0}, {n})*({polyStr sn})/({polyStr sd})"
    | none => ""
  let rd : String := match l.red with
    | some (n, G, d, n', rho, G1) =>
      s!"; its radical root({polyStr (CPoly.trim G1)}, {n'}) is " ++
      s!"root({polyStr (CPoly.trim G)}, {n})^{d}/({polyStr (CPoly.trim rho)})"
    | none => ""
  (if many then s!"the part {(ueToPE (ueTidy l.src)).str} of the integrand, " else "the integrand, ") ++
    (if l.norm.isNone && l.red.isNone then "as it is" else s!"read as {(ueToPE (ueTidy l.leaf)).str}") ++
    nm ++ rd ++ ":"

/-- (a221) An elementary answer of the route (`Uni.KR221.uDecideKRN_ok` on its certificate
line) without an antiderivative. -/
def a221Wants (lines : List String) : Bool :=
  lines.contains "elementary" &&
    lines.any (fun (l : String) ↦ a221Has l "Uni.KR221.uDecideKRN_ok") &&
    !lines.any (fun (l : String) ↦ !l.startsWith "[" && a221Has l "antiderivative")

/-- (a221) **The antiderivative of an elementary answer of `Uni.KR212.uDecideKRT`**: the lines
of the answer with the antiderivatives of the readings in place of the bare word; `none` when a
reading comes back without a certified antiderivative. -/
def a221Anti (s : String) (cert : Bool) (lines : List String) : Option (List String) := do
  if !a221Wants lines then none
  let ue ← a221UE s
  let D := Uni.KR221.krInner2 (uSearchU false) (a212RadC cert)
  if Uni.KR212.uDecideKMix D 6 ue != some true then none
  let leaves ← Uni.KR221.kmixLeaves D 6 ue
  let parts ← leaves.mapM fun (l : Uni.KR221.Leaf) ↦
    let u := ueTidy l.leaf
    -- the rational summands apart (first: the default answer for the whole reading can take
    -- seconds before it fails), the others as an input of their own
    match a221RatSplit u with
    | some rw => (a221LeafAnti rw.2).map fun (ls : List String) ↦ (l, ls ++ rw.1)
    | none => (a221LeafAnti u).map fun (ls : List String) ↦ (l, ls)
  let many : Bool := decide (2 ≤ parts.length)
  let block : List String := parts.flatMap fun (lp : Uni.KR221.Leaf × List String) ↦
    ("  " ++ a221LeafHead many lp.1) :: lp.2.map fun (m : String) ↦ "    " ++ m
  let head : String := if many then
      "elementary; antiderivative = the sum of the antiderivatives of the parts, each on its " ++
      "radical of lower order:"
    else "elementary; antiderivative, on the radical of lower order:"
  let tag : String :=
    "[antiderivative assembled by unverified code (a221Anti), not covered by a theorem: the " ++
    "sum of the antiderivatives of the readings that the decision uses " ++
    "(Uni.KR221.kmixLeaves, recomputed for the text, not trusted), each with the certificate " ++
    "printed with it; a reading is realized " ++
    "in every model of the input with the value of its part of the integrand, its radical " ++
    "being the function of the radical of the input stated with it (Uni.KR221.kredRead_real; " ++
    "Uni.rnSig_val for a rational radicand normalized first; ES.splitM_val for the parts of a " ++
    "sum over several classes); no theorem covers the list of readings, the regrouping of " ++
    "their rational summands (a221RatSplit) or the printing and parsing again of a reading " ++
    "before it is integrated (a221LeafAnti); the certified decision is the line " ++
    "Uni.KR221.uDecideKRN_ok]"
  pure (lines.flatMap fun (l : String) ↦ if l == "elementary" then head :: block ++ [tag] else [l])

/-! ### The route: `Uni.KR221.uDecideKRN` -/

/-- (a221) **The text of a decision of `Uni.KR221.uDecideKRN`** (in place of a212's `a212Body`):
a212's splitting `uDecideKMix` with the inner decider `Uni.KR221.krInner2` (the one-radical
deciders over `ℚ` before the Möbius/Kummer front end), else "not elementary" from a part
`∑_{d ∣ j} Rⱼ yʲ` (`Uni.KR221.projN_ok`). Without the certificate search, as `a212Body`. -/
def a221Body (ue : Uni.UE) (cert : Bool) : Option (List String) :=
  let D := Uni.KR221.krInner2 (uSearchU false) (a212RadC cert)
  match Uni.KR212.uDecideKMix D 6 ue with
  | some b =>
    let rd : String := match Uni.KR212.kredRead ue with
      | some u => s!"read on the radical of lower order as {(ueToPE u).str} " ++
        "(Uni.KR212.kredRead: v = y^d/rho(x), v^(n/d) = G1(x), G = rho^(n/d) G1 checked); "
      | none => ""
    some [s!"integrand = {(ueToPE ue).str}", if b then "elementary" else "not elementary",
      -- (a273, c01 D3) the function evaluated is named (`uDecideKMix` with `krInner2`); the
      -- name `Uni.KR221.uDecideKRN_ok` stays in the line (`a221Wants` looks for it)
      "[certified decision: the value of Uni.KR212.uDecideKMix (Uni.KR221.krInner2) 6 on the parsed expression " ++
      "(Uni.KR212.uDecideKMix_ok with Uni.KR221.krInner2_ok; the first step of " ++
      "Uni.KR221.uDecideKRN, whose theorem Uni.KR221.uDecideKRN_ok is not the one used, no " ++
      "equality of the two values being proved): " ++ rd ++ "the sum of terms R(x) y^j, y^n = G(x), is read " ++
      "on the radical v = y^d/rho of lower order (d the gcd of n and of the exponents of a " ++
      "class), a rational radicand normalized first (radPolyNorm_ok), and decided there by " ++
      "a189/a193's eigen deciders, by the one-radical deciders over Q (uDecideORX_ok), by the " ++
      "Moebius/Chebyshev/Kummer front end mobInnerD or by uDecideRQM " ++
      "(Uni.KR221.krInner2_ok); the field of the input is generated over the field of the " ++
      "reading by y, a root of y^d = rho v, a finite extension, so the decision there is the " ++
      "decision for the input (Uni.KR212.kredD_ok, subG_spec); a sum over several classes of " ++
      "exponents: the classes decided elementary split off one at a time " ++
      "(Uni.KR212.uDecideKMix_ok, ES.exactSplitL_ok)]"]
  | none =>
    match Uni.KR221.projTrace D 1 ue with
    | some (d, e') =>
      some [s!"integrand = {(ueToPE ue).str}", "not elementary",
        "[certified decision: the value of Uni.KR221.projTraceD (Uni.KR221.krInner2) 1 on " ++
        "the parsed expression (Uni.KR221.projTraceD_ok with Uni.KR221.krInner2_ok: the " ++
        "search for a part that uDecideKN decides not elementary, read as a decider that " ++
        "answers not elementary when it finds one; a value of the search is a value of " ++
        "Uni.KR221.projN, Uni.KR221.projTrace_projN, whose theorem is Uni.KR221.projN_ok): " ++
        "a sum of terms R_j(x) y^j on y^n = G(x) with several " ++
        "classes of exponents, none decided elementary; the part of the sum over the " ++
        s!"exponents j divisible by d = {d}, {(ueToPE (ueTidy e')).str}, is decided not " ++
        "elementary (by a212's splitting Uni.KR212.uDecideKMix on its radical of lower order, " ++
        "Uni.KR212.uDecideKMix_ok, Uni.KR221.krInner2_ok), and a sum with an elementary " ++
        "integral has this part with an elementary integral (Uni.KR221.proj_elem: with the " ++
        "data EigCurve.Hyp of the curve, checked by hypOK, the powers 1, y, ..., y^(n-1) are " ++
        "independent over C(x) for every field of constants C; the trace from C(x, y) down to " ++
        "C(x, y^d) of a Liouville form is a Liouville form, and the trace of the sum is a " ++
        "non-zero multiple of the part; Uni.KR221.projN_ok)]"]
    | none => none

/-- (a221) The root form: a212's gate (`a212RootGate`), `a221Body`. -/
def a221RootText (s : String) (cert : Bool) : Option (List String) :=
  if !a212RootGate s then none else
  match parse s with
  | .error _ => none
  | .ok p => do
    let ue ← p.toUE
    a221Body ue cert

/-- (a221) The `where` form `yⁿ = G(x)`, `G` not squarefree (a212's `a212WhereText` with
`a221Body`): the reading `y = root(G, n)` decided by a189's `Uni.uDecideEigSum`, else by
`Uni.KR221.uDecideKRN` (`Uni.radDecideD_spec`, `Uni.KR221.uDecideKRN_correct`). -/
def a221WhereText (s : String) (cert : Bool) : Option (List String) := do
  if !a202RadWhereGate s then none
  let (_, Fq, e) ← whereParts s
  let (n, sh, p) ← Uni.radFind Fq
  -- (a272) not when `y^n - p` may be reducible (`a272RadRed`): the reading names one
  -- component of the curve
  if a272RadRed n p then none
  if !(CPoly.trim sh).isEmpty then none
  let pP := PE.ofPoly p
  let aU ← pP.toUE
  let ue ← Uni.radRead Fq n aU none e
  let hd : String → String := fun (thm : String) ↦
    s!"read as y = {(PE.root n pP).str}: the curve is y^{n} = {polyStr p} (radRead_real: " ++
    "every model of the curve realizes this expression, with the value of the integrand; the " ++
    "decision below holds on the curve by Uni.radDecideD_spec, the decider being correct for " ++
    s!"every realization: {thm})"
  match Uni.uDecideEigSum ue with
  | some b =>
    let r : List String := match a189EigSumText (ueToPE ue) with
      | some r => r.1
      | none => [s!"integrand = {(ueToPE ue).str}", if b then "elementary" else "not elementary",
          "[certified decision: the value of Uni.uDecideEigSum on the reading " ++
          "(Uni.uDecideEigSum_ok)]"]
    pure (hd "Uni.KR212.uDecideEigSum_correct" :: r)
  | none =>
    let r ← a221Body ue cert
    pure (hd "Uni.KR221.uDecideKRN_correct" :: r)

/-- (a221) **a212's curve front end `a212AlgTextR` with `a221WhereText` in place of
`a212WhereText`** (after the quick routes, before the general curve integrator, which does not
end on these curves). -/
def a221AlgTextR (s : String) (anti : Bool := false) (search : Bool := true) (cert : Bool := true)
    (bud : Option A161Bud := none) : Option (List String) :=
  if anti || !a202RadWhereGate s then algTextR s anti search cert bud
  else
    match linCurveText s with
    | some r => some r
    | none =>
      match radCurveText s search cert bud with
      | some r => some r
      | none =>
        match swapCurveText s search cert with
        | some r => some r
        | none =>
          match monicCurveText s search cert with
          | some r => some r
          | none =>
            match a221WhereText s cert with
            | some r => some r
            | none => algText s anti

end RTB.CLI
