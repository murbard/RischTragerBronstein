import RischTragerBronstein.CLI.Where202
import RischTragerBronstein.Mixed.KRed212

/-!
# (a212) Eigen-terms on `yⁿ = G`: the cases a193 left open

* `a212RootText` (gate `a212RootGate`): a sum `∑ Rⱼ(x) yʲ` on `y = root(n, G)` (a radicand that is not squarefree, or a
  rational radicand), some exponent `j` with `gcd(j, n) > 1` (`Uni.KR212.powGate`), that
  a189/a193's eigen deciders refuse: read on the radical of lower order and decided by
  `Uni.KR212.uDecideKRT` (`Uni.KR212.uDecideKRT_ok`).
* `a212WhereText`, `a212AlgTextR`: on a `where` curve `yⁿ = G(x)` with `G` not squarefree, the
  reading `y = root(G, n)` (`Uni.radRead`) decided by a189's `Uni.uDecideEigSum`
  (`y where y^6 = x^2*(x+1)^3`) or by `uDecideKRT` (`Uni.radDecideD_spec`,
  `Uni.KR212.uDecideEigSum_correct`, `Uni.KR212.uDecideKRT_correct`): after the quick routes of
  the curve front end, before the general curve integrator, which does not end on these curves.
* `a212RatAnti`: an elementary sum of eigen-terms with a rational part (a189, a193): the
  antiderivative of the rational part (`CPoly.integrateRational`, `integrateRational_correct`)
  added to that of the eigen-terms.
-/

namespace RTB.CLI

/-- (a212) The radicand of the only node is a polynomial that is not squarefree, or a rational
function that is not a polynomial. Not trusted: it only chooses the route. -/
def a212Gate (ue : Uni.UE) : Bool :=
  match ue.nodes.eraseDups with
  | [.root _ g] =>
    match Uni.UE.polyOf g with
    | some p => decide (((EigU.sfChain 2 p).getD 1 []).length > 1)
    | none => (Uni.UE.ratOf g).isSome
  | _ => false

/-- (a212) The certificate function of the radical normalization (as `a170LinRadMob`). -/
def a212RadC (cert : Bool) : Uni.UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × Uni.UE) :=
  if cert then a171RadCert else fun _ ↦ none

/-- (a212) **The text of a decision of `Uni.KR212.uDecideKRT`.** Without the certificate search
(`uSearchU false`, whatever `srch`): the splitting of a sum over several classes tries every part,
and the search has no clock on a part that is not elementary (`root(x^2*(x+1)^3,6)^3/(x+2) +
root(x^2*(x+1)^3,6)^2/(x+3) + 1/(x+4)` ran for more than 20 s with it, 0.15 s without). -/
def a212Body (ue : Uni.UE) (_srch cert : Bool) : Option (List String) := do
  let b ← Uni.KR212.uDecideKRT (uSearchU false) (a212RadC cert) ue
  let rd : String := match Uni.KR212.kredRead ue with
    | some u => s!"read on the radical of lower order as {(ueToPE u).str} (Uni.KR212.kredRead: " ++
      "v = y^d/rho(x), v^(n/d) = G1(x), G = rho^(n/d) G1 checked); "
    | none => ""
  pure [s!"integrand = {(ueToPE ue).str}", if b then "elementary" else "not elementary",
    "[certified decision: the value of Uni.KR212.uDecideKRT on the parsed expression " ++
    "(Uni.KR212.uDecideKRT_ok): " ++ rd ++ "the sum of terms R(x) y^j, y^n = G(x), is read on " ++
    "the radical v = y^d/rho of lower order (d the gcd of n and of the exponents of a class), " ++
    "a rational radicand normalized first (radPolyNorm_ok), and decided there by a189/a193's " ++
    "eigen deciders, by the Moebius/Chebyshev/Kummer front end mobInnerD or by uDecideRQM " ++
    "(Uni.KR212.krInner_ok); the field of the input is generated over the field of the " ++
    "reading by y, a root of y^d = rho v, a finite extension, so the decision there is the " ++
    "decision for the input (Uni.KR212.kredD_ok, subG_spec); a sum over several classes of " ++
    "exponents: the classes decided elementary split off one at a time " ++
    "(Uni.KR212.uDecideKMix_ok, ES.exactSplitL_ok)]"]

/-- (a212) The inputs of `a212RootText`: not a `where` form, one radical `root(n, G)` with `G`
not squarefree or not a polynomial (`a212Gate`), some summand a power `root(n, G)^j` with
`gcd(j, n) > 1` (`Uni.KR212.powGate`), and a189's `Uni.uDecideEigSum` refuses. Not trusted: it
only chooses the route. -/
def a212RootGate (s : String) : Bool :=
  if (s.splitOn " where ").length != 1 then false else
  match parse s with
  | .error _ => false
  | .ok p =>
    p.trigArgs.isEmpty &&
      match p.toUE with
      | some ue => a212Gate ue && Uni.KR212.powGate ue && (Uni.uDecideEigSum ue).isNone
      | none => false

/-- (a212) **A radical `root(n, G)` with `G` not squarefree or not a polynomial, a power of it on a
radical of lower order, the sum refused by a189's and a193's eigen deciders**
(`a212RootGate`): `Uni.KR212.uDecideKRT`. `none` outside this class or without a decision. -/
def a212RootText (s : String) (srch cert : Bool) : Option (List String) :=
  if !a212RootGate s then none else
  match parse s with
  | .error _ => none
  | .ok p => do
    let ue ← p.toUE
    a212Body ue srch cert

/-- (a212) **A radical `where` curve `yⁿ = G(x)`, `G` not squarefree** (`y where y^6 =
x^2*(x+1)^3`, `y^3/(x+2)` on the same curve): the reading `y = root(G, n)` decided by a189's
`Uni.uDecideEigSum`, else by `Uni.KR212.uDecideKRT` (`Uni.radDecideD_spec`). -/
def a212WhereText (s : String) (srch cert : Bool) : Option (List String) := do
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
  -- `Uni.radDecideD D Fq n aU none e` is `(Uni.radRead Fq n aU none e).bind D`: `D ue` below
  match Uni.uDecideEigSum ue with
  | some b =>
    let r : List String := match a189EigSumText (ueToPE ue) with
      | some r => r.1
      | none => [s!"integrand = {(ueToPE ue).str}", if b then "elementary" else "not elementary",
          "[certified decision: the value of Uni.uDecideEigSum on the reading " ++
          "(Uni.uDecideEigSum_ok)]"]
    pure (hd "Uni.KR212.uDecideEigSum_correct" :: r)
  | none =>
    let r ← a212Body ue srch cert
    pure (hd "Uni.KR212.uDecideKRT_correct" :: r)

/-- (a212) **The curve front end `algTextR`, with `a212WhereText` before the general curve
integrator**: on a radical `where` curve `yⁿ = G(x)` with `G` not squarefree
(`a202RadWhereGate`), the quick routes of `algTextR` first, unchanged (`linCurveText`,
`radCurveText`, `swapCurveText`, `monicCurveText`: their answers and antiderivatives are kept),
then `a212WhereText`, then the general integrator `algText`, which does not end on
`y where y^6 = x^2*(x+1)^3`. `algTextR` itself on every other input and with `--anti`. -/
def a212AlgTextR (s : String) (anti : Bool := false) (search : Bool := true) (cert : Bool := true)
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
            match a212WhereText s search cert with
            | some r => some r
            | none => algText s anti

/-- (a212) **The antiderivative of an elementary sum of eigen-terms with a rational part**
(a189's and a193's texts: "the integral is the integral of the rational function R plus A"):
`∫ R` by the library's rational integrator (`ratInt`: `CPoly.integrateRational`, Hermite's
reduction and the Rothstein–Trager sum over the roots of the squarefree denominator of the
logarithmic part, `integrateRational_correct`), plus `A`. The lines unchanged otherwise. -/
def a212RatAnti (r : List String) : List String :=
  let key := "[the integral is the integral of the rational function "
  if r.any (fun (l : String) ↦ l.startsWith "antiderivative") ||
      !(r.any fun (l : String) ↦ l == "elementary") then r
  else
    match r.find? (fun (l : String) ↦ l.startsWith key) with
    | none => r
    | some l =>
      match l.splitOn key with
      | [_, rest] =>
        match rest.splitOn " plus " with
        | rs :: more =>
          match (" plus ".intercalate more).splitOn " (EigCurve.eig_term_anti" with
          | anti :: _ :: _ =>
            match parse rs with
            | .ok pr =>
              match pr.toUE.bind Uni.UE.ratOf with
              | some (N, D) =>
                if CPoly.isZero (CPoly.trim D) then r else
                let I := ratInt (CPoly.trim N) (CPoly.trim D)
                let ratS : List String := if I.1.isZ then [] else [rfStr I.1]
                let lgS : List String := if CPoly.isZero I.2.1 then [] else
                  ["sum over the roots a of " ++ (polyStr I.2.2).replace "x" "a" ++ " of (" ++
                    (polyStr I.2.1).replace "x" "a" ++ ")/(" ++
                    (polyStr (CPoly.deriv I.2.2)).replace "x" "a" ++ ") * log(x - a)"]
                let ln := "antiderivative = " ++ " + ".intercalate (ratS ++ lgS ++ [anti])
                let note := "[the antiderivative: the rational part " ++ rs ++ " integrated by " ++
                  "the library's rational integrator (CPoly.integrateRational: Hermite's " ++
                  "reduction, the logarithmic part as the sum over the roots of its squarefree " ++
                  "denominator; integrateRational_correct), printed in lowest terms, plus the " ++
                  "eigen-terms of the line above (EigCurve.eig_term_anti is the identity for " ++
                  "the S_j, k_j that the decision checks); the line is assembled by unverified " ++
                  "code (a212RatAnti: the rational part and the eigen-terms are read back " ++
                  "from the printed answer, the eigen-terms printed from data that is not " ++
                  "trusted) and is not covered by a theorem]"
                (r.foldr (fun (m : String) (acc : List String) ↦
                  if m == "elementary" then m :: ln :: acc else m :: acc) []) ++ [note]
              | none => r
            | .error _ => r
          | _ => r
        | [] => r
      | _ => r

end RTB.CLI
