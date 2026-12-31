import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.EigRed193

/-!
# (a193) Eigen-terms whose character fails `HJ`: the radical of lower order

`a193EigRedText`: a sum of terms `R(x) · root(n, G)^e` that a189's `Uni.uDecideEigSum` refuses,
decided by `Uni.uDecideEigRed` (`Mixed/EigRed193.lean`) on the curve `v^(n/d) = G1`,
`v = y^d/rho`, `G = rho^(n/d) G1`. The same in every mode.
-/

namespace RTB.CLI

/-- (a193) **A sum of eigen-terms read on the radical of lower order**: the text for an answer
of `Uni.uDecideEigRed`. -/
def a193EigRedOne (ue : Uni.UE) : Option (List String) := do
    let b ← Uni.uDecideEigRed ue
    let (n, _, d, rho, G1, d0, c0, tds) ← Uni.eigRedInfo ue
    let y : String := match ue.nodes.head? with
      | some r => (ueToPE r).str
      | none => "y"
    let n' : ℕ := n / d
    let rs : String := polyStr (CPoly.trim rho)
    let v : String :=
      (if d = 1 then y else s!"{y}^{d}") ++ (if rs = "1" then "" else s!"/({rs})")
    let ps : String := polyStr (CPoly.trim d0.P)
    let pk : ℕ → String := fun (k : ℕ) ↦
      if k ≤ 1 then "" else if k = 2 then s!"/({ps})" else s!"/({ps})^{k - 1}"
    let vj : ℕ → String := fun (j : ℕ) ↦ if j = 1 then s!"({v})" else s!"({v})^{j}"
    let anti : String := " + ".intercalate (tds.map fun (jt : ℕ × EigU.TD) ↦
      s!"({polyStr (CPoly.trim jt.2.S)})*{vj jt.1}{pk jt.2.k}")
    let ratZero : Bool := CPoly.isZero c0.1
    let rat : String := s!"({polyStr (CPoly.trim c0.1)})/({polyStr (CPoly.trim c0.2)})"
    let terms : String := "; ".intercalate (tds.map fun (jt : ℕ × EigU.TD) ↦
      s!"j = {jt.1}: B_{jt.1} = {polyStr (CPoly.trim jt.2.B)}, k_{jt.1} = {jt.2.k}")
    let why : String :=
      s!"the value of Uni.uDecideEigRed on the parsed expression (Uni.uDecideEigRed_ok): on " ++
      s!"the curve y^{n} = G(x), y = {y}, the exponents present and {n} have the common " ++
      s!"divisor d = {d}, and G = rho^{n'} G1 with rho = {rs}, G1 = " ++
      s!"{polyStr (CPoly.trim G1)} (checked): v = {v} satisfies v^{n'} = G1, the integrand is " ++
      (if ratZero then "the sum of the eigen-terms "
        else s!"the rational function {rat} plus the eigen-terms ") ++
      s!"B_j v^j/P^(k_j) on this curve, P = {ps} the squarefree part of G1, {terms}; it lies " ++
      "in the differential field Kc(x, v), over which the field Kc(x, y) of the input is " ++
      s!"algebraic (y^{d} = rho v), so the decision over Kc(x, v) is the decision for the " ++
      "input (hasElementaryIntegral_isAlgebraic_iff; EigU.eigRedDec_spec); over Kc(x, v) it " ++
      "is a189's eigenfunction decision for a sum (EigU.eigSumDec_spec: EigCurve.Hyp and " ++
      "EigCurve.HJ checked for the reduced curve, each B_j = P S_j' + (j T - (k_j - 1) P') " ++
      "S_j, T = P G1'/(n' G1), decided by a triangular reduction)"
    let body : List String :=
      if b then
        if ratZero then
          [s!"antiderivative = {anti}",
           "[certified decision: the eigenfunction decision on the " ++
             "radical of lower order: " ++ why ++ "; the antiderivative line is not " ++
             "covered by a theorem: it is printed by unverified code from the data of the " ++
             "decision recomputed for the text (Uni.eigRedInfo, not trusted); for the S_j, " ++
             "k_j that the decision checks, (S_j v^j/P^(k_j - 1))' = B_j v^j/P^(k_j) is " ++
             "EigCurve.eig_term_anti, the reductions without remainder checked by " ++
             "EigU.decOK]"]
        else
          [s!"[certified decision: {why}]",
           s!"[the integral is the integral of the rational function {rat} plus {anti} " ++
             "(EigCurve.eig_term_anti; the reductions without remainder checked, EigU.decOK; " ++
             "the eigen-terms are printed from Uni.eigRedInfo, not trusted, by unverified code)]"]
      else
        [s!"[certified decision: {why}]"] ++
        (tds.filter fun (jt : ℕ × EigU.TD) ↦ !CPoly.isZero jt.2.Rem).map
          fun (jt : ℕ × EigU.TD) ↦
            s!"[j = {jt.1}: the remainder of the reduction of B_{jt.1} by S -> P S' + " ++
            s!"(j T - (k_j - 1) P') S: {polyStr (CPoly.trim jt.2.Rem)}, of degree < deg P - 1 " ++
            "and not 0: this term alone has no elementary integral]"
    pure ([s!"integrand = {(ueToPE ue).str}", if b then "elementary" else "not elementary"] ++
      body)

/-- (a193) Whether the radicand of the first node is a squarefree polynomial (`true` when the
first node is not a radical of a polynomial). Not trusted: it only chooses the route. -/
def a193RadSqfree (ue : Uni.UE) : Bool :=
  match ue.nodes.head? with
  | some (.root _ g) =>
    match Uni.UE.polyOf g with
    | some p => decide (((EigU.sfChain 2 p).getD 1 []).length ≤ 1)
    | none => true
  | _ => true

/-- (a193) **Sums of eigen-terms that a189's `Uni.uDecideEigSum` refuses**: one class of
exponents on the radical of lower order (`a193EigRedOne`), else several classes, those decided
elementary split off one at a time (`Uni.uDecideEigMix 6`). `none` when `Uni.uDecideEigSum`
answers or nothing is decided, and on a squarefree radicand (as `a189EigEarly`: the chain
decides those sums with its own texts and antiderivatives, `x^(1/4) + x^(1/3)`). -/
def a193EigRedText (s : String) : Option (List String) :=
  match parse s with
  | .error _ => none
  | .ok p => do
    if !p.trigArgs.isEmpty then none
    let ue ← p.toUE
    if a193RadSqfree ue then none
    if (Uni.uDecideEigSum ue).isSome then none
    match a193EigRedOne ue with
    | some r => pure r
    | none =>
      let b ← Uni.uDecideEigMix 6 ue
      let ms := Uni.eigMixTrace 6 ue
      let parts : List String := (ms.foldl
        (fun (acc : Uni.UE × List String) (m : List Bool) ↦
          let r := Uni.ES.splitM acc.1 m
          (Uni.ES.ovU r.2.1, acc.2 ++ [(ueToPE (Uni.ES.ovU r.1)).str]))
        (ue, [])).2
      let rest : String := (ueToPE (ms.foldl
        (fun (acc : Uni.UE) (m : List Bool) ↦ Uni.ES.ovU (Uni.ES.splitM acc m).2.1) ue)).str
      pure [s!"integrand = {(ueToPE ue).str}", if b then "elementary" else "not elementary",
        "[certified decision: the value of Uni.uDecideEigMix 6 on the parsed expression " ++
        "(Uni.uDecideEigMix_ok): the summands are grouped by the gcd of the exponent of the " ++
        "radical and its order; the parts " ++ "; ".intercalate parts ++
        " have elementary integrals over the field of the sum, each decided on its radical " ++
        "of lower order or by a189's decision for a sum (Uni.uDecideEigRed_ok, " ++
        "Uni.uDecideEigSum_ok), so the sum has an elementary integral iff the rest " ++
        rest ++ " has one (Uni.ES.exactSplit_ok; HasElementaryIntegral.add, .sub), and the " ++
        "rest is decided in the same way: " ++
        (if b then "elementary" else "not elementary") ++ "]"]

end RTB.CLI
