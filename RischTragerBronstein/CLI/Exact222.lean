import RischTragerBronstein.CLI.Exact211
import RischTragerBronstein.Mixed.ExactProp222

/-!
# (a222) Exact derivatives proposed and checked: a211's route with the nonzero tests of
`Uni.NZ222`, logarithms of sums, and no reference call without an exact part

a211's late route (`a211Text`) on the inputs it left undecided (survey194 w474, w497, o031,
w466), and its cost on the inputs that stay undecided.

* `a222ExactText`: a211's reading (`a211Read`), then `Uni.NZ222.epDecideG` on the proposals of
  `Uni.EP222.cands` (`Uni.NZ222.epDecideG_ok`): a211's products of factors, with the logarithms
  `log(Y + c G)`, `Y² = c² G² + d` (the shape of an `asinh`), and `log((1 + G)/(1 − G))` (the
  shape of an `atanh`); the check is a211's identity `e − L − R = F′` in normal forms, with the
  nonzero test `Uni.NZ222.nzG` and, for a logarithm of a sum that no test knows nonzero, the
  identity as a polynomial in its inverse (`Uni.NZ222.rtCheckH`).
* `a222Text`: that route, else the sum part by part as `a211Text` reads it (`termwiseRef`,
  then one term removed, the combinator `Uni.ES.exactSplit_ok`), **the reference function
  called on a part only when the exact route has decided another part**: an input without an
  exact part costs the proposals (milliseconds), not the reference function on its parts.

Tried only on an input that the other routes leave undecided (`Main.lean`), in every mode.
-/

namespace RTB.CLI

open Uni

/-- (a222) The gate of a proposal (time only): no term left over, or the terms left over are
terms of `ldDecide` in the atoms of the read expression (the check asks for that first). -/
def a222PropGate (ue : Uni.UE) (c : Uni.NZ222.Prop222) : Bool :=
  c.2.1 == Uni.UE.cst 0 || Uni.LD.ldSum (Uni.UE.x :: ue.nodes) c.2.1

/-- (a222) **An exact derivative of a product of factors of the integrand, plus logarithmic
terms** (survey194 w474, w497 without its last term): `Uni.NZ222.epDecideG` on the read
expression and the proposals of `Uni.EP222.cands` (`Uni.NZ222.epDecideG_ok`, for every list of
proposals); *elementary* only. -/
def a222ExactText (p : PE) : Option (List String) := do
  let q := a211Read p
  let ue ← if q.trigArgsAll.isEmpty then q.toUE else q.trigNestUE
  if !a211Gate ue then none
  let cs := (Uni.EP222.cands ue).filter (a222PropGate ue)
  let ((F, R, Ls, _), b) ←
    (cs.take 8).findSome? fun c ↦ (Uni.NZ222.epDecideG [c] ue).map fun b ↦ (c, b)
  if !b then none
  let rd := if q == p then [] else
    ["read as " ++ q.str ++ " (log(a^(1/k)) = log(a)/k and exp(k b) = exp(b)^k: identities " ++
      "of the complex functions at every point, principal branches, Uni.GE.UET.logRoot_fv, " ++
      "Uni.GE.UET.expInt_fv), then:"]
  let tr := if q.trigArgsAll.isEmpty then "" else
    ", read with sin a = (t - 1/t)/(2i), cos a = (t + 1/t)/2, t = exp(i*a) at every depth, " ++
      "i = root(-1, 2)"
  let lsS := if Ls.isEmpty then "" else
    "; logarithmic terms c D'/D: " ++ "; ".intercalate
      (Ls.map fun (l : ℚ × Uni.UE) ↦ "c = " ++ qStr l.1 ++ ", D = " ++ (ueToPE l.2).str)
  let rS := if R = Uni.UE.cst 0 then "" else "; R = " ++ (ueToPE R).str
  pure (rd ++ ["integrand = " ++ q.str ++ tr, "elementary",
    -- (a290) without a reading (`q == p`, no sine or cosine) the expression is `PE.toUE` of
    -- the parse
    "[certified decision: the value of Uni.NZ222.epDecideG on the " ++
      (if q == p && q.trigArgsAll.isEmpty then "parsed" else "read") ++ " expression and the " ++
      "proposal (Uni.NZ222.epDecideG_ok, for every proposal): the proposal F = " ++
      (ueToPE F).str ++ lsS ++ rS ++
      " (Uni.EP222.cands, untrusted: the products of at most four factors of the " ++
      "integrand, its nodes and the sums that are factors of its terms, whose derivative is " ++
      "proportional to a part of the integrand at three points modulo a prime; the " ++
      "logarithms of Y + c G for a square root Y among the nodes and of (1 + G)/(1 - G), G " ++
      "such a product, found the same way) checked: e - L - R = q F' for a rational q, " ++
      "in normal forms " ++
      "reduced by the relations of the radicals, L the logarithmic terms, R terms of " ++
      "ldDecide; a polynomial inverted is known nonzero as a monomial in atoms known " ++
      "nonzero, as the numerator of a polynomial with rational coefficients in an expression " ++
      "whose derivative is nonzero (an element with a nonzero derivative is not algebraic " ++
      "over the rationals), as a product of such factors (the factorization checked by " ++
      "multiplication), as a factor of a product known nonzero, or by elimination " ++
      "(Uni.NZ222.nzG_ne); else, for a logarithm of a sum S that no test knows nonzero, the " ++
      "identity is checked with the constants 1, ..., d + 1 in the place of 1/S, both sides " ++
      "polynomials of degree at most d in 1/S (Uni.NZ222.rtCheckH_hei); also after the " ++
      "normalization of a radical of a rational radicand (RNG.rnRun_ok): elementary only]"] ++
    (if q == p then [] else [a183GermLine p q]))

/-- (a222) A proposal without a term left over exists for the whole input (time only: when its
check fails, the parts are not tried). -/
def a222Whole (p : PE) : Bool :=
  let q := a211Read p
  match (if q.trigArgsAll.isEmpty then q.toUE else q.trigNestUE) with
  | some ue => a211Gate ue && (Uni.EP222.cands ue).any fun c ↦ c.2.1 == Uni.UE.cst 0
  | none => false

/-- (a222) `a183SplitText` with the reference function called only beside an exact part: one
summand `h` with a node in common with the others and without all the nodes (at most three
candidates, the fewest nodes first) and the sum `f` of the others; `none` unless `ex` decides
`h` or `f`; the other part by `ex`, else by `ref`. The combinator and the certificate line are
those of `a183SplitText` (`Uni.ES.exactSplit_ok`). -/
def a222SplitText (p : PE) (ex : PE → Option (List String)) (ref : PE → List String) :
    Option (List String) := do
  let ts := p.terms
  if ts.length < 2 || ts.length > 12 then none
  let all := (ts.flatMap PE.atomsT).eraseDups
  let ix := ts.zipIdx
  let nAt : PE → ℕ := fun (t : PE) ↦ t.atomsT.eraseDups.length
  let cands := (ix.filter fun (ti : PE × ℕ) ↦
    let ats := ti.1.atomsT
    let others := (ix.filter fun (tj : PE × ℕ) ↦ tj.2 != ti.2).flatMap fun (tj : PE × ℕ) ↦
      tj.1.atomsT
    !ats.isEmpty && nAt ti.1 < all.length && ats.any fun (n : PE) ↦ others.contains n).mergeSort
      fun (a b : PE × ℕ) ↦ nAt a.1 ≤ nAt b.1
  let ansOf : List String → Option Bool := fun (r : List String) ↦
    let ansL := r.filter fun (l : String) ↦ l.startsWith "elementary" ||
      l.startsWith "not elementary"
    if ansL.isEmpty then none
    else some (!ansL.any fun (l : String) ↦ l.startsWith "not elementary")
  let sub : List String → List String := fun (r : List String) ↦
    (r.filter fun (l : String) ↦ !l.startsWith "integrand" && !l.startsWith "elementary" &&
      !l.startsWith "not elementary").map fun (l : String) ↦ "  " ++ l
  (cands.take 3).findSome? fun (ti : PE × ℕ) ↦ do
    let h := ti.1
    let f := sumPE ((ix.filter fun (tj : PE × ℕ) ↦ tj.2 != ti.2).map (·.1))
    -- the larger part first: the exact part of the inputs of the survey
    let xf := ex f
    let xh := if xf.isSome then none else ex h
    if xf.isNone && xh.isNone then none
    let rf := match xf with
      | some r => r
      | none => ref f
    let rh := match xh with
      | some r => r
      | none => (ex h).getD (ref h)
    let bh ← ansOf rh
    let bf ← ansOf rf
    if !bh && !bf then none
    let w : Bool → String := fun (b : Bool) ↦ if b then "elementary" else "not elementary"
    pure ([s!"integrand = {p.str}, a sum of 2 parts with common nodes, each decided in the " ++
        "field of its own nodes",
      s!"part 1: {f.str}: " ++ w bf] ++ sub rf ++ [s!"part 2: {h.str}: " ++ w bh] ++ sub rh ++
      [w (bh && bf),
       "[certified decision: each part decided by the reference function in the field " ++
         "generated by x and its own nodes (the certificates of the parts above); the other " ++
         "nodes of the sum are put back one at a time, each an exponential, a logarithm, a " ++
         "root, an arctangent or a sine and cosine pair of an element of the field before " ++
         "it, so the decision of a part holds over the field of the sum (Uni.zsum_spec, " ++
         "Uni.ES.part_spec; hei_iff_steps); one part has an elementary integral over the " ++
         "field of the sum, so the sum has one iff the other part has one " ++
         "(Uni.ES.exactSplit_ok : UOK D1 -> UOK D -> UOK (exactSplit D1 D m), " ++
         "Mixed/ExactSplit183.lean; HasElementaryIntegral.add, .sub); for a part decided " ++
         "through a reading or in the function semantics, its decision in the field of the " ++
         "germs of its own node functions is the decision in the field of the germs of " ++
         "the node functions of the sum, at every good point (Uni.GE.hei_gR_nodes, " ++
         "Mixed/GermEq183.lean)]"])

/-- (a222) **`a222ExactText`, else the sum part by part, the reference function only beside an
exact part**: the parts without common nodes (`termwiseRef`) when `a222ExactText` decides one
of them, else the sum with one term removed (`a222SplitText`); no part is tried when a proposal
for the whole input was checked and refused (`a222Whole`). `none` on a parse error or
without a decision. -/
def a222Text (s : String) (search cert : Bool) : Option (List String) :=
  match parse s with
  | .ok p =>
    (a222ExactText p).orElse fun _ ↦
      -- a proposal for the whole input was checked and refused: no part is tried (time only)
      if a222Whole p then none else
      let qs := (termGroups p.terms).map fun (g : List PE × List PE) ↦ sumPE g.1
      -- the exact route on each part, once
      let xs := qs.map a222ExactText
      let tw : Option (List String) :=
        if qs.length < 2 || xs.all Option.isNone then none
        else termwiseRef (fun (q : PE) ↦
          match (qs.zip xs).find? fun (qx : PE × Option (List String)) ↦ qx.1 == q with
          | some (_, some r) => r
          | _ => a211RefPart q search cert) p
      tw.orElse fun _ ↦
        a222SplitText p a222ExactText fun (q : PE) ↦ a211RefPart q search cert
  | .error _ => none

end RTB.CLI
