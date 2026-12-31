import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.ExactProp211

/-!
# (a211) Exact derivatives of products of the factors of the integrand

The inputs that a198 left in cause 2 of survey194 (trigonometric functions of a logarithm of a
non-monomial, under radicals, beside an arctangent of `exp(exp x)`): each is `F′`, or `F′` plus
one term that the reference function decides, with `F` a product of factors of the integrand.

* `a211ExactText`: the input read as the chain reads it (`a178ReadQ`, then `exp(k b)` as
  `exp(b)^k` for the other exponentials `exp(b)` of the input, `PE.a211ExpPow`; sines and
  cosines through `exp(i a)`, `PE.trigNestUE`), then `Uni.EP211.epDecide` on the read expression
  (`Uni.EP211.epDecideL_ok`): *elementary* when a proposal of `Uni.EP211.cands` passes the
  check of `Uni.RTX.rtDecidePR` / `Uni.RTX.rtCheckE`.
* `a211Text`: that route, else the sum part by part: the parts without common nodes
  (`termwiseRef`, `hei_iff_steps`), else the sum with one term removed (`a183SplitText`, the
  combinator `Uni.ES.exactSplit_ok`); a part is decided by `a211ExactText`, else by the
  reference function in the field of its own nodes.

Tried only on an input that the other routes leave undecided (`Main.lean`), in every mode.
-/

namespace RTB.CLI

open Uni

/-- (a211) `k b` for an integer `k` and an argument `b` of another exponential of the input:
`(b, k)`. -/
def a211Mult (bs : List PE) : PE → Option (PE × ℤ)
  | .mul (.num k) b => if k.den = 1 ∧ bs.contains b then some (b, k.num) else none
  | .mul b (.num k) => if k.den = 1 ∧ bs.contains b then some (b, k.num) else none
  | .neg b => if bs.contains b then some (b, -1) else none
  | _ => none

/-- (a211) `exp(k b)` read `exp(b)^k`, `exp(-k b)` read `1/exp(b)^k`, for the arguments `b` of
the other exponentials of the input (`Uni.GE.expInt_fv`: an identity of the complex functions at
every point). -/
def PE.a211ExpPow (bs : List PE) : PE → PE
  | .x => .x
  | .num q => .num q
  | .add a b => .add (a.a211ExpPow bs) (b.a211ExpPow bs)
  | .mul a b => .mul (a.a211ExpPow bs) (b.a211ExpPow bs)
  | .neg a => .neg (a.a211ExpPow bs)
  | .inv a => .inv (a.a211ExpPow bs)
  | .exp a =>
    match a211Mult bs a with
    | some (b, k) =>
      -- (a282) not a power over 10000 (`PE.powMax282`)
      if k.natAbs > 10000 then .exp (a.a211ExpPow bs)
      else if 2 ≤ k then PE.npow (.exp b) k.toNat
      else if k ≤ -1 then .inv (PE.npow (.exp b) (-k).toNat)
      else .exp (a.a211ExpPow bs)
    | none => .exp (a.a211ExpPow bs)
  | .log a => .log (a.a211ExpPow bs)
  | .root n a => .root n (a.a211ExpPow bs)
  | .sin a => .sin (a.a211ExpPow bs)
  | .cos a => .cos (a.a211ExpPow bs)
  | .atan a => .atan (a.a211ExpPow bs)

/-- (a211) The reading of the input: `a178ReadQ`, then `PE.a211ExpPow` (guarded at sample
points; the guard is not the justification). -/
def a211Read (p : PE) : PE :=
  let q₀ := (a178ReadQ p).getD p
  let q := q₀.a211ExpPow q₀.expArgsAll
  if q == q₀ then q₀ else if peGuard q₀ q then q else q₀

/-- (a211) The size gate of `a211ExactText` (time only): at most 12 distinct nodes and 1500
constructors in the read expression. -/
def a211Gate (ue : Uni.UE) : Bool :=
  decide (ue.nodes.eraseDups.length ≤ 12) && decide (Uni.RTX.uSize ue ≤ 1500)

/-- (a211) **An exact derivative of a product of factors of the integrand, plus logarithmic
terms** (survey194 o036, o040, w262): `Uni.EP211.epDecide` on the read expression
(`Uni.EP211.epDecideL_ok`), the first eight proposals; *elementary* only. -/
def a211ExactText (p : PE) : Option (List String) := do
  let q := a211Read p
  let ue ← if q.trigArgsAll.isEmpty then q.toUE else q.trigNestUE
  if !a211Gate ue then none
  let cs := Uni.EP211.cands ue
  -- (a225) `Uni.EP211.epFirst`: this loop over the proposals, `epDecideL [c]` for each (its
  -- definition), compiled with the contexts shared by the proposals computed once
  -- (`Uni.EP211.epFirst_eq_epFirstF`, `Mixed/RadTransShare225.lean`)
  let ((F, R, Ls), b) ← Uni.EP211.epFirst (cs.take 8) ue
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
    "[certified decision: the value of Uni.EP211.epDecideL on the read expression and the " ++
      "proposal (Uni.EP211.epDecideL_ok, for every proposal): the proposal F = " ++
      (ueToPE F).str ++ lsS ++ rS ++
      " (Uni.EP211.cands, untrusted: the products of at most four factors of the " ++
      "integrand, its nodes and the sums that are factors of its terms, whose derivative is " ++
      "proportional to a part of the integrand at three points modulo a prime) checked: " ++
      "e - L - R = q F' in normal forms reduced by the relations of the radicals, the " ++
      "polynomials inverted known nonzero by elimination, L the logarithmic terms, R terms " ++
      "of ldDecide (rtCheckE_hei, rtDecidePR_ok, also after the normalization of a radical " ++
      "of a rational radicand, RNG.rnRun_ok): elementary only]"] ++
    (if q == p then [] else [a183GermLine p q]))

/-- (a211) The reference decision of a part: `refText` on its printed form when that parses
back to the part, else `refTextE` on the part. -/
def a211RefPart (q : PE) (search cert : Bool) : List String :=
  match parse q.str with
  | .ok q' => if q' == q then refText q.str search cert else refTextE (.ok q) search cert
  | .error _ => refTextE (.ok q) search cert

/-- (a211) **`a211ExactText`, else the sum part by part** (survey194 o046: the exact
derivative of o040 plus `exp(x)*log(x)`): the parts without common nodes (`termwiseRef`), else
the sum with one term removed (`a183SplitText`), each part decided by `a211ExactText`, else by
the reference function. `none` on a parse error or without a decision. -/
def a211Text (s : String) (search cert : Bool) : Option (List String) :=
  match parse s with
  | .ok p =>
    let dec : PE → List String := fun (q : PE) ↦
      match a211ExactText q with
      | some r => r
      | none => a211RefPart q search cert
    ((a211ExactText p).orElse fun _ ↦ termwiseRef dec p).orElse fun _ ↦ a183SplitText p dec
  | .error _ => none

end RTB.CLI
