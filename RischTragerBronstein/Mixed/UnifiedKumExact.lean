import RischTragerBronstein.Mixed.KumSearch
import RischTragerBronstein.Mixed.KumRootSum
import RischTragerBronstein.Mixed.Unified
import RischTragerBronstein.Computable.Rational

/-!
# Exact derivatives on a radical curve: an antiderivative candidate computed by the library

On `yⁿ = p(x)` an expression `e` rational in `x`, `y` has a canonical form `∑ⱼ Rⱼ(x) yʲ`
(`KS.PE.canon`). When `∫ e` has no logarithmic part outside `R₀`, an antiderivative is
`v = V₀ + ∑_{j ≥ 1} fⱼ(x) yʲ` with `fⱼ′ + (j/n)(p′/p) fⱼ = Rⱼ` and `V₀ + ∑ log` an integral of
the rational function `R₀`. `KX.exactCand` proposes such a candidate: `fⱼ = Aⱼ/Bⱼ` with
`Bⱼ = gcd(Qⱼ, Qⱼ′)` (`Rⱼ = Pⱼ/Qⱼ`) and the coefficients of `Aⱼ` found by linear algebra over
`ℚ` (degree bounded by the degrees of the equation), the rational part by `integrateRational`.

Nothing is trusted about the candidate: `antiRN` runs it as the certificate `KumCert.antiR`
through `certRN` (the check `antiCheckR`: the symbolic derivative minus `e` is zero in the
function field), so `antiRN` is sound (`rawSoundN_antiRN`) and every reduction `Prep` of the
unified expressions carries it to the expression itself (`Prep.run_spec`):
`Uni.uDecideKA`, `Uni.uDecideKA_spec`. It answers *elementary* only, and quickly where the total
decision on the curve has to compute in large number fields: `∛(2x+3)/(3∛x²) + 2∛x/(3∛(2x+3)²)`
(`u = ∛x`, the curve `y³ = 2u³ + 3` of genus one, the antiderivative `u y`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

namespace KX

/-- Gauss–Jordan elimination over `ℚ` on the rows `[a₀, …, aₙ₋₁, b]`: pivots and other rows. -/
def gauss (n : ℕ) : ℕ → List (List ℚ) → List (ℕ × List ℚ) →
    List (ℕ × List ℚ) × List (List ℚ)
  | 0, rows, piv => (piv, rows)
  | k + 1, rows, piv =>
    let j := n - (k + 1)
    match rows.find? (fun r ↦ r.getD j 0 != 0) with
    | none => gauss n k rows piv
    | some pr =>
      let p := pr.map (· / pr.getD j 0)
      let red : List ℚ → List ℚ := fun r ↦ List.zipWith (fun a b ↦ a - r.getD j 0 * b) r p
      gauss n k ((rows.erase pr).map red) ((piv.map fun c ↦ (c.1, red c.2)) ++ [(j, p)])

/-- A solution of the linear system (`n` unknowns), if any. -/
def solveLin (n : ℕ) (rows : List (List ℚ)) : Option (List ℚ) :=
  let g := gauss n n rows []
  if g.2.all (fun r ↦ r.getD n 0 == 0) then
    some ((List.range n).map fun j ↦
      match g.1.find? (fun c ↦ c.1 == j) with
      | some c => c.2.getD n 0
      | none => 0)
  else none

/-- The degree of a trimmed polynomial (`0` for the zero polynomial). -/
def degT (p : CPoly ℚ) : ℕ := (trim p).length - 1

/-- `xⁱ`. -/
def monoX (i : ℕ) : CPoly ℚ := List.replicate i 0 ++ [1]

/-- **A rational solution of `f′ + (j/n)(p′/p) f = P/Q − k G/p`**: `f = A/B`,
`B = gcd(Q, Q′)`, `A` of bounded degree and the constant `k` (when a polynomial `G` is given) by
linear algebra. Untrusted (the candidate is checked afterwards). -/
def solveDEk (n j : ℕ) (sp : CPoly ℚ) (R : KS.RF) (G : Option (CPoly ℚ)) :
    Option (KS.RF × ℚ) := do
  if R.isZ then return (KS.RF.zero, 0)
  let P := trim R.num
  let Q := trim R.den
  let B0 := KS.qgcd Q (CPoly.deriv Q)
  let B : CPoly ℚ := if (trim B0).isEmpty then [1] else trim B0
  -- `T = n p B² P / Q`, a polynomial
  let num := trim (CPoly.smul (n : ℚ) (CPoly.mul sp (CPoly.mul (CPoly.mul B B) P)))
  let qr := divMod num Q
  if !(trim qr.2).isEmpty then none
  let T := trim qr.1
  let sp' := CPoly.deriv sp
  let B' := CPoly.deriv B
  let L : CPoly ℚ → CPoly ℚ := fun A ↦
    trim (CPoly.add (CPoly.smul (n : ℚ) (CPoly.mul sp
        (CPoly.sub (CPoly.mul (CPoly.deriv A) B) (CPoly.mul A B'))))
      (CPoly.smul (j : ℚ) (CPoly.mul A (CPoly.mul B sp'))))
  let d1 : ℕ := degT T + 1 - (degT B + degT sp)
  let N : ℕ := max d1 (degT B) + 1
  if 40 < N then none
  -- the column of `k`: `n B² G`
  let extra : List (CPoly ℚ) := match G with
    | some g => [trim (CPoly.smul (n : ℚ) (CPoly.mul (CPoly.mul B B) g))]
    | none => []
  let cols : List (CPoly ℚ) := (List.range (N + 1)).map (fun i ↦ L (monoX i)) ++ extra
  let m : ℕ := (cols.map List.length).foldl max T.length
  let rows : List (List ℚ) := (List.range m).map fun k ↦
    (cols.map fun c ↦ c.getD k 0) ++ [T.getD k 0]
  let sol ← solveLin cols.length rows
  let A := trim (sol.take (N + 1))
  pure (KS.RF.mk' A B, (sol.drop (N + 1)).headD 0)

/-- `solveDEk` without the logarithmic column. -/
def solveDE (n j : ℕ) (sp : CPoly ℚ) (R : KS.RF) : Option KS.RF :=
  (solveDEk n j sp R none).map (·.1)

/-- **`p = γ (Q² + α/γ)`**: the monic polynomial `Q` of half the degree with `p/γ − Q²`
constant (`γ` the leading coefficient), and `α = p − γ Q²`; `none` for an odd degree. -/
def sqrtPart (p : CPoly ℚ) : Option (CPoly ℚ × ℚ × ℚ) := do
  let p := trim p
  let d := p.length - 1
  if d = 0 ∨ d % 2 = 1 then none
  let m := d / 2
  let γ := p.getLastD 1
  let q := CPoly.smul γ⁻¹ p
  let Q := (List.range m).foldl (fun (Q : CPoly ℚ) i ↦
    let j := m - 1 - i
    let r := trim (CPoly.sub q (CPoly.mul Q Q))
    CPoly.add Q (CPoly.smul (r.getD (m + j) 0 / 2) (monoX j))) (monoX m)
  let rest := trim (CPoly.sub p (CPoly.smul γ (CPoly.mul Q Q)))
  if 1 < rest.length then none
  let α := rest.headD 0
  if α = 0 then none
  pure (trim Q, α, γ)

/-- **An antiderivative candidate for a rational function** `num/den` of `x` (the rational and
polynomial parts, the logarithmic part as a sum over the roots of its denominator). -/
def ratCandL (num den : CPoly ℚ) : KAntiR :=
  let I0 := CPoly.integrateRational num den
  let g := KS.qgcd I0.r I0.s
  let g2 := KS.qgcd I0.gn I0.gd
  let r := trim (KS.qdiv I0.r g)
  let s := trim (KS.qdiv I0.s g)
  let v := EE.add (EE.mul (polyE (trim (KS.qdiv I0.gn g2)))
    (EE.inv (polyE (trim (KS.qdiv I0.gd g2))))) (polyE I0.Q)
  ⟨v, [], if CPoly.isZero r then [] else [(r, s, EE.x)]⟩

/-- **The candidate** on `yⁿ = p` for the expression `t`: `R₀` integrated as a rational
function, `fⱼ yʲ` for the other components (`solveDE`). Untrusted. -/
def exactCand (n : ℕ) (sp : CPoly ℚ) (t : EE) : Option KAntiR := do
  if n < 2 then none
  let v ← KS.PE.canon n sp (KS.eeToPE n sp t)
  -- the components `j ≥ 1` must not all vanish (otherwise `t` is rational: other routes)
  if (v.drop 1).all KS.RF.isZ then none
  let R0 := KS.rvGet v 0
  let c0 : KAntiR := if R0.isZ then ⟨EE.cst 0, [], []⟩ else ratCandL R0.num R0.den
  match ((List.range n).drop 1).mapM fun j ↦ solveDE n j sp (KS.rvGet v j) with
  | some fs => pure ⟨EE.add c0.v (KS.rvToEE (KS.RF.zero :: fs)), c0.logs, c0.rs⟩
  | none =>
    -- a square root `y² = p = α + γ Q²`: `k Q′/y` is the derivative of `k asin`-type
    -- `∑_{1 − γ a² = 0} k/(−2γ a) log(Q/y − a)` (`U = Q/y`, `U′ = α Q′/y³`, `1 − γ U² = α/p`)
    if n ≠ 2 then none
    let (Q, _, γ) ← sqrtPart sp
    let (f, k) ← solveDEk 2 1 sp (KS.rvGet v 1) (some (CPoly.deriv Q))
    if k = 0 then none
    pure ⟨EE.add c0.v (KS.rvToEE [KS.RF.zero, f]), c0.logs,
      c0.rs ++ [([k], [1, 0, -γ], EE.mul (polyE Q) (EE.inv EE.y))]⟩

end KX

/-- **The decision by the library's candidate**: `KX.exactCand` run as the certificate
`KumCert.antiR` (answers *elementary* only). -/
def antiRN (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  (KX.exactCand n p t).bind fun A ↦ certRN (.antiR A) n p t

universe u

/-- **`antiRN` is sound**: an answer is the decision in every realization of the curve. -/
theorem rawSoundN_antiRN : RawSoundN.{u} antiRN := by
  intro n p t d h
  unfold antiRN at h
  obtain ⟨A, -, hA⟩ := Option.bind_eq_some_iff.mp h
  exact rawSoundN_cert (.antiR A) n p t d hA

end Curves.MT.Front

namespace Uni

open UE

open Curves.MT.Front

/-- **An exact derivative on the curve of the expression** (the reduction `Prep` that `uAuto`
reads from the expression: one radical of a polynomial or of a rational function, two radicals one
of which is of a linear polynomial, …), the antiderivative candidate computed by the library and
checked (`antiRN`). Answers *elementary* only. -/
def uDecideKA (e : UE) : Option Bool :=
  match uAuto e with
  | some (.single pk _) => pk.run antiRN e
  | _ => none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uDecideKA` is correct**: its answer is the decision for the value of `e`, in every
differential field generated over its constants by `x` and the values of the nodes of `e`. -/
theorem uDecideKA_spec (e : UE) (ans : Bool) (h : uDecideKA e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideKA at h
  split at h
  · exact Prep.run_spec antiRN rawSoundN_antiRN _ e ans h hC hconst x ρ hx hR hG
  · cases h

end Uni
