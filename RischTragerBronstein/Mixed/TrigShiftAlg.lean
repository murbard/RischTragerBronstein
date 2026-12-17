import RischTragerBronstein.Mixed.UnifiedTrigShiftV

/-!
# Polynomial arguments that differ by algebraic constants (a142)

`sin(x + √2) cos x`, `tan(x + √3) tan x`, `sin(x + √2)/(2 + cos x)`: the arguments are
`bⱼ = qⱼ(x) + cⱼ` with `qⱼ ∈ ℚ[x]` without constant term and `cⱼ = aⱼ + bⱼ √d` (a pair of
rationals). When the `qⱼ` are rational multiples of one polynomial and the pairs `cⱼ` integer
multiples of one pair `h` (`shiftReadA`), `bⱼ = kⱼ β + nⱼ h` exactly as in
`Mixed/UnifiedTrigShiftR.lean`, and the decision of `tDecideS` (over `ℚ(i)(μ)`, `μ` standing for
`exp(i h)`) is the decision for the value of the expression in every differential field where
the sine and the cosine of `bⱼ` are given by the addition formulas from `S = sin β`,
`C = cos β` and constants `P = cos h`, `Q = sin h`, `P` transcendental over `ℚ`
(`tDecideSA_spec_val`). The constant `h` enters the decision only through `P` and `Q`: the
proof of `tDecideSN_spec_val` holds for any constant, and `cos h` is transcendental for every
algebraic `h ≠ 0` (Lindemann–Weierstrass: `e^{ih}` is transcendental), a hypothesis of the
theorem, not an axiom.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `r` with `c = r g` (pairs of rationals, `g ≠ 0`). -/
def pairRatio (g c : ℚ × ℚ) : Option ℚ :=
  let r := if g.1 ≠ 0 then c.1 / g.1 else c.2 / g.2
  if c.1 = r * g.1 ∧ c.2 = r * g.2 then some r else none

/-- **The reading of the arguments** `qⱼ(x) + cⱼ`: `β`, the constant `h` (a pair) and the pairs
`(kⱼ, nⱼ)` with `qⱼ = kⱼ β`, `cⱼ = nⱼ h`. -/
def shiftReadA (args : List (CPoly ℚ × ℚ × ℚ)) :
    Option (CPoly ℚ × (ℚ × ℚ) × List (ℤ × ℤ)) := do
  let qs := args.map fun a ↦ trim a.1
  if qs.any (fun q ↦ decide (q.length < 2) || decide (q.getD 0 0 ≠ 0)) then none
  let g0 ← (args.map (·.2)).find? (fun c ↦ decide (c ≠ (0, 0)))
  let rs ← args.mapM fun a ↦ pairRatio g0 a.2
  let η := qgcdList rs
  if η = 0 then none
  let b0 ← qs.head?
  let rk ← qs.mapM (polyRatioS b0)
  let d : ℕ := rk.foldl (fun m r ↦ Nat.lcm m r.den) 1
  let ks : List ℤ := rk.map fun r ↦ (r * (d : ℚ)).num
  let ns : List ℚ := rs.map fun c ↦ c / η
  if ns.any (fun n ↦ decide (n.den ≠ 1)) then none
  if ks.any (fun k ↦ decide (k = 0)) then none
  pure (CPoly.smul ((1 : ℚ) / d) b0, (η * g0.1, η * g0.2), ks.zip (ns.map Rat.num))

/-- **The decision** of an expression of `UTN` whose arguments differ by algebraic constants:
the reading, the expression of `US`, the answer of `tDecideS` (the node `μ` named `US.mu 1`). -/
def tDecideSA (args : List (CPoly ℚ × ℚ × ℚ)) (e : UTN) :
    Option (CPoly ℚ × (ℚ × ℚ) × US × Bool) := do
  let (β, h, ks) ← shiftReadA args
  let u ← usOfN ks e
  let a ← tDecideS (ueOfPoly β) 1 u
  pure (β, h, u, a)

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`tDecideSA` is correct for the parsed expression**: an answer of `tDecideSA args e` is the
decision for the value of `e : UTN` when the sine and the cosine of the argument `bⱼ` are those
of `kⱼ β + nⱼ h` (the reading `shiftReadA args`) by the addition formulas, from `S = sin β`,
`C = cos β` (`S′ = β′ C`, `C′ = −β′ S`, `S² + C² = 1`) and constants `P = cos h`, `Q = sin h`
(`P² + Q² = 1`), `P` transcendental over `ℚ` (Lindemann–Weierstrass for algebraic `h ≠ 0`). -/
theorem tDecideSA_spec_val (args : List (CPoly ℚ × ℚ × ℚ)) (e : UTN) (β : CPoly ℚ)
    (h : ℚ × ℚ) (u : US) (ans : Bool)
    (hd : tDecideSA args e = some (β, h, u, ans)) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C P Q : E) (hx : x′ = 1)
    (hR : Realizes x ρ (u.shadow (ueOfPoly β)))
    (hS : S′ = (UE.val x ρ (ueOfPoly β))′ * C) (hCd : C′ = -((UE.val x ρ (ueOfPoly β))′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hP' : P′ = 0) (hQ' : Q′ = 0) (hPQ : P ^ 2 + Q ^ 2 = 1)
    (hPt : Transcendental ℚ P)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪
      ρ '' {s | s ∈ (u.shadow (ueOfPoly β)).nodes}))
    (S' C' : ℕ → E)
    (hSC' : ∀ ks, shiftReadA args = some (β, h, ks) → ∀ j (k n : ℤ), ks[j]? = some (k, n) →
      (0 < k → (C' j, S' j) = US.rot S C P Q k.toNat n) ∧
      (¬ 0 < k → (C' j, -S' j) = US.rot S C P Q (-k).toNat (-n))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S' C') := by
  unfold tDecideSA at hd
  obtain ⟨⟨β', h', ks⟩, hks, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨u', hu', hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨a, ha, hd⟩ := Option.bind_eq_some_iff.mp hd
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hd
  rw [usOfN_val ks x ρ S C P Q hPQ S' C' (hSC' ks hks) e u' hu']
  exact tDecideS_spec _ _ _ _ ha hC x ρ S C P Q hx hR hS hCd hSC hP' hQ' hPQ hPt hG

end Spec

end Uni
