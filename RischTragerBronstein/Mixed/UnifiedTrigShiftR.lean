import RischTragerBronstein.Mixed.UnifiedTrigShift
import RischTragerBronstein.Mixed.UnifiedTrigN

/-!
# Polynomial arguments that differ by rational constants, read as `k β + n η`

For an expression of `UTN` (the sines and cosines of the multiples of several arguments
`b₀, …`) whose arguments are polynomials `bⱼ = kⱼ β + nⱼ η` — `β` a polynomial without constant
term, `kⱼ ≠ 0`, `nⱼ` integers, `η` the rational greatest common divisor of the constant terms,
not all zero —, `usOfN` gives the expression of `US`: `sin(m bⱼ) = sin(m kⱼ β + m nⱼ η)`, with
`sin(−u) = −sin u`, `cos(−u) = cos u` for `kⱼ < 0`. `tDecideSN` decides it by `tDecideS`
(`tDecideSN_spec`). The reading is computed by the library from the arguments.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- The rational greatest common divisor of two rational numbers. -/
def qgcdS (a b : ℚ) : ℚ := (Int.gcd a.num b.num : ℚ) / (Nat.lcm a.den b.den : ℚ)

/-- The rational greatest common divisor of the nonzero members of a list (`0` if none). -/
def qgcdList (cs : List ℚ) : ℚ :=
  cs.foldl (fun g c ↦ if c = 0 then g else if g = 0 then |c| else qgcdS g c) 0

/-- `k` with `p = k b`. -/
def polyRatioS (b p : CPoly ℚ) : Option ℚ :=
  let k := CPoly.lead (trim p) / CPoly.lead (trim b)
  if trim (CPoly.sub p (CPoly.smul k b)) = [] then some k else none

/-- The expression of a polynomial (Horner). -/
def ueOfPoly : CPoly ℚ → UE
  | [] => .cst 0
  | c :: p => .add (.cst c) (.mul .x (ueOfPoly p))

/-- **The reading of the arguments**: `β`, `η` and the pairs `(kⱼ, nⱼ)` with
`bⱼ = kⱼ β + nⱼ η`. -/
def shiftRead (bs : List UE) : Option (CPoly ℚ × ℚ × List (ℤ × ℤ)) := do
  let ps ← bs.mapM polyOf
  let ps := ps.map trim
  let cs := ps.map fun p ↦ p.getD 0 0
  let qs := ps.map fun p ↦ trim (0 :: p.drop 1)
  if qs.any (fun q ↦ decide (q.length < 2)) then none
  let η := qgcdList cs
  if η = 0 then none
  let b0 ← qs.head?
  let rs ← qs.mapM (polyRatioS b0)
  let d : ℕ := rs.foldl (fun m r ↦ Nat.lcm m r.den) 1
  let ks : List ℤ := rs.map fun r ↦ (r * (d : ℚ)).num
  let ns : List ℚ := cs.map fun c ↦ c / η
  if ns.any (fun n ↦ decide (n.den ≠ 1)) then none
  if ks.any (fun k ↦ decide (k = 0)) then none
  pure (CPoly.smul ((1 : ℚ) / d) b0, η, ks.zip (ns.map Rat.num))

/-- **The expression of `US`** of an expression of `UTN`, the arguments being `kⱼ β + nⱼ η`. -/
def usOfN (ks : List (ℤ × ℤ)) : UTN → Option US
  | .u e => some (.u e)
  | .add a c => do pure (.add (← usOfN ks a) (← usOfN ks c))
  | .mul a c => do pure (.mul (← usOfN ks a) (← usOfN ks c))
  | .neg a => do pure (.neg (← usOfN ks a))
  | .inv a => do pure (.inv (← usOfN ks a))
  | .sinK j m => do
    let (k, n) ← ks[j]?
    if m = 0 then none
    else if 0 < k then pure (.sinK (m * k.toNat) (m * n))
    else pure (.neg (.sinK (m * (-k).toNat) (-(m * n))))
  | .cosK j m => do
    let (k, n) ← ks[j]?
    if m = 0 then none
    else if 0 < k then pure (.cosK (m * k.toNat) (m * n))
    else pure (.cosK (m * (-k).toNat) (-(m * n)))

/-- **The decision** of an expression of `UTN` whose arguments differ by rational constants:
the reading `β`, `η`, the expression of `US`, the answer of `tDecideS`. -/
def tDecideSN (bs : List UE) (e : UTN) : Option (CPoly ℚ × ℚ × US × Bool) := do
  let (β, η, ks) ← shiftRead bs
  let u ← usOfN ks e
  let a ← tDecideS (ueOfPoly β) η u
  pure (β, η, u, a)

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`tDecideSN` is correct**: the answer is the decision for the value of the expression of
`US` that it returns, with `b = β`, in every differential field with `S′ = b′C`, `C′ = −b′S`,
`S² + C² = 1` and constants `P`, `Q` (`cos η`, `sin η`), `P² + Q² = 1`, `P` transcendental over
`ℚ` (Lindemann–Weierstrass for `η ≠ 0` rational). -/
theorem tDecideSN_spec (bs : List UE) (e : UTN) (β : CPoly ℚ) (η : ℚ) (u : US) (ans : Bool)
    (h : tDecideSN bs e = some (β, η, u, ans)) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C P Q : E) (hx : x′ = 1)
    (hR : Realizes x ρ (u.shadow (ueOfPoly β)))
    (hS : S′ = (UE.val x ρ (ueOfPoly β))′ * C) (hCd : C′ = -((UE.val x ρ (ueOfPoly β))′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hP' : P′ = 0) (hQ' : Q′ = 0) (hPQ : P ^ 2 + Q ^ 2 = 1)
    (hPt : Transcendental ℚ P)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪
      ρ '' {s | s ∈ (u.shadow (ueOfPoly β)).nodes})) :
    ans = true ↔ HasElementaryIntegral (u.val x ρ S C P Q) := by
  unfold tDecideSN at h
  obtain ⟨⟨β', η', ks⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u', -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact tDecideS_spec _ _ _ _ ha hC x ρ S C P Q hx hR hS hCd hSC hP' hQ' hPQ hPt hG

end Uni
