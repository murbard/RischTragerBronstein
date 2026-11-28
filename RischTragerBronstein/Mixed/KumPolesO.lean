import RischTragerBronstein.Mixed.KumPoles
import RischTragerBronstein.Algebraic.SupFrontOracleFirst

/-!
# The cyclotomic front ends on the expression tree, torsion oracle first

`kumSupPtsO`, `kumSupMobO`: as `kumSupPts`, `kumSupMob` (`Mixed/KumPoles.lean`), with
`Sup.supPtsFrontO`, `Sup.supMobFrontO`. Same specifications.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup NFC

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- Poles at points with coordinates in the number field, any `n`; the torsion oracle first. -/
def kumSupPtsO (M p : CPoly ℚ) (n : ℕ) (e : EE) (B : ℕ) : Option Bool :=
  (kumData n p e).bind fun AD ↦ supPtsFrontO M p n AD.1 AD.2 B

/-- The same after a Möbius change of variable at `e₀`. -/
def kumSupMobO (M e₀ p : CPoly ℚ) (n : ℕ) (e : EE) (B : ℕ) : Option Bool :=
  (kumData n p e).bind fun AD ↦ supMobFrontO M e₀ p n AD.1 AD.2 B

theorem kumSupPtsO_spec (M p : CPoly ℚ) (n : ℕ) (e : EE) (B : ℕ) (ans : Bool)
    (h : kumSupPtsO M p n e B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  have hM : Irreducible (toPoly M) := by unfold supPtsFrontO at hf; exact irred_of_dite hf
  exact kum_transfer n p e A D hd M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supPtsFrontO_specI hC x y hx M p n hy hg A D B (@ι0) ans hf) T hn hgen

theorem kumSupMobO_spec (M e₀ p : CPoly ℚ) (n : ℕ) (e : EE) (B : ℕ) (ans : Bool)
    (h : kumSupMobO M e₀ p n e B = some ans)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hn : T.n = 0)
    (hgen : ∀ z : L, z ∈ T.F 0) :
    ans = true ↔ HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  have hM : Irreducible (toPoly M) := by unfold supMobFrontO at hf; exact irred_of_dite hf
  exact kum_transfer n p e A D hd M hM ans
    (fun Kc E _ _ _ _ _ _ _ _ hC x y hx hy hg ι0 ↦
      supMobFrontO_specI hC x y hx M e₀ p n hy hg A D B (@ι0) ans hf) T hn hgen

end Curves.MT.Front
