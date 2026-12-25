import RischTragerBronstein.Mixed.TrigMultiU240
import RischTragerBronstein.Mixed.UnifiedTrigN

/-!
# Sines and cosines of several arguments over a tower: the statement on `sin`, `cos` (a240)

`tDecideMulti bs pre fast N e = runTrigN (trigMultiU bs pre fast N) bs e`, the function that `rtb`
evaluates (`CLI/TrigMulti240.lean`), and its theorem in the form of the other trigonometric
deciders of several arguments (`runTrigN_spec`): in every differential field generated over its
constants by `x`, the sines `S j` and the cosines `C j` of the arguments `bⱼ`
(`Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`) and the other nodes, the answer is the
decision — `true`: elementary, `false`: not elementary. The reading through `exp(i bⱼ)` is
inside the theorem.
-/

open Differential IntermediateField

namespace Uni

namespace TM240

/-- The decision for an expression in the sines and the cosines of the multiples of the
arguments `bs`. -/
def tDecideMulti (bs : List UE) (pre : UE) (fast : Bool) (N : ℕ) (e : UTN) : Option Bool :=
  runTrigN (trigMultiU bs pre fast N) bs e

/-- **Sines and cosines of several arguments in the generators of a tower of exponentials and
logarithms: every answer of `tDecideMulti` is the decision.** -/
theorem tDecideMulti_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (bs : List UE) (pre : UE) (fast : Bool) (N : ℕ) (e : UTN) (ans : Bool)
    (h : tDecideMulti bs pre fast N e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : UE.Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigN_spec (trigMultiU bs pre fast N) (trigMultiU_ok bs pre fast N) bs e ans h hC x ρ S C hx
    hR hS hCd hSC hG

end TM240

end Uni
