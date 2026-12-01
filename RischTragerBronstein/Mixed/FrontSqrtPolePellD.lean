import RischTragerBronstein.Mixed.FrontSqrtPoleNC
import RischTragerBronstein.Mixed.KXPellDDecide

/-!
# Square-root expressions with poles: the Manin certificate with `diff` steps

`frontSqrtPellD`: the pole front end `frontSqrtPEWith` with `kxDecidePellD` below an exponential:
*not elementary* in the Mordell–Weil exception for a radicand of any odd degree and any number of
poles when the Manin certificate with `diff` steps passes. It has no search bound; it is meant
to be run once, after `frontSqrtPPell` did not answer. `frontSqrtPellD_sound`.
-/

open Polynomial Differential IntermediateField

namespace Curves.MT.Front

open CPoly Sup Curves.LT

universe u

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- Compile pole expressions and use `kxDecidePellD` below an exponential. -/
def frontSqrtPellDE (E a e1 : EE) (cs : List EE) : Option Bool :=
  frontSqrtPEWith [c0, [1]]
    (fun K lv m g A B kt l cq ↦ kxDecidePellD [c0, [1]] K lv m g A B kt l cq)
    E a e1 cs [] 0 (fun _ ↦ 2)

/-- Automatically build the tower and look for a Manin certificate for `e1 * √a`. -/
def frontSqrtPellD (a e1 : EE) (cs : List EE) : Option Bool :=
  frontSqrtPellDE c0 (spE a e1 cs) a e1 cs

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- Every answer has the requested expression semantics. -/
theorem frontSqrtPellDE_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (E a e1 : EE) (cs : List EE) (b : Bool)
    (hb : frontSqrtPellDE c0 E a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T E.nodesOf e1 * θ) ↔ b = true := by
  apply frontSqrtPEWith_sound _ hmon hdeg E a e1 cs _ _ _ b hb T hn θ hθ hgen
  intro m hn hc g hk A hsq hp hcop θ hθ hgen B kt l cq b hb
  exact T.kxDecidePellD_correct hmon hdeg m hn hc hk A hsq hp hcop θ hθ hgen B kt l cq b hb

/-- The tower-building front end is sound. -/
theorem frontSqrtPellD_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (cs : List EE) (b : Bool)
    (hb : frontSqrtPellD c0 a e1 cs = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (spE a e1 cs).nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T (spE a e1 cs).nodesOf e1 * θ) ↔ b = true :=
  frontSqrtPellDE_sound c0 hmon hdeg _ a e1 cs b hb T hn θ hθ hgen

end Curves.MT.Front
