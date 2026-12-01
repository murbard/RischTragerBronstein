import RischTragerBronstein.Mixed.FrontSqrtPoleNC
import RischTragerBronstein.Mixed.KXPellDecide

/-!
# Square-root expressions with poles: the cubic solver and the algebraic Manin certificate

`frontSqrtPPell`: `frontSqrtPAuto` (`FrontSqrtPoleNC.lean`) with `kxDecidePell` in place of
`kxDecideNC` below an exponential: the same answers, and *not elementary* in the Mordell–Weil
exception for a radicand of any odd degree with one pole when the algebraic Manin certificate
passes. `frontSqrtPPell_sound`.
-/

open Polynomial Differential IntermediateField

namespace Curves.MT.Front

open CPoly Sup Curves.LT

universe u

variable (c0 : CPoly ℚ) [Fact (Irreducible (toPoly (fKc [c0, [1]])))]

/-- Compile pole expressions and use `kxDecidePell` below an exponential. -/
def frontSqrtPPellNE (E a e1 : EE) (cs : List EE) (ps : List ℕ) (bound : ℕ)
    (rs : ℕ → ℕ) (nmax kmax : ℕ) : Option Bool :=
  frontSqrtPEWith [c0, [1]]
    (fun K lv m g A B kt l cq ↦ kxDecidePell c0 K lv m g A B kt l cq ps bound rs nmax kmax)
    E a e1 cs ps bound rs

/-- One attempt, decoding both residue data and all three search bounds. -/
def frontSqrtPPellStage (E a e1 : EE) (cs : List EE) (i : ℕ) : Option Bool :=
  let r := Nat.unpair i
  let p := Nat.unpair r.2
  let q := Nat.unpair p.2
  frontSqrtPPellNE c0 E a e1 cs (primesBelow p.1) p.1 (natSeq r.1) q.1 q.2

/-- The pole expression front end with automatic residue data and one search bound. -/
def frontSqrtPPellE (E a e1 : EE) (cs : List EE) (N : ℕ) : Option Bool :=
  prefixSearch (frontSqrtPPellStage c0 E a e1 cs) N

/-- Automatically build the tower and search for the integral of `e1 * √a`. -/
def frontSqrtPPell (a e1 : EE) (cs : List EE) (N : ℕ) : Option Bool :=
  frontSqrtPPellE c0 (spE a e1 cs) a e1 cs N

/-- An answer is preserved at every larger search bound. -/
theorem frontSqrtPPell_mono (a e1 : EE) (cs : List EE) {N M : ℕ} {b : Bool}
    (hNM : N ≤ M) (h : frontSqrtPPell c0 a e1 cs N = some b) :
    frontSqrtPPell c0 a e1 cs M = some b :=
  prefixSearch_mono hNM h

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- Replacing the exponential backend preserves the parser's semantics. -/
theorem frontSqrtPPellNE_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (E a e1 : EE) (cs : List EE)
    (ps : List ℕ) (bound : ℕ) (rs : ℕ → ℕ) (nmax kmax : ℕ) (b : Bool)
    (hb : frontSqrtPPellNE c0 E a e1 cs ps bound rs nmax kmax = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T E.nodesOf e1 * θ) ↔ b = true := by
  apply frontSqrtPEWith_sound _ hmon hdeg E a e1 cs ps bound rs b hb T hn θ hθ hgen
  intro m hn hc g hk A hsq hp hcop θ hθ hgen B kt l cq b hb
  exact T.kxDecidePell_correct c0 hmon hdeg m hn hc hk A hsq hp hcop θ hθ hgen B kt l cq
    ps bound rs nmax kmax b hb

/-- Every answer of the automatic search has the requested expression semantics. -/
theorem frontSqrtPPellE_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (E a e1 : EE) (cs : List EE)
    (N : ℕ) (b : Bool) (hb : frontSqrtPPellE c0 E a e1 cs N = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] E) Cc L) (hn : T.n = E.nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T E.nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F E.nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T E.nodesOf e1 * θ) ↔ b = true := by
  obtain ⟨i, -, hi⟩ := prefixSearch_sound hb
  exact frontSqrtPPellNE_sound c0 hmon hdeg E a e1 cs _ _ _ _ _ b hi T hn θ hθ hgen

/-- The tower-building automatic front end is sound, without an `MKT` hypothesis. -/
theorem frontSqrtPPell_sound (hmon : (toB [c0, [1]]).Monic)
    (hdeg : (toB [c0, [1]]).natDegree = cvN [c0, [1]]) (a e1 : EE) (cs : List EE)
    (N : ℕ) (b : Bool) (hb : frontSqrtPPell c0 a e1 cs N = some b)
    (T : MTower [c0, [1]] (ksOf [c0, [1]] (spE a e1 cs)) Cc L)
    (hn : T.n = (spE a e1 cs).nodesOf.length) (θ : L)
    (hθ : θ ^ 2 = evE [c0, [1]] T (spE a e1 cs).nodesOf a)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (spE a e1 cs).nodesOf.length) {θ}) :
    HasElementaryIntegral (evE [c0, [1]] T (spE a e1 cs).nodesOf e1 * θ) ↔ b = true :=
  frontSqrtPPellE_sound c0 hmon hdeg _ a e1 cs N b hb T hn θ hθ hgen

end Curves.MT.Front
