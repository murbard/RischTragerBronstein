import RischTragerBronstein.Algebraic.SupDecideAll
import RischTragerBronstein.Algebraic.SupTorsRedO

/-!
# The exactness test of the superelliptic logarithmic part, a proposed solution checked first (a175)

`exactTest` (`Algebraic/SupBivar.lean`) solves `M · (f v′) ≡ T (mod yⁿ − f)` for `v` in the span of
a monomial basis by `CPoly.linSolve`, an exact elimination over the field; over a number field
`ℚ[θ]/(M)` of degree 6 with 150–200 columns that elimination does not finish
(`(5x² + 3x + 2)/((1 − x³)^{1/3}(x² − x + 1))`).

Here the proposer `ker` of the torsion tests (untrusted: `KerNF.kerNF`, a multimodular relation
among columns) is asked for a relation among the non-zero columns followed by the right-hand side;
a relation with a non-zero coefficient on the right-hand side is a solution, checked over the
field (`solOK`: `∑ cᵢ colᵢ = w`):

* `solOK`, **`linSolve_isSome_of_solOK`**: a checked solution makes `linSolve` succeed
  (`linSolve_complete_map`);
* `solPropose ker` (untrusted);
* `exactTestK ker`, **`exactTestK_eq`**: `exactTestK ker f n hn Mm T basis =
  (exactTest f n hn Mm T basis).isSome`;
* `exactSolK ker`: the solution itself, for the display of an antiderivative (`ptsShowCore`).
-/

open Polynomial CPoly

namespace Sup

section Sol

variable {F : Type*} [Field F] [DecidableEq F]

/-- A proposed solution, checked: `∑ cᵢ colᵢ = w`. -/
def solOK (cols : List (CPoly F)) (w : CPoly F) (cs : List F) : Bool :=
  cs.length == cols.length && isZero (CPoly.sub (lcombK cs cols) w)

/-- **A checked solution makes `linSolve` succeed.** -/
theorem linSolve_isSome_of_solOK (cols : List (CPoly F)) (w : CPoly F) (cs : List F)
    (h : solOK cols w cs = true) : (CPoly.linSolve cols w).isSome = true := by
  simp only [solOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hl, h0⟩ := h
  refine Option.isSome_iff_ne_none.mpr
    (CPoly.linSolve_complete_map (RingHom.id F) cols w cs hl ?_)
  have e : lcombS (RingHom.id F) cs cols = lcomb cs cols := by simp [lcombS, lcomb]
  have h1 := (isZero_iff _).mp h0
  rw [toPoly_sub, toPoly_lcombK, sub_eq_zero] at h1
  rw [e, h1, Polynomial.map_id]

/-- Coefficients for all the columns from coefficients for the non-zero ones (`0` on a zero
column). -/
def spreadZ : List (CPoly F) → List F → List F
  | [], _ => []
  | v :: vs, cs =>
    if isZero v then 0 :: spreadZ vs cs
    else match cs with
      | c :: cs' => c :: spreadZ vs cs'
      | [] => 0 :: spreadZ vs []

/-- **A proposed solution of `∑ cᵢ colᵢ = w`** (untrusted) from a proposer of relations: a
relation among the non-zero columns followed by `w`, with a non-zero coefficient on `w`. -/
def solPropose (ker : List (CPoly F) → Option (List F)) (cols : List (CPoly F)) (w : CPoly F) :
    Option (List F) :=
  let nz := cols.filter fun v ↦ !isZero v
  match ker (nz ++ [w]) with
  | none => none
  | some cs =>
    let cw := cs.getD nz.length 0
    if cw = 0 then none
    else
      let iw := -cw⁻¹
      some (spreadZ cols ((cs.take nz.length).map fun c ↦ c * iw))

/-- **The exactness test with a proposed solution checked first** (else `exactTest`'s
elimination). -/
def exactTestK (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ) (hn : 0 < n)
    (Mm T : BPoly F) (basis : List (ℕ × ℕ)) : Bool :=
  let cols0 := exactCols f n hn Mm basis
  let T' := reduceB f n hn T
  let D := exactD cols0 T'
  let cols := cols0.map (encB D)
  let w := encB D T'
  match solPropose ker cols w with
  | some cs => if solOK cols w cs then true else (CPoly.linSolve cols w).isSome
  | none => (CPoly.linSolve cols w).isSome

/-- **`exactTestK` is the success of `exactTest`.** -/
theorem exactTestK_eq (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ)
    (hn : 0 < n) (Mm T : BPoly F) (basis : List (ℕ × ℕ)) :
    exactTestK ker f n hn Mm T basis = (exactTest f n hn Mm T basis).isSome := by
  unfold exactTestK exactTest
  dsimp only
  split
  · split_ifs with h
    · exact (linSolve_isSome_of_solOK _ _ _ h).symm
    · rfl
  · rfl

/-- The solution of the exactness test for a display: the checked proposal, else `exactTest`. -/
def exactSolK (ker : List (CPoly F) → Option (List F)) (f : CPoly F) (n : ℕ) (hn : 0 < n)
    (Mm T : BPoly F) (basis : List (ℕ × ℕ)) : Option (List F) :=
  let cols0 := exactCols f n hn Mm basis
  let T' := reduceB f n hn T
  let D := exactD cols0 T'
  let cols := cols0.map (encB D)
  let w := encB D T'
  match solPropose ker cols w with
  | some cs => if solOK cols w cs then some cs else CPoly.linSolve cols w
  | none => CPoly.linSolve cols w

end Sol

end Sup
