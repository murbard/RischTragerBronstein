import RischTragerBronstein.CLI.Parse
import RischTragerBronstein.Mixed.MonoRad

/-!
# (a216) Products of radicals of different radicands, read as one radical

`√(x+1)·∛(x−1)/(x²+1)`, `x^{5/2}(7x²+5)/(3x²+2)^{7/4}`, `√x ∛(x+1) ⁶√(x+2)/(x(x+1))`: an integrand
whose nodes are radicals of rational functions with different radicands is read as an
expression of one radical `root(A, L)` (`Uni.monoRead`: a product `c · ∏ sᵏ`), when at least
two radicands are non-constant and the radicands are pairwise coprime. The reading is printed in a form that
the parser reads back to the same tree (checked), and the mode runs on it.
**`Uni.monoRead_spec`, `Uni.cycRead_spec`**: every correct decision of the reading is the
decision for the input (the field of the input is a finite extension of the field of the
reading). `none` when neither reading applies.
-/

namespace RTB.CLI

/-- A text of the tree that the parser reads back to the same tree (`none` for the constants
other than the natural numbers, and for the nodes other than roots). -/
def a216Str : Uni.UE → Option String
  | .x => some "x"
  | .cst q => if q.den = 1 ∧ 0 ≤ q.num then some (toString q.num) else none
  | .add a b => do pure s!"({← a216Str a})+({← a216Str b})"
  | .mul a b => do pure s!"({← a216Str a})*({← a216Str b})"
  | .neg a => do pure s!"-({← a216Str a})"
  | .inv a => do pure s!"({← a216Str a})^(-1)"
  | .root n a => if 2 ≤ n then do pure s!"root({← a216Str a}, {n})" else none
  | _ => none

/-- (a216) **The reading as one radical**, its text and the note. -/
def a216MonoPre (s : String) : Option (String × String) := do
  if 1 < (s.splitOn " where ").length then none
  let p ← (parse s).toOption
  -- (radicals of one radicand are read by `PE.mergeRootsAll`)
  if p.mergeRootsAll.isSome then none
  -- (at least two radicals of non-constant radicands, pairwise coprime: radicands with a
  -- common factor, `√(x²+1)/√(5x²+5)³`, are left to the routes of proportional radicands, and
  -- a radical of a constant beside one other radical to the routes of algebraic constants)
  let pols ← p.radicands.mapM fun (na : ℕ × PE) ↦
    na.2.rat?.map fun (nd : CPoly ℚ × CPoly ℚ) ↦ CPoly.trim (CPoly.mul nd.1 nd.2)
  let ncs := pols.filter fun (q : CPoly ℚ) ↦ 2 ≤ q.length
  if ncs.length < 2 then none
  if !(ncs.zipIdx.all fun (qi : CPoly ℚ × ℕ) ↦ (ncs.drop (qi.2 + 1)).all fun (r : CPoly ℚ) ↦
      (CPoly.gcd qi.1 r).length ≤ 1) then none
  let e ← p.toUE
  -- (only products: `Uni.cycRead` for sums is proved, but on the test suite it only slows down
  -- sums that the routes of two radicals decide)
  let (e', how) ← (Uni.monoRead e).map fun e' ↦ (e', "Uni.monoRead_spec")
  let s' ← a216Str e'
  let q ← (parse s').toOption
  let e'' ← q.toUE
  if e'' ≠ e' then none
  some (s', s!"read as one radical (a216): {s'}; the decision for this expression is the " ++
    s!"decision for the input ({how}: the field of the input is a finite extension of the " ++
    "field of the reading)")

end RTB.CLI
