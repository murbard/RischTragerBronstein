import RischTragerBronstein.Mixed.UnifiedNestPrim

/-!
# Arctangents over radicals of linear polynomials (a151)

`npChain` (a135, `UnifiedNestPrim`) reads `w = root(x, k)` for the roots of `x` and then decides
a tower of logarithms and arctangents (`npDecideN`). A root of `α x + β` (`atan(exp(√(x + 1)))`,
`atan(exp(√(2x + 1)))`, `log x · atan(∛(3x − 2))`) is first made a root of the variable by the
affine change `x = (w − β)/α` (`twShiftG`, a135's reading with the derivation rescaled):

* `npRootSh e`: the changes `(1/α, −β/α)` for the radicands `α x + β` (`α ≠ 0`, not `x`);
* `npChainS e`: `npChain` after the first of these changes that decides; **`npChainS_ok`**
  (`UOK`); `npGateS`: an arctangent, the nodes logarithms, arctangents, exponentials and roots of
  linear polynomials, at least one not of `x`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- **The affine changes** `x = s w + r` making a linear radicand `α x + β` the variable. -/
def npRootSh (e : UE) : List (ℚ × ℚ) :=
  (e.nodes.filterMap fun n ↦
    match n with
    | .root _ a =>
      match (polyOf a).map CPoly.trim with
      | some [β, α] => if α ≠ 0 ∧ a ≠ .x then some (1 / α, -β / α) else none
      | _ => none
    | _ => none).dedup

/-- **`npChain` after `x = (w − β)/α`** for a radicand `α x + β`. -/
def npChainS (e : UE) : Option Bool := twFirst (fun r ↦ twShiftG npChain r e) (npRootSh e)

/-- **`npChainS` is correct**, in the shape of `uDecideS_spec`. -/
theorem npChainS_ok : UOK npChainS :=
  twFirst_ok (fun r ↦ twShiftG npChain r) (fun r ↦ twShiftG_ok npChain npChain_ok r) npRootSh

/-- **The gate** (syntactic): an arctangent among the nodes, only logarithms, arctangents,
exponentials and roots of linear polynomials, at least one root not of `x`. -/
def npGateS (e : UE) : Bool :=
  let ns := e.nodes
  ns.any (fun n ↦ match n with | .atan _ => true | _ => false) &&
    !(npRootSh e).isEmpty &&
    ns.all fun n ↦ match n with
      | .log _ => true
      | .atan _ => true
      | .exp _ => true
      | .root _ a => decide (((polyOf a).map fun p ↦ (CPoly.trim p).length) = some 2)
      | _ => false

end Uni
