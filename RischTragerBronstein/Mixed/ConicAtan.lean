import RischTragerBronstein.Mixed.UnifiedConicPt

/-!
# Arctangents with the square root of a quadratic: the conic read on a line

`conPDecide` (`UnifiedConicPt`) reads a square root `y = √q(x)` of a quadratic polynomial on a
line through a rational point of the conic `y² = q(x)`: with the line's parameter `w` as the
variable, `x = X(w)`, `y = Y(w)` are rational functions of `w` and every other node is carried
along (`cSig`), an arctangent `atan a` becoming `atan(a(X(w), Y(w)))`, a primitive over `ℚ(w)`.
`atan(x)/(x² + 1)^(3/2)`, with `w = y + x`, `x = (w² − 1)/(2w)`, is a rational function of `w`
times `atan((w² − 1)/(2w))`, whose derivative is `2/(1 + w²)`: a tower over `ℚ(w)` decided by
`chainK`, where the expression itself, with an arctangent over the conic, is outside every class.

The tool's early gate `conPEarly` leaves out arctangents (`exp(asin(x)²)/√(1 − x²)` is left to the
arcsine routes). Here the same deciders are used **last**, after every other route of the
reference decision, for the expressions with an arctangent and one square root of a quadratic
(or two square roots of linear polynomials, `uDecideMobConP`): the gates are the tool's order, no
part of the theorem, and the routes before keep their answers.

* `conAtDecide`, `conAtDecide_spec`: correct for every search and every certificate function.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- An arctangent among the nodes. -/
def hasAtanN (ns : List UE) : Bool :=
  ns.any fun n ↦ match n with
    | .atan _ => true
    | _ => false

/-- **When to read the conic on a line last** (the tool's order, no part of the theorem): an
arctangent among the nodes and one radical of a non-constant rational function, a square root of a
quadratic polynomial with a nonzero discriminant. -/
def conPLate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  hasAtanN ns &&
  match ns.filter rootNC with
  | [r] => conRoot r
  | _ => false

/-- **When to read a Möbius radical, then a conic, last** (the tool's order): an arctangent among
the nodes and two radicals of non-constant rational functions, square roots of linear
polynomials. -/
def mobConLate (e : UE) : Bool :=
  let ns := e.nodes.eraseDups
  hasAtanN ns &&
  match ns.filter rootNC with
  | [r₁, r₂] => linRoot r₁ && linRoot r₂
  | _ => false

/-- **The conic on a line with arctangents**: `conPDecide` or `mobConPDecide` behind the gates. -/
def conAtDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) : Option Bool :=
  if conPLate e then conPDecide search cert e
  else if mobConLate e then mobConPDecide search cert e
  else none

/-- **`conAtDecide` is correct**, for every search and every certificate function: an answer is
the decision for the value of `e` in every differential field generated over its constants by
`x` and the values of the nodes. -/
theorem conAtDecide_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (e : UE) (ans : Bool)
    (h : conAtDecide search cert e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold conAtDecide at h
  split_ifs at h
  · exact conPDecide_spec search cert e ans h hC hconst x ρ hx hR hG
  · exact mobConPDecide_spec search cert e ans h hC hconst x ρ hx hR hG

/-- `conAtDecide` in the shape `UOK`. -/
lemma conAtDecide_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UOK (conAtDecide search cert) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    conAtDecide_spec search cert e ans h hC hc x ρ hx hR hG

end Uni
