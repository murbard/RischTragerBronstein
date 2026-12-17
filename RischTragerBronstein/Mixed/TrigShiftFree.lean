import RischTragerBronstein.Mixed.UnifiedTrigSubN

/-!
# Constant offsets of any kind, read off the arguments (a144)

`sin(x + 1) cos(x + √2)`, `sin(log 2x) cos(log x)`, `sin(eˣ + √3) cos eˣ`, `√2 sin(x + √2) cos x`:
the deciders of several arguments that are correct in the sense of `TOK` (`subTS`, `tDecideSubL`,
`tDecideSubR`, `tDecideSubE`) take the sines and the cosines `Sⱼ`, `Cⱼ` of the arguments as
abstract elements of the differential field with `Sⱼ′ = bⱼ′ Cⱼ`, `Cⱼ′ = −bⱼ′ Sⱼ`,
`Sⱼ² + Cⱼ² = 1`: the argument `bⱼ` enters only through its derivative, and no relation between
two arguments is assumed. So an argument `q(x) + c` with any constant `c` (`√2`, `log 2`, `π/3`,
`e`) may be handed to them as `q(x) + r` with a rational `r` (the same derivative), different
arguments with different `r` — the decision is then the decision for the functions themselves,
whatever the constants are: **no hypothesis on the constants** (`sfDecide_spec`). Likewise
`log(k g) = log g + log k` for a rational `k ≠ 0` (`(log(k g))′ = g′/g`), and a nonzero constant
factor (`√2`, `e`, `π`) changes nothing (`hasElementaryIntegral_const_mul_iff`).

* `sfDecide`: `subTS`, then `tDecideSubL` (with `log x`), `tDecideSubR` (with `root(x, k)`),
  `tDecideSubE` (with `exp x`); **`sfDecide_tok : TOK sfDecide`**;
* **`sfDecide_spec`**: an answer is the decision for `c · e(S, C)` for every nonzero constant `c`
  and all `Sⱼ`, `Cⱼ` with `Sⱼ′ = Aⱼ′ Cⱼ`, `Cⱼ′ = −Aⱼ′ Sⱼ`, `Sⱼ² + Cⱼ² = 1`, where `Aⱼ` is any
  element with `Aⱼ′ = bⱼ′` (the true argument, `bⱼ` the read one).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- **The deciders of several arguments that need nothing of the arguments but their
derivatives**, in turn: `subTS`, then with `log x` the variable `u = log x`, with a root
`root(x, k)` the variable `w`, with `exp x` the variable `v = exp x`. -/
def sfDecide (bs : List UE) (e : UTN) : Option Bool :=
  (((subTS bs e).orElse fun _ ↦
    if (e.shadow bs).nodes.contains (.log .x) then tDecideSubL bs e else none).orElse fun _ ↦
    if !(rootKs (e.shadow bs).nodes).isEmpty then tDecideSubR bs e else none).orElse fun _ ↦
    if (e.shadow bs).nodes.contains (.exp .x) then tDecideSubE bs e else none

theorem sfDecide_tok : TOK sfDecide :=
  ((subTS_tok.orElse' (TOK.guard tDecideSubL_tok fun bs e ↦
    (e.shadow bs).nodes.contains (.log .x))).orElse' (TOK.guard tDecideSubR_tok fun bs e ↦
    !(rootKs (e.shadow bs).nodes).isEmpty)).orElse' (TOK.guard tDecideSubE_tok fun bs e ↦
    (e.shadow bs).nodes.contains (.exp .x))

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **A nonzero constant factor changes nothing.** -/
theorem hasElementaryIntegral_const_mul_iff {F : Type*} [Field F] [Differential F] [CharZero F]
    (c f : F) (hc : c′ = 0) (hc0 : c ≠ 0) :
    HasElementaryIntegral (c * f) ↔ HasElementaryIntegral f := by
  constructor
  · intro h
    have hc' : (c⁻¹)′ = 0 := by
      rw [Derivation.leibniz_inv, hc, smul_zero]
    have := h.const_mul c⁻¹ hc'
    rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this
  · intro h
    exact h.const_mul c hc

/-- **The arguments enter only through their derivatives** (the statement of `TOK` with the
true arguments `Aⱼ`, `Aⱼ′ = bⱼ′`, and a nonzero constant factor `c`): an answer of a decider
correct in the sense of `TOK` is the decision for `c · e(S, C)`, whatever constants the true
arguments differ from the read ones by. -/
theorem tok_spec_args {T : List UE → UTN → Option Bool} (hT : TOK T) (bs : List UE) (e : UTN)
    (ans : Bool) (h : T bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C A : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hA : ∀ j < bs.length, (A j)′ = (UE.val x ρ (UTN.arg bs j))′)
    (hS : ∀ j < bs.length, (S j)′ = (A j)′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((A j)′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (c : E) (hc : c′ = 0) (hc0 : c ≠ 0) :
    ans = true ↔ HasElementaryIntegral (c * e.val x ρ S C) := by
  rw [hasElementaryIntegral_const_mul_iff c _ hc hc0]
  refine hT bs e ans h Kc E hC x ρ S C hx hR (fun j hj ↦ ?_) (fun j hj ↦ ?_) hSC hG
  · rw [hS j hj, hA j hj]
  · rw [hCd j hj, hA j hj]

/-- **`sfDecide` is correct for any constant offsets and any nonzero constant factor**: no
hypothesis on the constants. -/
theorem sfDecide_spec (bs : List UE) (e : UTN) (ans : Bool) (h : sfDecide bs e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C A : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hA : ∀ j < bs.length, (A j)′ = (UE.val x ρ (UTN.arg bs j))′)
    (hS : ∀ j < bs.length, (S j)′ = (A j)′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((A j)′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (c : E) (hc : c′ = 0) (hc0 : c ≠ 0) :
    ans = true ↔ HasElementaryIntegral (c * e.val x ρ S C) :=
  tok_spec_args sfDecide_tok bs e ans h hC x ρ S C A hx hR hA hS hCd hSC hG c hc hc0

end Spec

end Uni
