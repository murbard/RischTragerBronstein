import RischTragerBronstein.Mixed.Unified

/-!
# The certificate search without its fallback (a161)

`uDecideS search e` returns the first answer of a run of `uRun` on a certificate proposed by
`search`, and otherwise the value of `uDecide e` (the total decider of the class, whose run can be
long). The reference function of the tool, under a search budget (`rtb --ref`), needs the first
part alone, so that an exhausted budget gives a refusal at once instead of the fallback.

* `uSearchAns search e`: the first answer of a certificate proposed by `search`, without the
  fallback;
* **`uSearchAns_spec`**: an answer of `uSearchAns` is correct, whatever the search (by
  `uRun_spec` on the certificate it comes with). No lemma here relates it to `uDecideS`; the
  tool prints it under its own name.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- The first answer of a run of `uRun` on a certificate proposed by `search` (no fallback). -/
def uSearchAns (search : (α : Type) → (UCert → Option α) → Option α) (e : UE) : Option Bool :=
  (search {b : Bool // ∃ c, uRun c e = some b}
      (fun c ↦
        match h : uRun c e with
        | some b => some ⟨b, c, h⟩
        | none => none)).map fun b ↦ b.1

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **`uSearchAns` is correct, whatever the search.** -/
theorem uSearchAns_spec (search : (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : uSearchAns search e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uSearchAns at h
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c, hc⟩ := b.2
  exact uRun_spec c e _ hc hC hconst x ρ hx hR hG

end Uni
