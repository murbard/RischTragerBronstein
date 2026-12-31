import RischTragerBronstein.Mixed.UnifiedBudget

/-!
# (a260) The budgeted search answers with a value of `uDecideS`

`--ref` prints, under its budget, the value of `Uni.uSearchAns` on a budgeted search, and
refuses when that is `none` (it does not fall back on `uDecide`). An answer it prints is the
value of `Uni.uDecideS` on the same search: `uDecideS_of_uSearchAns`. The totality theorem
`uDecideS_total` is about `uDecideS`, not about what the tool prints under the budget.
-/

namespace Uni

/-- An answer of the search alone is the answer of `uDecideS` with that search. -/
theorem uDecideS_of_uSearchAns (search : (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (b : Bool) (h : uSearchAns search e = some b) : uDecideS search e = some b := by
  unfold uSearchAns at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold uDecideS
  split
  · next b' hb =>
    have h1 : some b' = some w := hb.symm.trans hw
    rw [Option.some.inj h1]
  · next hn =>
    have h1 : (none : Option {b : Bool // ∃ c, uRun c e = some b}) = some w := hn.symm.trans hw
    cases h1

end Uni
