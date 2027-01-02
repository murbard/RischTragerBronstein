import RischTragerBronstein.Mixed.KMix221

/-!
# (a295, round 18) The search `Uni.KR221.projTrace` is a value of the proved decider `projN`

`Uni.KR221.projTrace D k e` returns the divisor `d` and the part `e'` of the sum `e` for which
`uDecideKN D k e' = some false`; the tool printed "not elementary" from it and said that the
equality of that value with the value of `uDecideKRN` was not proved (a291,
`gap:value-not-proved`). By its definition a value of `projTrace` is a value `some false` of
`projN (uDecideKN D k) d` (`projTrace_projN`), whose correctness is `projN_ok`; so the search
itself, read as a decider that answers `some false` when it finds a part, is proved `UOK`
(`projTraceD_ok`).
-/

namespace Uni.KR221

/-- **A value of `projTrace` is a value of `projN`.** -/
theorem projTrace_projN {D : UE → Option Bool} {k : ℕ} {e : UE} {d : ℕ} {e' : UE}
    (h : projTrace D k e = some (d, e')) : projN (uDecideKN D k) d e = some false := by
  unfold projTrace at h
  obtain ⟨d', -, hd⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨e'', he, hD⟩ := Option.bind_eq_some_iff.mp hd
  split_ifs at hD with hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hD)
  unfold projN
  rw [he]
  simp [hf]

/-- The search as a decider: `some false` when a part is found. -/
def projTraceD (D : UE → Option Bool) (k : ℕ) (e : UE) : Option Bool :=
  (projTrace D k e).map fun _ ↦ false

/-- **The search is a correct decider**, for every inner decider proved `UOK`. -/
theorem projTraceD_ok {D : UE → Option Bool} (hD : UOK D) (k : ℕ) : UOK (projTraceD D k) := by
  intro e ans h
  unfold projTraceD at h
  obtain ⟨⟨d, e'⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  exact projN_ok (uDecideKN_ok hD k) d e false (projTrace_projN hp)

end Uni.KR221

#print axioms Uni.KR221.projTrace_projN
#print axioms Uni.KR221.projTraceD_ok
