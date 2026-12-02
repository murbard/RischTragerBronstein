import RischTragerBronstein.Mixed.UnifiedExpSumBase

/-!
# Several terms of one character: the class argument, over any base

Two terms `a₁ m₁`, `a₂ m₂` of a sum of exponentials whose monomials have the same character
differ by a constant factor `m₁/m₂ ≠ 0` that the equations of the nodes do not determine. If
all the terms of the class but one are elementary, the class is elementary exactly when the
remaining term is, whatever the constants are.

* **`Differential.XB.hei_term_of_class`**: the statement for an arbitrary splitting theorem
  (`split`: in a sum with pairwise distinct characters and coefficients in the subfield `S`,
  every term of non-zero character is elementary when the sum is). A list `T` of terms with
  pairwise distinct exponent vectors, a term `s` of non-zero character such that every other
  term of `T` with the character of `s` is elementary: if the sum is elementary, so is `s`.
  Proof: the other terms of the class of `s` are removed (`HasElementaryIntegral.sub`); in
  what is left `s` is alone with its character (`exists_class_groups_S`), then `split`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP

section CL

variable {L : Type} [Field L] [Differential L] [CharZero L]

set_option maxHeartbeats 800000 in
-- the filter of the terms by a classical predicate
/-- **A class with exactly one term that is not elementary.** -/
theorem hei_term_of_class (S : Subfield L) (hS : ∀ c : L, c′ = 0 → c ∈ S) (gs : List (L × L))
    (hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1)
    (split : ∀ G : List (List ℤ × L), (G.map fun p ↦ lin gs p.1).Nodup → (∀ g ∈ G, g.2 ∈ S) →
      ∀ w ∈ G, lin gs w.1 ≠ 0 → HasElementaryIntegral ((G.map (termVal' gs)).sum) →
        HasElementaryIntegral (termVal' gs w))
    (T : List (List ℤ × L)) (hT : ∀ t ∈ T, t.2 ∈ S) (hnd : (T.map Prod.fst).Nodup)
    (s : List ℤ × L) (hs : s ∈ T) (hs0 : lin gs s.1 ≠ 0)
    (hoth : ∀ t ∈ T, t ≠ s → lin gs t.1 = lin gs s.1 → HasElementaryIntegral (termVal' gs t))
    (h : HasElementaryIntegral ((T.map (termVal' gs)).sum)) :
    HasElementaryIntegral (termVal' gs s) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : List ℤ × L → Bool,
      ∀ t, p t = true ↔ (t = s ∨ lin gs t.1 ≠ lin gs s.1) :=
    ⟨fun t ↦ decide (t = s ∨ lin gs t.1 ≠ lin gs s.1), fun t ↦ by simp⟩
  have hrest : HasElementaryIntegral (((T.filter fun a ↦ !p a).map (termVal' gs)).sum) := by
    refine Uni.hei_list_sum _ _ fun t ht ↦ ?_
    obtain ⟨htT, htp⟩ := List.mem_filter.mp ht
    have h1 : ¬ (t = s ∨ lin gs t.1 ≠ lin gs s.1) := fun h2 ↦ by
      rw [(hp t).mpr h2] at htp
      cases htp
    rw [not_or, not_not] at h1
    exact hoth t htT h1.1 h1.2
  have hE2 : HasElementaryIntegral (((T.filter p).map (termVal' gs)).sum) := by
    have h1 : ((T.filter p).map (termVal' gs)).sum = (T.map (termVal' gs)).sum -
        ((T.filter fun a ↦ !p a).map (termVal' gs)).sum := by
      rw [Uni.sum_filter_split p (termVal' gs) T]
      ring
    rw [h1]
    exact h.sub hrest
  obtain ⟨G, c1, c2, c3, -, c5⟩ := exists_class_groups_S S hS gs hgs2 (T.filter p)
    (fun t ht ↦ hT t (List.mem_filter.mp ht).1) (hnd.sublist (List.filter_sublist.map _))
  have hsp : s ∈ T.filter p := List.mem_filter.mpr ⟨hs, (hp s).mpr (Or.inl rfl)⟩
  have hsG : s ∈ G := by
    refine c5 s hsp fun t' ht' hc ↦ ?_
    obtain ⟨-, htp⟩ := List.mem_filter.mp ht'
    rcases (hp t').mp htp with h1 | h1
    · exact h1
    · exact absurd hc h1
  exact split G c1 c2 s hsG hs0 (by rw [c3]; exact hE2)

end CL

end XB

end Differential
