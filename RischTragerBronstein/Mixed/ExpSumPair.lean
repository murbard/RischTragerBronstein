import RischTragerBronstein.Mixed.ExpSumParam

/-!
# Two terms of one character: the merged class, over any base

Two terms `a_s m_s`, `a_t m_t` of a sum of exponentials whose monomials have the same character
differ by a constant factor `K = m_t/m_s` that the equations of the nodes do not determine.

* **`Differential.XB.class2_merge`**: for an arbitrary splitting theorem with conclusion `Q`
  (`split`: in a sum with pairwise distinct characters and coefficients in the subfield `S`,
  every term of non-zero character satisfies `Q` when the sum is elementary), a list `T` of
  terms with pairwise distinct exponent vectors, two terms `s`, `s'` of one non-zero character,
  the other terms of that character elementary: if the sum is elementary, there is a constant
  `K` with `K m_s = m_{s'}` and `Q (a_s + K a_{s'}) m_s`. (The proof of `rde_of_class2`, stated
  once for every base and every conclusion.)
* **`Differential.XB.not_hei_pair_const`**: if moreover `(a_s − c a_{s'}) m_s` is elementary
  for a constant `c` and `a_{s'} m_{s'}` is not, the sum is not elementary unless
  `m_{s'} + c m_s = 0`: the class is `(a_s − c a_{s'}) m_s + (K + c) a_{s'} m_s`.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP

section Merge

variable {L : Type} [Field L] [Differential L] [CharZero L]

set_option maxHeartbeats 1600000 in
-- the two terms merged on one monomial
/-- **Two terms of one character merged**, for any splitting theorem. -/
theorem class2_merge (S : Subfield L) (hS : ∀ c : L, c′ = 0 → c ∈ S) (gs : List (L × L))
    (hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1) (Q : List ℤ × L → Prop)
    (split : ∀ G : List (List ℤ × L), (G.map fun p ↦ lin gs p.1).Nodup → (∀ g ∈ G, g.2 ∈ S) →
      ∀ w ∈ G, lin gs w.1 ≠ 0 → HasElementaryIntegral ((G.map (termVal' gs)).sum) → Q w)
    (T : List (List ℤ × L)) (hT : ∀ t ∈ T, t.2 ∈ S) (hnd : (T.map Prod.fst).Nodup)
    (s s' : List ℤ × L) (hs : s ∈ T) (hs' : s' ∈ T) (hne : s' ≠ s)
    (hch : lin gs s'.1 = lin gs s.1) (hs0 : lin gs s.1 ≠ 0)
    (hoth : ∀ t ∈ T, t ≠ s → t ≠ s' → lin gs t.1 = lin gs s.1 →
      HasElementaryIntegral (termVal' gs t))
    (h : HasElementaryIntegral ((T.map (termVal' gs)).sum)) :
    ∃ K : L, K′ = 0 ∧ K * mono gs s.1 = mono gs s'.1 ∧ Q (s.1, s.2 + K * s'.2) := by
  classical
  have hm0 : ∀ v : List ℤ, mono gs v ≠ 0 := fun v ↦ mono_ne_zero' gs v fun g hg ↦ (hgs2 g hg).1
  -- the constant
  obtain ⟨K, hKdef⟩ : ∃ K : L, K = mono gs s'.1 / mono gs s.1 := ⟨_, rfl⟩
  have hK' : K′ = 0 := by
    rw [hKdef, Derivation.leibniz_div, mono_deriv' gs _ hgs2, mono_deriv' gs _ hgs2, hch]
    simp only [smul_eq_mul]
    ring
  have hKm : K * mono gs s.1 = mono gs s'.1 := by
    rw [hKdef, div_mul_cancel₀ _ (hm0 _)]
  have hTnd : T.Nodup := List.Nodup.of_map _ hnd
  -- the two terms taken out
  obtain ⟨q₁, hq₁⟩ : ∃ q : List ℤ × L → Bool, ∀ t, q t = true ↔ t ≠ s :=
    ⟨fun t ↦ decide (t ≠ s), fun t ↦ by simp⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q : List ℤ × L → Bool, ∀ t, q t = true ↔ t ≠ s' :=
    ⟨fun t ↦ decide (t ≠ s'), fun t ↦ by simp⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : List (List ℤ × L), T₂ = (T.filter q₁).filter q₂ := ⟨_, rfl⟩
  have hs'1 : s' ∈ T.filter q₁ := List.mem_filter.mpr ⟨hs', (hq₁ s').mpr hne⟩
  have hsum : (T.map (termVal' gs)).sum =
      termVal' gs s + termVal' gs s' + (T₂.map (termVal' gs)).sum := by
    rw [hT₂, sum_filter_ne (termVal' gs) q₁ s hq₁ T hTnd hs,
      sum_filter_ne (termVal' gs) q₂ s' hq₂ (T.filter q₁) (hTnd.filter _) hs'1]
    ring
  have hT₂m : ∀ t ∈ T₂, t ∈ T ∧ t ≠ s ∧ t ≠ s' := fun t ht ↦ by
    rw [hT₂] at ht
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
    obtain ⟨h3, h4⟩ := List.mem_filter.mp h1
    exact ⟨h3, (hq₁ t).mp h4, (hq₂ t).mp h2⟩
  have hT₂sub : T₂.Sublist T := by
    rw [hT₂]
    exact List.filter_sublist.trans List.filter_sublist
  -- the other terms of the character removed
  obtain ⟨p, hp⟩ : ∃ p : List ℤ × L → Bool, ∀ t, p t = true ↔ lin gs t.1 ≠ lin gs s.1 :=
    ⟨fun t ↦ decide (lin gs t.1 ≠ lin gs s.1), fun t ↦ by simp⟩
  have hrest : HasElementaryIntegral (((T₂.filter fun a ↦ !p a).map (termVal' gs)).sum) := by
    refine Uni.hei_list_sum _ _ fun t ht ↦ ?_
    obtain ⟨htT, htp⟩ := List.mem_filter.mp ht
    obtain ⟨h1, h2, h3⟩ := hT₂m t htT
    have h4 : ¬ lin gs t.1 ≠ lin gs s.1 := fun h5 ↦ by
      rw [(hp t).mpr h5] at htp
      cases htp
    exact hoth t h1 h2 h3 (not_not.mp h4)
  obtain ⟨M, hMdef⟩ : ∃ M : List ℤ × L, M = (s.1, s.2 + K * s'.2) := ⟨_, rfl⟩
  have hMval : termVal' gs M = termVal' gs s + termVal' gs s' := by
    rw [hMdef]
    simp only [termVal']
    rw [← hKm]
    ring
  obtain ⟨T₃, hT₃⟩ : ∃ T₃ : List (List ℤ × L), T₃ = M :: T₂.filter p := ⟨_, rfl⟩
  have hE3 : HasElementaryIntegral ((T₃.map (termVal' gs)).sum) := by
    have h1 : (T₃.map (termVal' gs)).sum = (T.map (termVal' gs)).sum -
        ((T₂.filter fun a ↦ !p a).map (termVal' gs)).sum := by
      rw [hT₃, List.map_cons, List.sum_cons, hMval, hsum,
        Uni.sum_filter_split p (termVal' gs) T₂]
      ring
    rw [h1]
    exact h.sub hrest
  have hT₃S : ∀ t ∈ T₃, t.2 ∈ S := by
    intro t ht
    rw [hT₃] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [hMdef]
      exact add_mem (hT s hs) (mul_mem (hS K hK') (hT s' hs'))
    · exact hT t (hT₂m t (List.mem_filter.mp ht).1).1
  have hT₃nd : (T₃.map Prod.fst).Nodup := by
    rw [hT₃, List.map_cons]
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, ?_⟩
    · obtain ⟨t, ht, hts⟩ := List.mem_map.mp hm
      obtain ⟨-, htp⟩ := List.mem_filter.mp ht
      refine (hp t).mp htp ?_
      rw [hts, hMdef]
    · exact hnd.sublist ((List.filter_sublist.trans hT₂sub).map _)
  obtain ⟨G, c1, c2, c3, -, c5⟩ := exists_class_groups_S S hS gs hgs2 T₃ hT₃S hT₃nd
  have hMG : M ∈ G := by
    refine c5 M (by rw [hT₃]; exact List.mem_cons_self ..) fun t' ht' hc ↦ ?_
    rw [hT₃] at ht'
    rcases List.mem_cons.mp ht' with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨-, htp⟩ := List.mem_filter.mp h1
      refine (hp t').mp htp ?_
      rw [hc, hMdef]
  have hM0 : lin gs M.1 ≠ 0 := by rw [hMdef]; exact hs0
  have hQ := split G c1 c2 M hMG hM0 (by rw [c3]; exact hE3)
  rw [hMdef] at hQ
  exact ⟨K, hK', hKm, hQ⟩

/-- **Two terms of one character, a combination elementary**: if `(a_s − c a_{s'}) m_s` is
elementary for a constant `c` and `a_{s'} m_{s'}` is not, the sum is not elementary unless the
constant `m_{s'}/m_s` is `−c`. -/
theorem not_hei_pair_const (S : Subfield L) (hS : ∀ c : L, c′ = 0 → c ∈ S) (gs : List (L × L))
    (hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1)
    (split : ∀ G : List (List ℤ × L), (G.map fun p ↦ lin gs p.1).Nodup → (∀ g ∈ G, g.2 ∈ S) →
      ∀ w ∈ G, lin gs w.1 ≠ 0 → HasElementaryIntegral ((G.map (termVal' gs)).sum) →
        HasElementaryIntegral (termVal' gs w))
    (T : List (List ℤ × L)) (hT : ∀ t ∈ T, t.2 ∈ S) (hnd : (T.map Prod.fst).Nodup)
    (s s' : List ℤ × L) (hs : s ∈ T) (hs' : s' ∈ T) (hne : s' ≠ s)
    (hch : lin gs s'.1 = lin gs s.1) (hs0 : lin gs s.1 ≠ 0)
    (hoth : ∀ t ∈ T, t ≠ s → t ≠ s' → lin gs t.1 = lin gs s.1 →
      HasElementaryIntegral (termVal' gs t))
    (c : L) (hc : c′ = 0)
    (hE : HasElementaryIntegral (termVal' gs (s.1, s.2 - c * s'.2)))
    (hN : ¬ HasElementaryIntegral (termVal' gs s'))
    (hw : mono gs s'.1 + c * mono gs s.1 ≠ 0) :
    ¬ HasElementaryIntegral ((T.map (termVal' gs)).sum) := by
  intro h
  obtain ⟨K, hK', hKm, hQ⟩ := class2_merge S hS gs hgs2
    (fun w ↦ HasElementaryIntegral (termVal' gs w)) split T hT hnd s s' hs hs' hne hch hs0
    hoth h
  have hKc : K + c ≠ 0 := fun h0 ↦ hw (by
    rw [← hKm]
    linear_combination (mono gs s.1) * h0)
  have hKc' : (K + c)′ = 0 := by rw [map_add, hK', hc, add_zero]
  have h1 := hQ.sub hE
  have h2 : termVal' gs (s.1, s.2 + K * s'.2) - termVal' gs (s.1, s.2 - c * s'.2) =
      (K + c) * (s'.2 * mono gs s.1) := by
    simp only [termVal']
    ring
  rw [h2] at h1
  have h3 := h1.const_mul (K + c)⁻¹ (by rw [Derivation.leibniz_inv, hKc', smul_zero])
  rw [← mul_assoc, inv_mul_cancel₀ hKc, one_mul] at h3
  have h4 := h3.const_mul K hK'
  refine hN ?_
  have h5 : termVal' gs s' = K * (s'.2 * mono gs s.1) := by
    simp only [termVal']
    rw [← hKm]
    ring
  rw [h5]
  exact h4

end Merge

end XB

end Differential
