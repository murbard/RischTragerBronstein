import RischTragerBronstein.Mixed.ExpSumPair

/-!
# A class of any number of terms of one character, over any base

`class2_merge` (two terms of one character whose other class-mates are elementary) for a class
of any size.

* **`Differential.XB.hei_class_sum`**: for a splitting theorem over a subfield `S` of
  coefficients containing the constants, a list `T` of terms with pairwise distinct exponent
  vectors and a term `s` of non-zero character: if the sum is elementary, so is the sum of the
  terms of `T` that have the character of `s` (the class of `s`; its terms are
  `a_u m_u = K_u a_u m_s` with constants `K_u = m_u/m_s` that the equations of the generators
  do not determine).
* **`Differential.XB.not_hei_class`**: the class reduced on one or two pivots. If every term
  `a_u m_u` of the class is `(c_u a_s + d_u b) m_s` up to an elementary term, with constants
  `c_u`, `d_u`, and no constant `K` makes `(a_s + K b) m_s` elementary, then the sum is not
  elementary unless `∑ c_u = 0`: the class is `((∑ c_u) a_s + (∑ d_u) b) m_s` up to an
  elementary term. (`b = 0`: one pivot `s` that is not elementary; `b = a_t`: two pivots.)
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP

section ClassK

variable {L : Type} [Field L] [Differential L] [CharZero L]

lemma deriv_list_sum_const : ∀ l : List L, (∀ z ∈ l, z′ = 0) → (l.sum)′ = 0
  | [], _ => by simp
  | a :: l, h => by
    rw [List.sum_cons, map_add, h a (List.mem_cons_self ..),
      deriv_list_sum_const l (fun z hz ↦ h z (List.mem_cons_of_mem _ hz)), add_zero]

lemma sum_red2 {α : Type} (a b ms : L) (A c d : α → L) : ∀ l : List α,
    (l.map A).sum = (l.map fun u ↦ A u - (c u * a + d u * b) * ms).sum +
      ((l.map c).sum * a + (l.map d).sum * b) * ms
  | [] => by simp
  | u :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_red2 a b ms A c d l]
    ring

set_option maxHeartbeats 1600000 in
-- the class merged on the monomial of `s`
/-- **The class of a term of non-zero character is elementary when the sum is.** -/
theorem hei_class_sum (S : Subfield L) (hS : ∀ c : L, c′ = 0 → c ∈ S) (gs : List (L × L))
    (hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1)
    (split : ∀ G : List (List ℤ × L), (G.map fun p ↦ lin gs p.1).Nodup → (∀ g ∈ G, g.2 ∈ S) →
      ∀ w ∈ G, lin gs w.1 ≠ 0 → HasElementaryIntegral ((G.map (termVal' gs)).sum) →
        HasElementaryIntegral (termVal' gs w))
    (T : List (List ℤ × L)) (hT : ∀ t ∈ T, t.2 ∈ S) (hnd : (T.map Prod.fst).Nodup)
    (s : List ℤ × L) (hs : s ∈ T) (hs0 : lin gs s.1 ≠ 0)
    (p : List ℤ × L → Bool) (hp : ∀ t, p t = true ↔ lin gs t.1 ≠ lin gs s.1)
    (h : HasElementaryIntegral ((T.map (termVal' gs)).sum)) :
    HasElementaryIntegral (((T.filter fun a ↦ !p a).map (termVal' gs)).sum) := by
  classical
  have hm0 : ∀ v : List ℤ, mono gs v ≠ 0 := fun v ↦ mono_ne_zero' gs v fun g hg ↦ (hgs2 g hg).1
  obtain ⟨Cl, hCl⟩ : ∃ Cl : List (List ℤ × L), Cl = T.filter fun a ↦ !p a := ⟨_, rfl⟩
  rw [← hCl]
  have hClm : ∀ t ∈ Cl, t ∈ T ∧ lin gs t.1 = lin gs s.1 := fun t ht ↦ by
    rw [hCl] at ht
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
    refine ⟨h1, ?_⟩
    by_contra h3
    rw [(hp t).mpr h3] at h2
    cases h2
  obtain ⟨M, hMdef⟩ : ∃ M : List ℤ × L,
      M = (s.1, (Cl.map fun t ↦ t.2 * (mono gs t.1 / mono gs s.1)).sum) := ⟨_, rfl⟩
  have hMval : termVal' gs M = (Cl.map (termVal' gs)).sum := by
    rw [hMdef]
    simp only [termVal']
    rw [← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    have := hm0 s.1
    field_simp
    rfl
  have hMS : M.2 ∈ S := by
    rw [hMdef]
    refine list_sum_mem fun z hz ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1, h2⟩ := hClm t ht
    refine mul_mem (hT t h1) (hS _ ?_)
    rw [Derivation.leibniz_div, mono_deriv' gs _ hgs2, mono_deriv' gs _ hgs2, h2]
    simp only [smul_eq_mul]
    ring
  obtain ⟨T₃, hT₃⟩ : ∃ T₃ : List (List ℤ × L), T₃ = M :: T.filter p := ⟨_, rfl⟩
  have hE3 : HasElementaryIntegral ((T₃.map (termVal' gs)).sum) := by
    have h1 : (T₃.map (termVal' gs)).sum = (T.map (termVal' gs)).sum := by
      rw [hT₃, List.map_cons, List.sum_cons, hMval, hCl,
        Uni.sum_filter_split p (termVal' gs) T]
      ring
    rw [h1]
    exact h
  have hT₃S : ∀ t ∈ T₃, t.2 ∈ S := by
    intro t ht
    rw [hT₃] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hMS
    · exact hT t (List.mem_filter.mp ht).1
  have hT₃nd : (T₃.map Prod.fst).Nodup := by
    rw [hT₃, List.map_cons]
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, ?_⟩
    · obtain ⟨t, ht, hts⟩ := List.mem_map.mp hm
      obtain ⟨-, htp⟩ := List.mem_filter.mp ht
      refine (hp t).mp htp ?_
      rw [hts, hMdef]
    · exact hnd.sublist (List.filter_sublist.map _)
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
  rw [hMval] at hQ
  exact hQ

set_option maxHeartbeats 1600000 in
-- the class reduced on the pivots
/-- **A class reduced on one or two pivots.** -/
theorem not_hei_class (S : Subfield L) (hS : ∀ c : L, c′ = 0 → c ∈ S) (gs : List (L × L))
    (hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1)
    (split : ∀ G : List (List ℤ × L), (G.map fun p ↦ lin gs p.1).Nodup → (∀ g ∈ G, g.2 ∈ S) →
      ∀ w ∈ G, lin gs w.1 ≠ 0 → HasElementaryIntegral ((G.map (termVal' gs)).sum) →
        HasElementaryIntegral (termVal' gs w))
    (T : List (List ℤ × L)) (hT : ∀ t ∈ T, t.2 ∈ S) (hnd : (T.map Prod.fst).Nodup)
    (s : List ℤ × L) (hs : s ∈ T) (hs0 : lin gs s.1 ≠ 0) (b : L) (c : List ℤ → L)
    (hred : ∀ u ∈ T, lin gs u.1 = lin gs s.1 → (c u.1)′ = 0 ∧ ∃ d : L, d′ = 0 ∧
      HasElementaryIntegral (u.2 * mono gs u.1 - (c u.1 * s.2 + d * b) * mono gs s.1))
    (hpiv : ∀ K : L, K′ = 0 → ¬ HasElementaryIntegral ((s.2 + K * b) * mono gs s.1))
    (p : List ℤ × L → Bool) (hp : ∀ t, p t = true ↔ lin gs t.1 ≠ lin gs s.1)
    (hw : ((T.filter fun a ↦ !p a).map fun u ↦ c u.1).sum ≠ 0) :
    ¬ HasElementaryIntegral ((T.map (termVal' gs)).sum) := by
  classical
  intro h
  have hcl := hei_class_sum S hS gs hgs2 split T hT hnd s hs hs0 p hp h
  obtain ⟨Cl, hCl⟩ : ∃ Cl : List (List ℤ × L), Cl = T.filter fun a ↦ !p a := ⟨_, rfl⟩
  rw [← hCl] at hcl hw
  have hClm : ∀ t ∈ Cl, t ∈ T ∧ lin gs t.1 = lin gs s.1 := fun t ht ↦ by
    rw [hCl] at ht
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
    refine ⟨h1, ?_⟩
    by_contra h3
    rw [(hp t).mpr h3] at h2
    cases h2
  obtain ⟨dF, hdF⟩ : ∃ dF : List ℤ × L → L, ∀ u ∈ Cl, (dF u)′ = 0 ∧
      HasElementaryIntegral (u.2 * mono gs u.1 - (c u.1 * s.2 + dF u * b) * mono gs s.1) := by
    refine ⟨fun u ↦ if hu : u ∈ T ∧ lin gs u.1 = lin gs s.1 then
      Classical.choose (hred u hu.1 hu.2).2 else 0, fun u hu ↦ ?_⟩
    have hu' := hClm u hu
    simp only [dite_cond_eq_true (eq_true hu')]
    exact Classical.choose_spec (hred u hu'.1 hu'.2).2
  have hR := Uni.hei_list_sum
    (fun u : List ℤ × L ↦ u.2 * mono gs u.1 - (c u.1 * s.2 + dF u * b) * mono gs s.1) Cl
    fun u hu ↦ (hdF u hu).2
  have h2 := hcl.sub hR
  have h3 : (Cl.map (termVal' gs)).sum = (Cl.map fun u ↦ u.2 * mono gs u.1).sum := rfl
  rw [h3, sum_red2 s.2 b (mono gs s.1) (fun u : List ℤ × L ↦ u.2 * mono gs u.1)
    (fun u ↦ c u.1) dF Cl, add_sub_cancel_left] at h2
  obtain ⟨kc, hkc⟩ : ∃ kc : L, kc = (Cl.map fun u ↦ c u.1).sum := ⟨_, rfl⟩
  obtain ⟨kd, hkd⟩ : ∃ kd : L, kd = (Cl.map dF).sum := ⟨_, rfl⟩
  rw [← hkc, ← hkd] at h2
  rw [← hkc] at hw
  have hkc' : kc′ = 0 := by
    rw [hkc]
    refine deriv_list_sum_const _ fun z hz ↦ ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact (hred u (hClm u hu).1 (hClm u hu).2).1
  have hkd' : kd′ = 0 := by
    rw [hkd]
    refine deriv_list_sum_const _ fun z hz ↦ ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact (hdF u hu).1
  have h4 := h2.const_mul kc⁻¹ (by rw [Derivation.leibniz_inv, hkc', smul_zero])
  refine hpiv (kd / kc) (by rw [Derivation.leibniz_div, hkc', hkd']; simp) ?_
  have h5 : (s.2 + kd / kc * b) * mono gs s.1 = kc⁻¹ * ((kc * s.2 + kd * b) * mono gs s.1) := by
    field_simp
  rw [h5]
  exact h4

end ClassK

end XB

end Differential
