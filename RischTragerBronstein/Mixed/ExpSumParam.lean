import RischTragerBronstein.Mixed.ExpSumClass
import RischTragerBronstein.Computable.PRDERational

/-!
# Two terms of one character that are both not elementary: the parametric Risch equation

Two terms `a₁ m₁`, `a₂ m₂` of a sum of exponentials of polynomials whose monomials have the same
character `χ` differ by a constant factor `K = m₂/m₁ ≠ 0` that the equations of the nodes do not
determine: the class is `(a₁ + K a₂) m₁`, and it is elementary exactly when
`y′ + χ y = a₁ + K a₂` has a solution `y ∈ C(x)`. Whether **some** constant `K` works is decided
by the parametric Risch equation `CPoly.prdeRationalG`, whose completeness is stated over every
extension of the constants (`prdeRationalG_complete`): if it has no solution `(c, y)`, the class
is not elementary whatever the constant is.

* `Differential.XB.exists_rde_of_sum_poly`: the splitting theorem over `C(x)` in its Risch
  form: if `∑ₖ aₖ t^{eₖ}` (pairwise distinct characters, `aₖ ∈ C(x)`) has an elementary
  integral, then for a term `w` of non-zero character there is, in an extension `E` of the
  field, `y ∈ C_E(x)` with `y′ + (e_w · l) y = a_w` (`liou_split_dep` with the empty base);
* **`Differential.XB.rde_of_class2`**: a list of terms with pairwise distinct exponent vectors,
  two terms `s`, `s'` of the same non-zero character, the other terms of that character
  elementary: if the sum has an elementary integral there are a constant `k` and `y ∈ C_E(x)`
  with `y′ + χ y = a_s + k a_{s'}`;
* **`Differential.XB.no_rde_of_prde`**: `prdeRationalG χ 1 A₀ A₁ D = none` excludes
  `y′ + χ y = A₀/D + k A₁/D` for every constant `k` and every `y ∈ C(x)`, over any constants.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP

section Rde

variable {L : Type} [Field L] [Differential L] [CharZero L]

attribute [local instance] constDiff constDA constCharZero

set_option maxHeartbeats 3200000 in
-- the strong Liouville theorem, then the splitting over the base `C(x)`
/-- **The splitting theorem over `C(x)`, the Risch equation of a term.** -/
theorem exists_rde_of_sum_poly (x : L) (hx : x′ = 1) (gs : List (L × L)) (hgs : GenP x gs)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x {t | t ∈ gs.map Prod.fst} ∪ {c : L | c′ = 0}))
    (terms : List (List ℤ × L)) (hterms : ∀ p ∈ terms, p.2 ∈ RX x)
    (hnd : (terms.map fun p ↦ lin gs p.1).Nodup) (w : List ℤ × L) (hw : w ∈ terms)
    (hw0 : lin gs w.1 ≠ 0)
    (h : HasElementaryIntegral ((terms.map (termVal' gs)).sum)) :
    ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : CharZero E) (ψ : L →+* E),
      (∀ a : L, (ψ a)′ = ψ a′) ∧ ∃ y ∈ Fl (ψ x) [], y′ + ψ (lin gs w.1) * y = ψ w.2 := by
  classical
  obtain ⟨E, _, _, _, _, hE, G, hG⟩ := h
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  set ψ := algebraMap L E with hψ
  have hψd : ∀ a : L, (ψ a)′ = ψ a′ := fun a ↦ deriv_algebraMap a
  have hψc : ∀ a : L, a′ = 0 → (ψ a)′ = 0 := fun a ha ↦ by rw [hψd, ha, map_zero]
  set mp : L × L → E × E := fun g ↦ (ψ g.1, ψ g.2) with hmp
  set mt : List ℤ × L → List ℤ × E := fun p ↦ (p.1, ψ p.2) with hmt
  set xE := ψ x with hxEd
  have hxE : xE′ = 1 := by rw [hψd, hx, map_one]
  have hvalt : ∀ p : List ℤ × L, ψ (termVal' gs p) = termVal' (gs.map mp) (mt p) := fun p ↦ by
    simp only [termVal', hmt, hmp, map_mul, mono_map]
  have hval : ψ ((terms.map (termVal' gs)).sum) =
      ((terms.map mt).map (termVal' (gs.map mp))).sum := by
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ ↦ hvalt p
  have hlinE : ∀ c : List ℤ, lin (gs.map mp) c = ψ (lin gs c) := fun c ↦ lin_map ψ gs c
  -- the base
  obtain ⟨A, hAdef⟩ : ∃ A : AddSubgroup E, A = (Vsp (gs.map mp)).toAddSubgroup := ⟨_, rfl⟩
  have hAmem : ∀ μ ∈ A, ∃ c : List ℤ, μ = ψ (lin gs c) := by
    intro μ hμ
    rw [hAdef] at hμ
    obtain ⟨c, -, hc⟩ := exists_lin_of_mem_Vsp (gs.map mp) (y := μ) hμ
    exact ⟨c, by rw [← hc, hlinE]⟩
  have hlinP : ∀ c : List ℤ, ψ (lin gs c) ∈ PX xE := fun c ↦
    PX_map ψ hψd x (lin_mem_PX x gs hgs c).1
  have hB : BaseOK xE [] A :=
    { closed := derivClosed_Fl' xE [] (fun _ h ↦ by cases h) hxE
      sub := fun μ hμ ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact PX_le_Fl xE [] (hlinP c)
      hom := fun μ hμ hμ0 e he heq ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact hom_base' xE hxE _ (hlinP c) hμ0 e he heq }
  have hRX : ∀ a : L, a ∈ RX x → ψ a ∈ Fl xE [] := by
    intro a ha
    have hle : RX x ≤ (Fl xE []).toSubfield.comap ψ := by
      rw [RX, Subfield.closure_le]
      rintro z (rfl | hz)
      · change xE ∈ Fl xE []
        exact x_mem_Fl xE _
      · change ψ z ∈ Fl xE []
        exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hgsE : GenB xE [] A (gs.map mp) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨h1, h2, -, p, hp, hp'⟩ := hgs g' hg'
    refine ⟨(map_ne_zero_iff _ ψ.injective).mpr h1, ?_, ?_, ψ p,
      PX_le_Fl xE [] (PX_map ψ hψd x hp), ?_⟩
    · simp only [hmp]
      rw [hψd, h2, map_mul]
    · rw [hAdef]
      exact Submodule.subset_span (List.mem_map_of_mem (List.mem_map_of_mem hg'))
    · simp only [hmp]
      rw [hψd, hp']
  -- `L` lands in the tower
  set Ftop := Fl xE ((gs.map mp).map Prod.fst ++ []) with hFtop
  have hLin : ∀ a : L, ψ a ∈ Ftop := by
    intro a
    have ha := gen a
    have hle : Subfield.closure (insert x {t | t ∈ gs.map Prod.fst} ∪
        {c : L | c′ = 0}) ≤ Ftop.toSubfield.comap ψ := by
      rw [Subfield.closure_le]
      rintro z (hz | hz)
      · rcases hz with rfl | hz
        · change xE ∈ Ftop
          exact x_mem_Fl xE _
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
          change ψ g.1 ∈ Ftop
          exact mem_Fl_of_mem xE _ (List.mem_append_left _
            (List.mem_map.mpr ⟨mp g, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩))
      · change ψ z ∈ Ftop
        exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hcf : ∀ z ∈ Differential.constField L E, z ∈ Ftop := by
    let N : IntermediateField L E := { Ftop.toSubfield with algebraMap_mem' := hLin }
    have : Differential.constField L E ≤ N :=
      adjoin_le_iff.mpr fun z hz ↦ const_mem_Fl xE _ hz
    exact fun z hz ↦ this hz
  have htermsE : ∀ p ∈ terms.map mt, p.2 ∈ Fl xE [] := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hRX _ (hterms q hq)
  have hndE : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1).Nodup := by
    have h1 : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1) =
        (terms.map fun p ↦ lin gs p.1).map ψ := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ ↦ hlinE p.1
    rw [h1]
    exact hnd.map ψ.injective
  -- the strong Liouville theorem, then the splitting
  obtain ⟨ι, s, c, u, v', hdata, hv', heq⟩ := liouville_strong hE _ G hG
  obtain ⟨y, hy1, hy⟩ := liou_split_dep hB s c (fun i hi ↦ (hdata i hi).1) (gs.map mp) hgsE
    (terms.map mt) htermsE hndE u v'
    (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩)
    (hcf _ hv') (by rw [← hval]; exact heq) (mt w) (List.mem_map_of_mem hw)
    (by
      change lin (gs.map mp) w.1 ≠ 0
      rw [hlinE]
      exact (map_ne_zero_iff _ ψ.injective).mpr hw0)
  refine ⟨E, inferInstance, inferInstance, hcharE, ψ, hψd, y, hy1, ?_⟩
  simp only [hmt] at hy
  rw [hlinE] at hy
  exact hy

lemma sum_filter_ne {α : Type} (V : α → L) (q : α → Bool) (s : α)
    (hq : ∀ t, q t = true ↔ t ≠ s) : ∀ T : List α, T.Nodup → s ∈ T →
    (T.map V).sum = V s + ((T.filter q).map V).sum
  | [], _, hs => by cases hs
  | a :: T, hnd, hs => by
    obtain ⟨haT, hT⟩ := List.nodup_cons.mp hnd
    by_cases has : a = s
    · subst has
      have hqa : q a = false := by
        rcases hqa : q a with _ | _
        · rfl
        · exact absurd rfl ((hq a).mp hqa)
      have hall : T.filter q = T := List.filter_eq_self.mpr fun t ht ↦
        (hq t).mpr fun h ↦ haT (h ▸ ht)
      rw [List.filter_cons_of_neg (by simp [hqa]), hall, List.map_cons, List.sum_cons]
    · have hsT : s ∈ T := (List.mem_cons.mp hs).resolve_left fun h ↦ has h.symm
      rw [List.filter_cons_of_pos ((hq a).mpr has), List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, sum_filter_ne V q s hq T hT hsT]
      ring

set_option maxHeartbeats 1600000 in
-- the two terms merged on one monomial
/-- **Two terms of one character**: the Risch equation of the class, with an unknown constant. -/
theorem rde_of_class2 (x : L) (hx : x′ = 1) (gs : List (L × L)) (hgs : GenP x gs)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x {t | t ∈ gs.map Prod.fst} ∪ {c : L | c′ = 0}))
    (T : List (List ℤ × L)) (hT : ∀ t ∈ T, t.2 ∈ RX x) (hnd : (T.map Prod.fst).Nodup)
    (s s' : List ℤ × L) (hs : s ∈ T) (hs' : s' ∈ T) (hne : s' ≠ s)
    (hch : lin gs s'.1 = lin gs s.1) (hs0 : lin gs s.1 ≠ 0)
    (hoth : ∀ t ∈ T, t ≠ s → t ≠ s' → lin gs t.1 = lin gs s.1 →
      HasElementaryIntegral (termVal' gs t))
    (h : HasElementaryIntegral ((T.map (termVal' gs)).sum)) :
    ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : CharZero E) (ψ : L →+* E),
      (∀ a : L, (ψ a)′ = ψ a′) ∧ ∃ k y : E, k′ = 0 ∧ y ∈ Fl (ψ x) [] ∧
        y′ + ψ (lin gs s.1) * y = ψ s.2 + k * ψ s'.2 := by
  classical
  have hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := fun g hg ↦ ⟨(hgs g hg).1, (hgs g hg).2.1⟩
  have hm0 : ∀ v : List ℤ, mono gs v ≠ 0 := fun v ↦ mono_ne_zero' gs v fun g hg ↦ (hgs g hg).1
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
  have hT₃RX : ∀ t ∈ T₃, t.2 ∈ RX x := by
    intro t ht
    rw [hT₃] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [hMdef]
      exact add_mem (hT s hs) (mul_mem
        (Subfield.subset_closure (Set.mem_insert_of_mem _ hK')) (hT s' hs'))
    · exact hT t (hT₂m t (List.mem_filter.mp ht).1).1
  have hT₃nd : (T₃.map Prod.fst).Nodup := by
    rw [hT₃, List.map_cons]
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, ?_⟩
    · obtain ⟨t, ht, hts⟩ := List.mem_map.mp hm
      obtain ⟨-, htp⟩ := List.mem_filter.mp ht
      refine (hp t).mp htp ?_
      rw [hts, hMdef]
    · exact hnd.sublist ((List.filter_sublist.trans hT₂sub).map _)
  obtain ⟨G, c1, c2, c3, -, c5⟩ := exists_class_groups_S (RX x)
    (fun c hc ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ hc)) gs hgs2 T₃ hT₃RX hT₃nd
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
  obtain ⟨E, iF, iD, iC, ψ, hψd, y, hy1, hy⟩ := exists_rde_of_sum_poly x hx gs hgs gen G c2 c1 M
    hMG hM0 (by rw [c3]; exact hE3)
  refine ⟨E, iF, iD, iC, ψ, hψd, ψ K, y, by rw [hψd, hK', map_zero], hy1, ?_⟩
  rw [hMdef] at hy
  simp only [map_add, map_mul] at hy
  exact hy

end Rde

section Prde

variable {E : Type} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

open CPoly in
set_option maxHeartbeats 1600000 in
-- the fraction field `C(x)` of `C[x]` inside `E`
/-- **No constant makes the class elementary**: if the parametric Risch equation
`y′ + χ y = A₀/D − c A₁/D` (`χ ≠ 0` a polynomial) has no solution over the constants `R`, then
`y′ + χ y = A₀/D + k A₁/D` has no solution `y ∈ C(x)` for any constant `k` of `E`. -/
theorem no_rde_of_prde {R : Type} [Field R] [DecidableEq R] [CharZero R] (ι : R →+* E)
    (hι : ∀ r, (ι r)′ = 0) (x : E) (hx : x′ = 1) (Gn A₀ A₁ D : CPoly R)
    (hGn : toPoly Gn ≠ 0) (hD0 : toPoly D ≠ 0)
    (h : prdeRationalG Gn [1] A₀ A₁ D = none) (k y : E) (hk : k′ = 0) (hy : y ∈ Fl x [])
    (heq : y′ + eval₂ ι x (toPoly Gn) * y =
      eval₂ ι x (toPoly A₀) / eval₂ ι x (toPoly D) +
        k * (eval₂ ι x (toPoly A₁) / eval₂ ι x (toPoly D))) : False := by
  classical
  have htrx : Transcendental (constants E) x :=
    transcendental_of_deriv_ne_zero (fun _ ↦ rfl) (by rw [hx]; exact one_ne_zero)
  have hw : x′ = aeval x (1 : (constants E)[X]) := by rw [hx, map_one]
  let _ := algebraAdjoinSimple (F := constants E) x
  let _ : Differential (constants E)[X] := polynomialOfDeriv (1 : (constants E)[X])
  let _ : Differential (constants E)⟮x⟯ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple x 1 hw)
  have hFR : IsFractionRing (constants E)[X] (constants E)⟮x⟯ :=
    isFractionRing_adjoin_simple x htrx
  have hDA : DifferentialAlgebra (constants E)[X] (constants E)⟮x⟯ :=
    differentialAlgebra_adjoin_simple x 1 hw
  have hDd : ∀ P : (constants E)[X], P′ = derivative P := fun P ↦
    implicitDeriv_one_of_trivial (fun _ ↦ rfl) P
  obtain ⟨ιc, hιc⟩ : ∃ ιc : R →+* constants E, ∀ r, ((ιc r : constants E) : E) = ι r :=
    ⟨ι.codRestrict (constants E) hι, fun _ ↦ rfl⟩
  have hφ : ∀ Q : CPoly R, ((algebraMap (constants E)[X] (constants E)⟮x⟯
      ((toPoly Q).map ιc) : (constants E)⟮x⟯) : E) = eval₂ ι x (toPoly Q) := fun Q ↦ by
    rw [algebraMap_adjoinSimple, aeval_def, eval₂_map]
    have hcomp : (algebraMap (constants E) E).comp ιc = ι := RingHom.ext fun r ↦ hιc r
    rw [hcomp]
  obtain ⟨kc, hkc⟩ : ∃ kc : constants E, ((kc : constants E) : E) = k := ⟨⟨k, hk⟩, rfl⟩
  have hφk : ((algebraMap (constants E)[X] (constants E)⟮x⟯ (C (-kc)) : (constants E)⟮x⟯) : E) =
      -k := by
    rw [algebraMap_adjoinSimple, aeval_C, ← hkc]
    rfl
  have h1 : toPoly ([1] : CPoly R) = 1 := by simp [CPoly.toPoly]
  refine prdeRationalG_complete (K := (constants E)⟮x⟯) ιc hDd (G₁ := [1]) hD0 hGn
    (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact isCoprime_one_right)
    (by rw [h1]) (by rw [h1]; exact one_dvd _) (by rw [h1]; exact one_dvd _)
    (by rw [h1, natDegree_one]; exact Nat.succ_ne_zero _) h (-kc) ⟨y, hy⟩ ?_
  apply Subtype.ext
  have hφ1 : ((algebraMap (constants E)[X] (constants E)⟮x⟯
      (Polynomial.map ιc 1) : (constants E)⟮x⟯) : E) = 1 := by
    rw [Polynomial.map_one, map_one]
    rfl
  simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div,
    AddSubgroupClass.coe_sub, hφ, hφk, h1, hφ1, div_one]
  change y′ + eval₂ ι x (toPoly Gn) * y = _
  rw [heq]
  ring

end Prde

end XB

end Differential
