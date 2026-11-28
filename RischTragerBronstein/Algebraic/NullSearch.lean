import RischTragerBronstein.Jacobian.PrincipalTest

/-!
# Searching for a non-zero kernel vector

`nullSearch cols`: a non-trivial linear relation `∑ cᵢ colᵢ = 0` among computable polynomials,
normalised to `c_j = 1`, by `linSolve` on the other columns.

* `nullSearch_sound`: an answer is a relation with `c_j = 1`;
* `nullSearch_complete`: if a non-trivial relation exists over an extension field, the search
  answers.
-/

open Polynomial CPoly

namespace Sup

variable {F : Type*} [Field F] [DecidableEq F]

/-- The search. -/
def nullSearch (cols : List (CPoly F)) : Option (ℕ × List F) :=
  (List.range cols.length).findSome? fun j ↦
    (linSolve (cols.set j []) (neg (cols.getD j []))).map fun cs ↦ (j, cs)

/-- **Soundness**: the full coefficient vector `cs.set j 1` is a relation. -/
theorem nullSearch_sound (cols : List (CPoly F)) {j : ℕ} {cs : List F}
    (h : nullSearch cols = some (j, cs)) :
    j < cols.length ∧ (cs.set j 1).length = cols.length ∧ (cs.set j 1).getD j 0 = 1 ∧
      lcombS (RingHom.id F) (cs.set j 1) cols = 0 := by
  classical
  obtain ⟨j', hj', hjs⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨cs', hcs', he⟩ := Option.map_eq_some_iff.mp hjs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hjA : j' < cols.length := List.mem_range.mp hj'
  obtain ⟨hlen, hlc⟩ := linSolve_sound _ _ _ hcs'
  rw [List.length_set] at hlen
  refine ⟨hjA, by simp [hlen], ?_, ?_⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set, hlen, hjA]
  · rw [Jac.lcombS_set (RingHom.id F) cs' cols j' 1 hlen hjA, Jac.lcombS_id, hlc]
    simp

/-- **Completeness over extension fields.** -/
theorem nullSearch_complete {S : Type*} [Field S] (φ : F →+* S) (cols : List (CPoly F))
    (cL : List S) (hcL : cL.length = cols.length) (hnz : ∃ j < cols.length, cL.getD j 0 ≠ 0)
    (h0 : lcombS φ cL cols = 0) : nullSearch cols ≠ none := by
  classical
  obtain ⟨j, hj, hcj⟩ := hnz
  set c := cL.getD j 0
  set cL' := cL.map (c⁻¹ * ·)
  have h0' : lcombS φ cL' cols = 0 := by rw [lcombS_mapMul, h0, mul_zero]
  have hcj' : cL'.getD j 0 = 1 := by
    simp only [cL', List.getD_eq_getElem?_getD, List.getElem?_map]
    have : j < cL.length := by rw [hcL]; exact hj
    rw [List.getElem?_eq_getElem this]
    simp only [Option.map_some, Option.getD_some]
    have hc : cL[j] = c := by simp [c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    rw [hc, inv_mul_cancel₀ hcj]
  have hlin : linSolve (cols.set j []) (neg (cols.getD j [])) ≠ none := by
    refine linSolve_complete_map φ _ _ (cL'.set j 0) (by simp [cL', hcL]) ?_
    have hss : cL'.set j 1 = cL' := by
      apply List.ext_getElem (by simp)
      intro m h1 h2
      rw [List.getElem_set]
      split_ifs with hm
      · subst hm
        have := hcj'
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at this
        exact this.symm
      · rfl
    have e1 := Jac.lcombS_set φ cL' cols j 1 (by simp [cL', hcL]) hj
    rw [hss, h0', C_1, one_mul] at e1
    have hz : lcombS φ (cL'.set j 0) (cols.set j []) = lcombS φ cL' (cols.set j []) := by
      have := Jac.lcombS_set φ cL' (cols.set j []) j 0 (by simp [cL', hcL]) (by simp [hj])
      rw [this, List.set_set]
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, hj]
    rw [hz, toPoly_neg, Polynomial.map_neg]
    linear_combination -e1
  intro hnone
  rw [nullSearch, List.findSome?_eq_none_iff] at hnone
  have := hnone j (List.mem_range.mpr hj)
  exact hlin (Option.map_eq_none_iff.mp this)

/-! ### Full column rank by one elimination

`nullSearch` solves one linear system per column, so without a relation — the usual case of a
divisor that is not principal — it makes as many eliminations as there are columns. One
elimination shows that the columns are independent (`rankFull`); then `nullSearch` is `none`
(`nullSearch_eq_none_of_rankFull`), and `nullSearch_eq_nullSearchF` makes this test the first
step of the compiled code of `nullSearch`. -/

/-- **Full column rank**, by one elimination. -/
def rankFull : ℕ → List (CPoly F) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, v :: vs =>
    if isZero v then false
    else rankFull n (vs.map (elim v ((trim v).length - 1) (lead (trim v))))

lemma sum_zipWith_zero_left (g : CPoly F → F) : ∀ (cs : List F) (vs : List (CPoly F)),
    (∀ c ∈ cs, c = 0) → (List.zipWith (fun c u ↦ c * g u) cs vs).sum = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | c :: cs, u :: us, h => by
    rw [List.zipWith_cons_cons, List.sum_cons, h c (List.mem_cons_self ..), zero_mul, zero_add]
    exact sum_zipWith_zero_left g cs us (fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc'))

/-- Columns of full rank have no relation. -/
lemma rankFull_indep : ∀ (n : ℕ) (cols : List (CPoly F)), rankFull n cols = true →
    ∀ cs : List F, cs.length = cols.length → lcombS (RingHom.id F) cs cols = 0 →
      ∀ c ∈ cs, c = 0
  | _, [], _, cs, hl, _, c, hc => by
    have h0 : cs = [] := List.length_eq_zero_iff.mp hl
    rw [h0] at hc
    cases hc
  | 0, _ :: _, h, _, _, _, _, _ => by
    simp [rankFull] at h
  | n + 1, v :: vs, _, [], hl, _, _, _ => by simp at hl
  | n + 1, v :: vs, h, c₀ :: cs, hl, h0, c, hc => by
    rw [rankFull] at h
    split_ifs at h with hz
    have hl' : cs.length = vs.length := by simpa using hl
    have hvne : trim v ≠ [] := fun h1 ↦ hz ((isZero_iff _).mpr ((trim_eq_nil_iff v).mp h1))
    obtain ⟨-, hvd, hlc0⟩ := natDegree_toPoly_of_trim_ne_nil hvne
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (trim v).length - 1 := ⟨_, rfl⟩
    obtain ⟨lc, hlc⟩ : ∃ lc : F, lc = lead (trim v) := ⟨_, rfl⟩
    rw [← hd, ← hlc] at h hvd
    rw [← hlc] at hlc0
    obtain ⟨σ, hσ⟩ : ∃ σ : F,
        σ = (List.zipWith (fun c u ↦ c * (RingHom.id F) (u.getD d 0 / lc)) cs vs).sum := ⟨_, rfl⟩
    have h0' : C c₀ * (toPoly v).map (RingHom.id F) + lcombS (RingHom.id F) cs vs = 0 := h0
    have h1 : lcombS (RingHom.id F) cs vs = -(C c₀ * (toPoly v).map (RingHom.id F)) := by
      linear_combination h0'
    have hred : lcombS (RingHom.id F) cs (vs.map (elim v d lc)) =
        -(C (c₀ + σ) * (toPoly v).map (RingHom.id F)) := by
      rw [lcombS_elim, ← hσ, h1, C_add]
      ring
    have hco := congrArg (fun P : F[X] ↦ P.coeff d) hred
    simp only [coeff_lcombS_elim (RingHom.id F) hvd hlc0, coeff_neg, coeff_C_mul, coeff_map,
      hvd, RingHom.id_apply] at hco
    have hκ : c₀ + σ = 0 := by
      have h2 : (c₀ + σ) * lc = 0 := by linear_combination hco
      exact (mul_eq_zero.mp h2).resolve_right hlc0
    rw [hκ, C_0, zero_mul, neg_zero] at hred
    have ih := rankFull_indep n (vs.map (elim v d lc)) h cs
      (by rw [List.length_map]; exact hl') hred
    have hσ0 : σ = 0 := by
      rw [hσ]
      exact sum_zipWith_zero_left (fun u ↦ (RingHom.id F) (u.getD d 0 / lc)) cs vs ih
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [hσ0, add_zero] at hκ
      exact hκ
    · exact ih c hc'

/-- With full column rank the search has no answer. -/
lemma nullSearch_eq_none_of_rankFull (cols : List (CPoly F))
    (h : rankFull cols.length cols = true) : nullSearch cols = none := by
  by_contra hne
  obtain ⟨⟨j, cs⟩, hjc⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hj, hlen, hone, hrel⟩ := nullSearch_sound cols hjc
  have hjl : j < (cs.set j 1).length := by rw [hlen]; exact hj
  have hm : (cs.set j 1)[j] ∈ cs.set j 1 := List.getElem_mem hjl
  have h1 := rankFull_indep _ cols h (cs.set j 1) hlen hrel _ hm
  rw [List.getD_eq_getElem _ _ hjl] at hone
  rw [hone] at h1
  exact one_ne_zero h1

/-- `nullSearch`, the rank test first. -/
def nullSearchF (cols : List (CPoly F)) : Option (ℕ × List F) :=
  if rankFull cols.length cols then none else nullSearch cols

@[csimp] theorem nullSearch_eq_nullSearchF : @nullSearch = @nullSearchF := by
  funext F _ _ cols
  unfold nullSearchF
  split_ifs with h
  · exact nullSearch_eq_none_of_rankFull cols h
  · rfl

end Sup
