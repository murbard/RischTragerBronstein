import RischTragerBronstein.Algebraic.SupRed

/-!
# A modular rank test for the principality test

`supPrincipalC` over a field `K` solves linear systems over `K` (for a number field: polynomials
with growing rational coefficients). When `K` has a certified reduction `R` at a prime `p`
(`RedValid p R φ`, an embedding `φ : K → ℚ_p` inducing it), columns whose coefficients are
`p`-integral and whose reductions are independent over `𝔽_p` are independent over `K`
(`nullSearch_eq_none_of_modFull`): a relation over `K`, divided in `ℚ_p` by its coefficient of
largest norm, reduces to a non-trivial relation modulo `p`.

`prinTestK` is the principality test with this check first (`prinTestK_eq`).
-/

open Polynomial CPoly

namespace Sup

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [DecidableEq K]

/-- **The modular rank test**: the coefficients are `p`-integral and the reduced columns are
independent over `𝔽_p`. -/
def modFull (R : RedFns p K) (cols : List (CPoly K)) : Bool :=
  cols.all (fun v ↦ v.all R.ok) && rankFull cols.length (cols.map fun v ↦ v.map R.red)

lemma coeff_lcombS_sum {F S : Type*} [Field F] [DecidableEq F] [Field S] (φ : F →+* S)
    (cs : List S) (vs : List (CPoly F)) (h : cs.length = vs.length) (d : ℕ) :
    (lcombS φ cs vs).coeff d =
      ∑ k ∈ Finset.range vs.length, cs.getD k 0 * φ ((vs.getD k []).getD d 0) := by
  rw [lcombS_eq_sum φ cs vs h, Polynomial.finsetSum_coeff]
  simp [coeff_C_mul, coeff_map, coeff_toPoly]

/-- **Columns independent modulo `p` are independent**: `nullSearch` has no answer. -/
theorem nullSearch_eq_none_of_modFull (R : RedFns p K) (φ : K →+* ℚ_[p]) (hR : RedValid p R φ)
    (cols : List (CPoly K)) (h : modFull R cols = true) : nullSearch cols = none := by
  classical
  simp only [modFull, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hok, hrk⟩ := h
  by_contra hne
  obtain ⟨⟨j, cs⟩, hjc⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hj, hlen, hone, hrel⟩ := nullSearch_sound cols hjc
  set c := cs.set j 1 with hc
  set L := cols.length with hL
  -- the relation, coefficientwise
  have hrelK : ∀ d, ∑ k ∈ Finset.range L, c.getD k 0 * (cols.getD k []).getD d 0 = 0 := by
    intro d
    have := congrArg (fun P ↦ P.coeff d) hrel
    simpa only [coeff_lcombS_sum (RingHom.id K) c cols hlen d, RingHom.id_apply,
      coeff_zero] using this
  -- a coefficient of largest norm in `ℚ_p`
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image (Finset.range L)
    (fun i ↦ ‖φ (c.getD i 0)‖) ⟨j, Finset.mem_range.mpr hj⟩
  have hk0 : φ (c.getD k 0) ≠ 0 := by
    intro h0
    have := hkmax j (Finset.mem_range.mpr hj)
    rw [hone, map_one, h0, norm_zero, norm_one] at this
    norm_num at this
  set w := φ (c.getD k 0) with hw
  have hzle : ∀ i ∈ Finset.range L, ‖φ (c.getD i 0) / w‖ ≤ 1 := by
    intro i hi
    rw [norm_div, div_le_one (norm_pos_iff.mpr hk0)]
    exact hkmax i hi
  have hzle' : ∀ i, ‖(if i < L then φ (c.getD i 0) / w else 0)‖ ≤ 1 := by
    intro i
    split_ifs with hi
    · exact hzle i (Finset.mem_range.mpr hi)
    · simp
  let z : ℕ → ℤ_[p] := fun i ↦ ⟨_, hzle' i⟩
  have hz : ∀ i < L, algebraMap ℤ_[p] ℚ_[p] (z i) = φ (c.getD i 0) / w := fun i hi ↦ by
    change (if i < L then φ (c.getD i 0) / w else 0) = _
    simp only [hi, ↓reduceIte]
  -- the entries of the columns, lifted to `ℤ_p`
  have hmap : ∀ i, (cols.map fun v ↦ v.map R.red).getD i [] = (cols.getD i []).map R.red := by
    intro i
    by_cases hi : i < L
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
    · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]
      rfl
  have hent : ∀ i d, ∃ a : ℤ_[p], φ ((cols.getD i []).getD d 0) = algebraMap ℤ_[p] ℚ_[p] a ∧
      PadicInt.toZMod a = ((cols.map fun v ↦ v.map R.red).getD i []).getD d 0 := by
    intro i d
    rw [hmap]
    by_cases hd : d < (cols.getD i []).length
    · have hi : i < L := by
        by_contra hi
        rw [List.getD_eq_default _ _ (by omega)] at hd
        simp at hd
      have hmem : cols.getD i [] ∈ cols := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      obtain ⟨a, ha, har⟩ := hR _ (hok _ hmem _ (List.getElem_mem hd))
      refine ⟨a, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ hd]; exact ha
      · rw [har, List.getD_eq_getElem ((cols.getD i []).map R.red) 0 (by simpa using hd),
          List.getElem_map]
    · refine ⟨0, ?_, ?_⟩
      · rw [List.getD_eq_default _ _ (by omega)]; simp
      · rw [map_zero, List.getD_eq_default ((cols.getD i []).map R.red) 0 (by simpa using hd)]
  choose a ha har using hent
  -- the relation modulo `p`
  set e : List (ZMod p) := (List.range L).map fun i ↦ PadicInt.toZMod (z i) with he
  have hsumZ : ∀ d, ∑ i ∈ Finset.range L, z i * a i d = 0 := by
    intro d
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_sum, map_zero]
    calc ∑ i ∈ Finset.range L, algebraMap ℤ_[p] ℚ_[p] (z i * a i d)
        = ∑ i ∈ Finset.range L, w⁻¹ * φ (c.getD i 0 * (cols.getD i []).getD d 0) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [map_mul, hz i (Finset.mem_range.mp hi), ← ha, map_mul]
          ring
      _ = w⁻¹ * φ (∑ i ∈ Finset.range L, c.getD i 0 * (cols.getD i []).getD d 0) := by
          rw [map_sum, Finset.mul_sum]
      _ = 0 := by rw [hrelK d, map_zero, mul_zero]
  have hrelZ : lcombS (RingHom.id (ZMod p)) e (cols.map fun v ↦ v.map R.red) = 0 := by
    ext d
    rw [coeff_lcombS_sum (RingHom.id (ZMod p)) e _ (by simp [he, hL]) d, coeff_zero, List.length_map]
    calc ∑ i ∈ Finset.range L, e.getD i 0 *
          (RingHom.id (ZMod p)) (((cols.map fun v ↦ v.map R.red).getD i []).getD d 0)
        = ∑ i ∈ Finset.range L, PadicInt.toZMod (z i * a i d) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          rw [RingHom.id_apply, ← har, map_mul]
          congr 1
          simp [he, hi']
      _ = 0 := by rw [← map_sum, hsumZ d, map_zero]
  have hall := rankFull_indep (F := ZMod p) _ _ hrk e (by simp [he, hL]) hrelZ
  have hzk : z k = 1 := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [hz k (Finset.mem_range.mp hk), map_one, div_self hk0]
  have hmem : PadicInt.toZMod (z k) ∈ e := by
    rw [he, List.mem_map]
    exact ⟨k, List.mem_range.mpr (Finset.mem_range.mp hk), rfl⟩
  have := hall _ hmem
  rw [hzk, map_one] at this
  exact one_ne_zero this

/-- **The principality test with the modular rank test first** (at two certified reductions). -/
def prinTestK {q : ℕ} [Fact q.Prime] (Rp : RedFns p K) (Rq : RedFns q K) (f : CPoly K)
    (n d : ℕ) (Γ : List (K × K × ℕ)) (M : ℕ) : Bool :=
  let cols := colsNH f n d Γ M
  if modFull Rp cols || modFull Rq cols then false else (nullSearch cols).isSome

theorem prinTestK_eq {q : ℕ} [Fact q.Prime] (Rp : RedFns p K) (φp : K →+* ℚ_[p])
    (hRp : RedValid p Rp φp) (Rq : RedFns q K) (φq : K →+* ℚ_[q]) (hRq : RedValid q Rq φq)
    (f : CPoly K) (n d : ℕ) (Γ : List (K × K × ℕ)) (M : ℕ) :
    prinTestK Rp Rq f n d Γ M = (supPrincipalC f n d Γ M).isSome := by
  unfold prinTestK supPrincipalC
  simp only [colsNH_eq]
  split_ifs with h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [nullSearch_eq_none_of_modFull Rp φp hRp _ h]; rfl
    · rw [nullSearch_eq_none_of_modFull Rq φq hRq _ h]; rfl
  · rfl

end Sup
