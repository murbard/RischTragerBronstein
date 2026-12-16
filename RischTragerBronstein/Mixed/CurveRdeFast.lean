import RischTragerBronstein.Mixed.CurveRdeL

/-!
# Checked common denominators for the parametric Risch equation on a curve

The existing curve solver clears denominators by their product. Repeated factors can then
inflate every column of its linear system. `scaledWsLcm` proposes a common multiple using
polynomial gcds, checks exact divisibility, and falls back to the product if the check fails.

`curveRdeFastG` solves the resulting smaller system. `curveRdeFastL` and `curveRdeFast` use
it with the existing denominator and degree bounds. Their soundness and completeness
theorems hold over arbitrary constant-field extensions, as for the existing solvers.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves

open CPoly Sup

section FastCurveRde

variable (Fc : BPoly ℚ)

/-- Monic gcd of two polynomials in `ℚ[X]` (`CPoly ℚ`). -/
def cpolyGcdM (p q : CPoly ℚ) : CPoly ℚ :=
  let g := trim (egcd p q).1
  if isZero g then [] else CPoly.smul (lead g)⁻¹ g

/-- Candidate `lcm` of two polynomials in `ℚ[X]`. -/
def cpolyLcm2 (p q : CPoly ℚ) : CPoly ℚ :=
  let p' := trim p
  let q' := trim q
  if isZero p' || isZero q' then []
  else
    let g := cpolyGcdM p' q'
    if isZero g then [] else trim (CPoly.mul (divMod p' g).1 q')

/-- Candidate `lcm` of a list of nonzero `ℚ[X]` denominators. -/
def cpolyLcmList : List (CPoly ℚ) → CPoly ℚ
  | [] => [1]
  | q :: qs => cpolyLcm2 q (cpolyLcmList qs)

/-- Numerators scaled to a checked common multiple `L` of `fr.map Prod.snd` (falling back to
`scaledWs` if any division is non-exact). -/
def scaledWsLcm (fr : List (BPoly ℚ × CPoly ℚ)) : CPoly ℚ × List (BPoly ℚ) :=
  let L := cpolyLcmList (fr.map Prod.snd)
  let ok := !isZero L && fr.all fun p ↦
    !isZero p.2 && isZero (CPoly.sub L (CPoly.mul p.2 (divMod L p.2).1))
  if ok then (L, fr.map fun p ↦ p.1.map (CPoly.mul (divMod L p.2).1))
  else (prodQs fr, scaledWs fr)

/-- Columns of the curve RDE linear system scaled by `lcm` instead of `prodQs`. -/
def rdeColsFastG (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) : List (CPoly ℚ) :=
  let bs := bcodes den (cvN Fc) Eb
  let fr := ((bs.map (rdeOpF Fc fc)) ++ ws.map (GPoly.neg xOps)).map fun a ↦ fracOf (cvRed Fc a)
  let Vs := (scaledWsLcm fr).2
  Vs.map fun V ↦ flatV V (maxLenB Vs)

/-- **Fast `lcm`-scaled generic parametric Risch solver on the curve `Fc`.** -/
def curveRdeFastG (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) : List (List ℚ × GPoly (GFrac ℚ)) :=
  (nullBasis (rdeColsFastG Fc fc den Eb ws)).map (rdeOutG Fc den Eb ws)

/-- **Fast `lcm`-scaled parametric Risch solver on `Fc` with logarithmic potential.** -/
def curveRdeFastL (h : GPoly (GFrac ℚ)) (logs : List (ℚ × GPoly (GFrac ℚ)))
    (ws : List (GPoly (GFrac ℚ))) : List (List ℚ × GPoly (GFrac ℚ)) :=
  curveRdeFastG Fc (fcodeL Fc h logs) (denL Fc logs ws) (EL Fc logs ws) ws

/-- **Fast `lcm`-scaled parametric Risch solver on `Fc` for `z′ + h′ z = ∑ βⱼ wⱼ`.** -/
def curveRdeFast (h : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    List (List ℚ × GPoly (GFrac ℚ)) :=
  curveRdeFastL Fc h [] ws

end FastCurveRde

section FastCurveRdeProofs

lemma curveRdeFastG_length (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) :
    ∀ r ∈ curveRdeFastG Fc fc den Eb ws, r.1.length = ws.length := by
  intro r hr
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
  simp [rdeOutG]

lemma scaledWsLcm_length (fr : List (BPoly ℚ × CPoly ℚ)) :
    (scaledWsLcm fr).2.length = fr.length := by
  unfold scaledWsLcm
  dsimp only
  split_ifs
  · exact List.length_map _
  · exact length_scaledWs fr

lemma scaledWsLcm_entry_length (fr : List (BPoly ℚ × CPoly ℚ)) (k : ℕ) (hk : k < fr.length) :
    ((scaledWsLcm fr).2.getD k []).length ≤ (fr.getD k ([], [])).1.length := by
  unfold scaledWsLcm
  dsimp only
  split_ifs with hok
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      List.getD_eq_getElem _ _ hk, List.length_map]
  · rw [length_getD_scaledWs fr k hk]

lemma scaledWsLcm_ne_zero (fr : List (BPoly ℚ × CPoly ℚ))
    (hfr : ∀ p ∈ fr, toPoly p.2 ≠ 0) :
    toPoly (scaledWsLcm fr).1 ≠ 0 := by
  unfold scaledWsLcm
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    intro h0
    rw [← isZero_iff] at h0
    rw [h0] at hok
    exact Bool.noConfusion hok.1
  · exact prodQs_ne_zero fr hfr

/-- Cross-multiplied identity relating each column of `scaledWsLcm fr` to `scaledWs fr`:
`C(toPoly L) * toB (scaledWs_k) = C(toPoly P) * toB (scaledWsLcm_k)`. -/
lemma scaledWsLcm_cross (fr : List (BPoly ℚ × CPoly ℚ))
    (hfr : ∀ p ∈ fr, toPoly p.2 ≠ 0) (k : ℕ) (hk : k < fr.length) :
    Polynomial.C (toPoly (scaledWsLcm fr).1) * toB ((scaledWs fr).getD k []) =
      Polynomial.C (toPoly (prodQs fr)) * toB ((scaledWsLcm fr).2.getD k []) := by
  have hsp := scaledWs_spec fr k hk
  unfold scaledWsLcm
  dsimp only
  split_ifs with hok
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
    set L := cpolyLcmList (fr.map Prod.snd)
    have hmem : fr[k] ∈ fr := List.getElem_mem hk
    have hpk := hok.2 fr[k] hmem
    have hL : toPoly L = toPoly fr[k].2 * toPoly (divMod L fr[k].2).1 := by
      have h0 := (isZero_iff _).mp hpk.2
      rw [toPoly_sub, toPoly_mul, sub_eq_zero] at h0
      exact h0
    have hQ0 : (Polynomial.C (toPoly fr[k].2) : ℚ[X][X]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (hfr fr[k] hmem)
    rw [List.getD_eq_getElem (fr.map _) [] (by simpa using hk), List.getElem_map, toB_map_mul]
    rw [List.getD_eq_getElem fr ([], []) hk] at hsp
    apply mul_right_cancel₀ hQ0
    calc Polynomial.C (toPoly L) * toB ((scaledWs fr).getD k []) * Polynomial.C (toPoly fr[k].2)
        = Polynomial.C (toPoly L) * (toB ((scaledWs fr).getD k []) * Polynomial.C (toPoly fr[k].2)) := by
          ring
      _ = Polynomial.C (toPoly L) * (toB fr[k].1 * Polynomial.C (toPoly (prodQs fr))) := by
          rw [hsp]; ring
      _ = Polynomial.C (toPoly (prodQs fr)) *
          (toB fr[k].1 * (Polynomial.C (toPoly (divMod L fr[k].2).1) *
            Polynomial.C (toPoly fr[k].2))) := by
          rw [← Polynomial.C_mul, mul_comm (toPoly (divMod L fr[k].2).1), ← hL]; ring
      _ = _ := by ring
  · ring

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
variable (hC : ∀ c : Kc, c′ = 0) (S : CurveData Kc E) (hx : S.x′ = 1) (Fc : BPoly ℚ)
  (hSF : S.F = (toB Fc).map (mapRingHom (algebraMap ℚ Kc)))

lemma evRH_scaledLcm (codes : List (GPoly (GFrac ℚ))) (k : ℕ) (hk : k < codes.length) :
    evRH S (toB ((scaledWsLcm (codes.map fun a ↦ fracOf (cvRed Fc a))).2.getD k [])) =
      evRH S (Polynomial.C (toPoly (scaledWsLcm (codes.map fun a ↦ fracOf (cvRed Fc a))).1)) *
        (cM hC S hx Fc hSF).sem (codes.getD k []) := by
  set fr := codes.map fun a ↦ fracOf (cvRed Fc a) with hfr
  have hk' : k < fr.length := by simpa [hfr] using hk
  have hfr0 : ∀ p ∈ fr, toPoly p.2 ≠ 0 := fun p hp ↦ by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    exact codeQ_ne_zero _
  have hcr := congrArg (evRH S) (scaledWsLcm_cross fr hfr0 k hk')
  rw [map_mul, map_mul, evRH_scaled hC S hx Fc hSF codes k hk] at hcr
  have hP0 : evRH S (Polynomial.C (toPoly (prodQs fr))) ≠ 0 := by
    rw [evRH_C]
    exact aeval_x_ne_zero' S _ ((Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr
      (prodQs_ne_zero fr hfr0))
  apply mul_left_cancel₀ hP0
  linear_combination -hcr

/-- **Soundness of `curveRdeFastG`.** -/
theorem curveRdeFastG_sound (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) :
    ∀ r ∈ curveRdeFastG Fc fc den Eb ws,
      ((cM hC S hx Fc hSF).sem r.2)′ +
        (cM hC S hx Fc hSF).sem fc * (cM hC S hx Fc hSF).sem r.2 =
      ∑ j ∈ Finset.range ws.length,
        ((r.1.getD j 0 : ℚ) : E) * (cM hC S hx Fc hSF).sem (ws.getD j []) := by
  intro r hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  set n := cvN Fc
  set bs := bcodes den n Eb with hbs
  set codes := bs.map (rdeOpF Fc fc) ++ ws.map (GPoly.neg xOps) with hcodes
  set fr := codes.map fun a ↦ fracOf (cvRed Fc a) with hfr
  set Vs := (scaledWsLcm fr).2 with hVs
  have hcols : rdeColsFastG Fc fc den Eb ws = Vs.map fun V ↦ flatV V (maxLenB Vs) := rfl
  have hbl : bs.length = n * (Eb + 1) := length_bcodes den Eb n
  have hcl : codes.length = n * (Eb + 1) + ws.length := by simp [hcodes, hbl]
  have hVl : Vs.length = codes.length := by rw [hVs, scaledWsLcm_length, hfr, List.length_map]
  have hm : ∀ V ∈ Vs, V.length ≤ S.F.natDegree := by
    intro V hV
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hV
    have hkc : k < codes.length := by rwa [hVl] at hk
    have hkf : k < fr.length := by rw [hfr, List.length_map]; exact hkc
    rw [← List.getD_eq_getElem _ [] hk]
    refine (scaledWsLcm_entry_length fr k hkf).trans ?_
    rw [hfr, List.getD_eq_getElem _ _ hkf, List.getElem_map, fracOf, length_codeW]
    exact length_cvRed hC S hx Fc hSF _
  have hrel := rel_bivariate Vs _ hm u (by rw [← hcols]; exact nullBasis_sound _ u hu)
  have hev := congrArg (evRH S) hrel
  rw [map_sum, map_zero] at hev
  have hfr0 : ∀ p ∈ fr, toPoly p.2 ≠ 0 := fun p hp ↦ by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    exact codeQ_ne_zero _
  have hDall : evRH S (Polynomial.C (toPoly (scaledWsLcm fr).1)) ≠ 0 := by
    rw [evRH_C]
    exact aeval_x_ne_zero' S _ ((Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr
      (scaledWsLcm_ne_zero fr hfr0))
  have hsum : ∑ k ∈ Finset.range codes.length,
      ((u.getD k 0 : ℚ) : E) * (cM hC S hx Fc hSF).sem (codes.getD k []) = 0 := by
    apply mul_left_cancel₀ hDall
    rw [mul_zero, ← hev, Finset.mul_sum, hVl]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [map_mul, evRH_scaledLcm hC S hx Fc hSF codes k (Finset.mem_range.mp hk)]
    have hq : evRH S (Polynomial.C (Polynomial.C (u.getD k 0))) = ((u.getD k 0 : ℚ) : E) := by
      simp [evRH]
    rw [hq]; ring
  rw [hcl, Finset.sum_range_add, sum_range_mul_succ] at hsum
  have hA : ∀ i ∈ Finset.range n, ∀ e ∈ Finset.range (Eb + 1),
      codes.getD (i * (Eb + 1) + e) [] = rdeOpF Fc fc (bcode den i e) := fun i hi e he ↦ by
    have hi' := Finset.mem_range.mp hi
    have he' := Finset.mem_range.mp he
    have hk : i * (Eb + 1) + e < bs.length := by rw [hbl]; nlinarith
    rw [hcodes, List.getD_append _ _ _ _ (by simpa using hk),
      List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      ← List.getD_eq_getElem _ [] hk, hbs, getD_bcodes den Eb n i e hi' (by omega)]
  have hB : ∀ j ∈ Finset.range ws.length,
      codes.getD (n * (Eb + 1) + j) [] = GPoly.neg xOps (ws.getD j []) := fun j hj ↦ by
    have hj' := Finset.mem_range.mp hj
    rw [hcodes, List.getD_append_right _ _ _ _ (by simp [hbl]), List.length_map, hbl,
      Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
      ← List.getD_eq_getElem _ [] hj']
  have e1 : ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
      ((u.getD (i * (Eb + 1) + e) 0 : ℚ) : E) *
        (cM hC S hx Fc hSF).sem (codes.getD (i * (Eb + 1) + e) []) =
      ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
      ((u.getD (i * (Eb + 1) + e) 0 : ℚ) : E) *
        (cM hC S hx Fc hSF).sem (rdeOpF Fc fc (bcode den i e)) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun e he ↦ by rw [hA i hi e he]
  have e2 : ∑ j ∈ Finset.range ws.length,
      ((u.getD (n * (Eb + 1) + j) 0 : ℚ) : E) *
        (cM hC S hx Fc hSF).sem (codes.getD (n * (Eb + 1) + j) []) =
      ∑ j ∈ Finset.range ws.length,
      ((u.getD (n * (Eb + 1) + j) 0 : ℚ) : E) *
        (cM hC S hx Fc hSF).sem (GPoly.neg xOps (ws.getD j [])) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hB j hj]
  rw [e1, e2] at hsum
  simp only [sem_rdeOpF hC S hx Fc hSF fc, sem_negCode hC S hx Fc hSF, mul_neg,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hsum
  show ((cM hC S hx Fc hSF).sem ((List.range n).map fun i ↦ ((List.range (Eb + 1)).map fun e ↦
      u.getD (i * (Eb + 1) + e) 0, den)))′ +
    (cM hC S hx Fc hSF).sem fc * (cM hC S hx Fc hSF).sem ((List.range n).map fun i ↦
      ((List.range (Eb + 1)).map fun e ↦ u.getD (i * (Eb + 1) + e) 0, den)) = _
  rw [sem_zcode hC S hx Fc hSF]
  simp only [map_sum, Derivation.leibniz, deriv_ratCast hC, smul_eq_mul, mul_zero, add_zero,
    Finset.mul_sum]
  have e3 : ∑ j ∈ Finset.range ws.length,
      ((((List.range ws.length).map fun j ↦ u.getD (n * (Eb + 1) + j) 0).getD j 0 : ℚ) : E) *
        (cM hC S hx Fc hSF).sem (ws.getD j []) =
      ∑ j ∈ Finset.range ws.length, ((u.getD (n * (Eb + 1) + j) 0 : ℚ) : E) *
        (cM hC S hx Fc hSF).sem (ws.getD j []) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.mp hj), List.getElem_map,
        List.getElem_range]
  change _ = ∑ j ∈ Finset.range ws.length,
    ((((List.range ws.length).map fun j ↦ u.getD (n * (Eb + 1) + j) 0).getD j 0 : ℚ) : E) *
      (cM hC S hx Fc hSF).sem (ws.getD j [])
  rw [e3, ← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A relation among code values induces a relation among `scaledWsLcm` flattened columns. -/
lemma lcombS_zero_of_values_lcm (codes : List (GPoly (GFrac ℚ))) (cv : List Kc)
    (hcv : cv.length = codes.length)
    (hsum : ∑ k ∈ Finset.range codes.length,
      algebraMap Kc E (cv.getD k 0) * (cM hC S hx Fc hSF).sem (codes.getD k []) = 0) :
    lcombS (algebraMap ℚ Kc) cv
      ((scaledWsLcm (codes.map fun a ↦ fracOf (cvRed Fc a))).2.map fun V ↦
        flatV V (maxLenB (scaledWsLcm (codes.map fun a ↦ fracOf (cvRed Fc a))).2)) = 0 := by
  set fr := codes.map fun a ↦ fracOf (cvRed Fc a) with hfr
  set Vs := (scaledWsLcm fr).2 with hVs
  set m := S.F.natDegree
  set b := maxLenB Vs
  have hVl : Vs.length = codes.length := by rw [hVs, scaledWsLcm_length, hfr, List.length_map]
  have hm : ∀ V ∈ Vs, V.length ≤ m := by
    intro V hV
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hV
    have hkc : k < codes.length := by rwa [hVl] at hk
    have hkf : k < fr.length := by rw [hfr, List.length_map]; exact hkc
    rw [← List.getD_eq_getElem _ [] hk]
    refine (scaledWsLcm_entry_length fr k hkf).trans ?_
    rw [hfr, List.getD_eq_getElem _ _ (by simpa using hkc), List.getElem_map, fracOf, length_codeW]
    exact length_cvRed hC S hx Fc hSF _
  have hmpos : 0 < m := natDegree_F_pos' S
  set G : Kc[X][X] := ∑ k ∈ Finset.range Vs.length,
    Polynomial.C (Polynomial.C (cv.getD k 0)) *
      (toB (Vs.getD k [])).map (mapRingHom (algebraMap ℚ Kc)) with hG
  have hGev : S.evXY G = 0 := by
    rw [hG, evXY_sum_CC]
    have : ∑ k ∈ Finset.range Vs.length, algebraMap Kc E (cv.getD k 0) *
        S.evXY ((toB (Vs.getD k [])).map (mapRingHom (algebraMap ℚ Kc))) =
      evRH S (Polynomial.C (toPoly (scaledWsLcm fr).1)) * ∑ k ∈ Finset.range codes.length,
        algebraMap Kc E (cv.getD k 0) * (cM hC S hx Fc hSF).sem (codes.getD k []) := by
      rw [Finset.mul_sum, hVl]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← evRH_eq_evXY, evRH_scaledLcm hC S hx Fc hSF codes k (Finset.mem_range.mp hk)]
      ring
    rw [this, hsum, mul_zero]
  have hGdeg : G.natDegree < m := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := m - 1) fun k hk ↦ ?_) (by omega)
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
    have hk' := Finset.mem_range.mp hk
    have hV : Vs.getD k [] ∈ Vs := by
      rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
    have := natDegree_toB_le (Vs.getD k [])
    have := hm _ hV
    omega
  have hG0 : G = 0 := S.irr G hGdeg hGev
  rw [lcombS_eq_range _ cv _ (by rw [List.length_map, hVl, hcv]), List.length_map]
  have hcol : ∀ k ∈ Finset.range Vs.length,
      Polynomial.C (cv.getD k 0) *
        (toPoly ((Vs.map fun V ↦ flatV V b).getD k [])).map (algebraMap ℚ Kc) =
      ∑ i ∈ Finset.range m, Polynomial.X ^ (b * i) *
        (Polynomial.C (cv.getD k 0) * (toPoly ((Vs.getD k []).getD i [])).map (algebraMap ℚ Kc)) :=
    fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have hV : Vs.getD k [] ∈ Vs := by
        rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
      rw [List.getD_eq_getElem (Vs.map fun V ↦ flatV V b) [] (by simpa using hk'),
        List.getElem_map, ← List.getD_eq_getElem _ [] hk',
        toPoly_flatV b _ (length_le_maxLenB Vs _ hV), Polynomial.map_sum, Finset.mul_sum]
      rw [← Finset.sum_range_add_sum_Ico _ (hm _ hV)]
      rw [Finset.sum_eq_zero (s := Finset.Ico _ _) fun i hi ↦ by
        rw [List.getD_eq_default (Vs.getD k []) [] (Finset.mem_Ico.mp hi).1]
        simp [CPoly.toPoly], add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]; ring
  rw [Finset.sum_congr rfl hcol, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hGi := congrArg (fun P ↦ P.coeff i) hG0
  simp only [hG, finsetSum_coeff, coeff_C_mul, coeff_map, coeff_toB, coe_mapRingHom,
    Polynomial.coeff_zero] at hGi
  rw [← Finset.mul_sum, hGi, mul_zero]

/-- **Completeness of `curveRdeFastG`**, given the ansatz. -/
theorem curveRdeFastG_complete (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) (Dq : Kc[X]) (hdenQ : (toPoly den).map (algebraMap ℚ Kc) = Dq)
    (hDq0 : Dq ≠ 0) (c : List Kc) (z : E)
    (hE : z′ + (cM hC S hx Fc hSF).sem fc * z = ∑ j ∈ Finset.range ws.length,
      algebraMap Kc E (c.getD j 0) * (cM hC S hx Fc hSF).sem (ws.getD j []))
    (Wz : Kc[X][X]) (hWzn : Wz.natDegree < cvN Fc) (hcE : ∀ j, (Wz.coeff j).natDegree ≤ Eb)
    (hWz : z * aeval S.x Dq = S.evXY Wz) :
    ∃ β : List Kc,
      (∀ j < ws.length, c.getD j 0 = ∑ l ∈ Finset.range (curveRdeFastG Fc fc den Eb ws).length,
        β.getD l 0 * algebraMap ℚ Kc (((curveRdeFastG Fc fc den Eb ws).getD l ([], [])).1.getD j 0)) ∧
      z = ∑ l ∈ Finset.range (curveRdeFastG Fc fc den Eb ws).length,
        algebraMap Kc E (β.getD l 0) *
          (cM hC S hx Fc hSF).sem ((curveRdeFastG Fc fc den Eb ws).getD l ([], [])).2 := by
  classical
  set M := cM hC S hx Fc hSF
  set n := cvN Fc
  set w : E := ∑ j ∈ Finset.range ws.length, algebraMap Kc E (c.getD j 0) * M.sem (ws.getD j [])
    with hw
  have hD0 : aeval S.x Dq ≠ 0 := aeval_x_ne_zero' S _ hDq0
  have hzexp := z_expand hC S hx Fc hSF den Dq hdenQ hD0 Wz n Eb hWzn hcE z hWz
  set bs := bcodes den n Eb with hbs
  set codes := bs.map (rdeOpF Fc fc) ++ ws.map (GPoly.neg xOps) with hcodes
  set cvμ : List Kc := (List.range n).flatMap fun i ↦
    (List.range (Eb + 1)).map fun e ↦ (Wz.coeff i).coeff e with hcvμ
  set cv : List Kc := cvμ ++ (List.range ws.length).map fun j ↦ c.getD j 0 with hcv
  have hbl : bs.length = n * (Eb + 1) := length_bcodes den Eb n
  have hμl : cvμ.length = n * (Eb + 1) := length_flatMap_range _ Eb n
  have hcl : codes.length = n * (Eb + 1) + ws.length := by simp [hcodes, hbl]
  have hcvl : cv.length = codes.length := by simp [hcv, hμl, hcl]
  have hconst : ∀ a : Kc, (algebraMap Kc E a)′ = 0 := fun a ↦ by
    rw [deriv_algebraMap, hC, map_zero]
  have hsum : ∑ k ∈ Finset.range codes.length,
      algebraMap Kc E (cv.getD k 0) * M.sem (codes.getD k []) = 0 := by
    rw [hcl, Finset.sum_range_add, sum_range_mul_succ]
    have e1 : ∀ i ∈ Finset.range n, ∀ e ∈ Finset.range (Eb + 1),
        algebraMap Kc E (cv.getD (i * (Eb + 1) + e) 0) * M.sem (codes.getD (i * (Eb + 1) + e) []) =
        algebraMap Kc E ((Wz.coeff i).coeff e) *
          ((M.sem (bcode den i e))′ + M.sem fc * M.sem (bcode den i e)) := fun i hi e he ↦ by
      have hi' := Finset.mem_range.mp hi
      have he' := Finset.mem_range.mp he
      have hk : i * (Eb + 1) + e < n * (Eb + 1) := by nlinarith
      rw [hcv, List.getD_append _ _ _ _ (by rw [hμl]; exact hk), hcvμ,
        getD_flatMap_range _ _ Eb n i e hi' (by omega), hcodes,
        List.getD_append _ _ _ _ (by simpa [hbl] using hk),
        List.getD_eq_getElem _ _ (by simpa [hbl] using hk), List.getElem_map,
        ← List.getD_eq_getElem _ [] (by simpa [hbl] using hk), hbs,
        getD_bcodes den Eb n i e hi' (by omega), sem_rdeOpF hC S hx Fc hSF fc]
    have e2 : ∀ j ∈ Finset.range ws.length,
        algebraMap Kc E (cv.getD (n * (Eb + 1) + j) 0) * M.sem (codes.getD (n * (Eb + 1) + j) []) =
        -(algebraMap Kc E (c.getD j 0) * M.sem (ws.getD j [])) := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      rw [hcv, List.getD_append_right _ _ _ _ (by rw [hμl]; omega), hμl, Nat.add_sub_cancel_left,
        List.getD_eq_getElem ((List.range ws.length).map fun j ↦ c.getD j 0) 0 (by simpa using hj'),
        List.getElem_map, List.getElem_range,
        hcodes, List.getD_append_right _ _ _ _ (by simp [hbl]), List.length_map, hbl,
        Nat.add_sub_cancel_left,
        List.getD_eq_getElem (ws.map (GPoly.neg xOps)) [] (by simpa using hj'), List.getElem_map,
        ← List.getD_eq_getElem _ [] hj', sem_negCode hC S hx Fc hSF]
      ring
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun e he ↦ e1 i hi e he,
      Finset.sum_congr rfl e2, Finset.sum_neg_distrib, ← hw, ← hE, hzexp]
    simp only [map_sum, Derivation.leibniz, hconst, smul_eq_mul, mul_zero, add_zero,
      Finset.mul_sum]
    rw [← sub_eq_add_neg, sub_eq_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h0 := lcombS_zero_of_values_lcm hC S hx Fc hSF codes cv hcvl hsum
  have hcols : rdeColsFastG Fc fc den Eb ws =
      (scaledWsLcm (codes.map fun a ↦ fracOf (cvRed Fc a))).2.map fun V ↦
        flatV V (maxLenB (scaledWsLcm (codes.map fun a ↦ fracOf (cvRed Fc a))).2) := rfl
  rw [← hcols] at h0
  have hlen : cv.length = (rdeColsFastG Fc fc den Eb ws).length := by
    rw [hcols, List.length_map, scaledWsLcm_length, List.length_map, hcvl]
  obtain ⟨β, hβ⟩ := Tower.NestM.nullBasis_coeffs (rdeColsFastG Fc fc den Eb ws) cv hlen h0
  have hsl : (curveRdeFastG Fc fc den Eb ws).length =
      (nullBasis (rdeColsFastG Fc fc den Eb ws)).length := by
    simp [curveRdeFastG]
  have hsg : ∀ l, (curveRdeFastG Fc fc den Eb ws).getD l ([], []) =
      if l < (nullBasis (rdeColsFastG Fc fc den Eb ws)).length then
        rdeOutG Fc den Eb ws ((nullBasis (rdeColsFastG Fc fc den Eb ws)).getD l [])
      else ([], []) := fun l ↦ by
    split_ifs with hl
    · rw [curveRdeFastG, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
        ← List.getD_eq_getElem _ [] hl]
    · rw [List.getD_eq_default _ _ (by simp [curveRdeFastG]; omega)]
  refine ⟨β, fun j hj ↦ ?_, ?_⟩
  · have hcj : c.getD j 0 = cv.getD (n * (Eb + 1) + j) 0 := by
      rw [hcv, List.getD_append_right _ _ _ _ (by rw [hμl]; omega), hμl, Nat.add_sub_cancel_left,
        List.getD_eq_getElem ((List.range ws.length).map fun j ↦ c.getD j 0) 0 (by simpa using hj),
        List.getElem_map, List.getElem_range]
    rw [hcj, hβ, hsl]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hsg l, if_pos (Finset.mem_range.mp hl), rdeOutG]
    simp only
    rw [List.getD_eq_getElem ((List.range ws.length).map fun j ↦
      ((nullBasis (rdeColsFastG Fc fc den Eb ws)).getD l []).getD (n * (Eb + 1) + j) 0) 0
        (by simpa using hj), List.getElem_map, List.getElem_range]
  · rw [hzexp, hsl]
    have hμ : ∀ i < n, ∀ e ≤ Eb, (Wz.coeff i).coeff e = cv.getD (i * (Eb + 1) + e) 0 :=
      fun i hi e he ↦ by
        rw [hcv, List.getD_append _ _ _ _ (by rw [hμl]; nlinarith), hcvμ,
          getD_flatMap_range _ _ Eb n i e hi he]
    have hz2 : ∀ l ∈ Finset.range (nullBasis (rdeColsFastG Fc fc den Eb ws)).length,
        M.sem ((curveRdeFastG Fc fc den Eb ws).getD l ([], [])).2 =
        ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
          ((((nullBasis (rdeColsFastG Fc fc den Eb ws)).getD l []).getD (i * (Eb + 1) + e) 0 : ℚ) : E) *
            M.sem (bcode den i e) := fun l hl ↦ by
      rw [hsg l, if_pos (Finset.mem_range.mp hl), rdeOutG]
      exact sem_zcode hC S hx Fc hSF den n Eb _
    have hfin : ∑ l ∈ Finset.range (nullBasis (rdeColsFastG Fc fc den Eb ws)).length,
        algebraMap Kc E (β.getD l 0) * M.sem ((curveRdeFastG Fc fc den Eb ws).getD l ([], [])).2 =
        ∑ l ∈ Finset.range (nullBasis (rdeColsFastG Fc fc den Eb ws)).length,
        algebraMap Kc E (β.getD l 0) * ∑ i ∈ Finset.range n, ∑ e ∈ Finset.range (Eb + 1),
          ((((nullBasis (rdeColsFastG Fc fc den Eb ws)).getD l []).getD (i * (Eb + 1) + e) 0 : ℚ) : E) *
            M.sem (bcode den i e) :=
      Finset.sum_congr rfl fun l hl ↦ by rw [hz2 l hl]
    rw [hfin]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hμ i (Finset.mem_range.mp hi) e (by have := Finset.mem_range.mp he; omega), hβ,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul]
    simp only [eq_ratCast, map_ratCast]
    ring

theorem curveRdeFastL_sound (h : GPoly (GFrac ℚ)) (logs : List (ℚ × GPoly (GFrac ℚ)))
    (ws : List (GPoly (GFrac ℚ))) :
    ∀ r ∈ curveRdeFastL Fc h logs ws,
      ((cM hC S hx Fc hSF).sem r.2)′ + (((cM hC S hx Fc hSF).sem h)′ +
        ∑ i ∈ Finset.range logs.length, ((logs.getD i (0, [])).1 : E) *
          logDeriv ((cM hC S hx Fc hSF).sem (logs.getD i (0, [])).2)) *
        (cM hC S hx Fc hSF).sem r.2 =
      ∑ j ∈ Finset.range ws.length, ((r.1.getD j 0 : ℚ) : E) *
        (cM hC S hx Fc hSF).sem (ws.getD j []) := by
  intro r hr
  have := curveRdeFastG_sound hC S hx Fc hSF (fcodeL Fc h logs) (denL Fc logs ws) (EL Fc logs ws) ws
    r hr
  rwa [sem_fcodeL] at this

include hC hx in
/-- **Completeness of `curveRdeFastL`**, for non-zero `uᵢ`. -/
theorem curveRdeFastL_complete (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (h : GPoly (GFrac ℚ)) (logs : List (ℚ × GPoly (GFrac ℚ)))
    (hu0 : ∀ i < logs.length, (cM hC S hx Fc hSF).sem (logs.getD i (0, [])).2 ≠ 0)
    (ws : List (GPoly (GFrac ℚ))) (c : List Kc) (z : E) (hzK : z ∈ Kc⟮S.x⟯⟮S.y⟯)
    (hE : z′ + (((cM hC S hx Fc hSF).sem h)′ +
        ∑ i ∈ Finset.range logs.length, ((logs.getD i (0, [])).1 : E) *
          logDeriv ((cM hC S hx Fc hSF).sem (logs.getD i (0, [])).2)) * z =
      ∑ j ∈ Finset.range ws.length,
        algebraMap Kc E (c.getD j 0) * (cM hC S hx Fc hSF).sem (ws.getD j [])) :
    ∃ β : List Kc,
      (∀ j < ws.length, c.getD j 0 = ∑ l ∈ Finset.range (curveRdeFastL Fc h logs ws).length,
        β.getD l 0 * algebraMap ℚ Kc (((curveRdeFastL Fc h logs ws).getD l ([], [])).1.getD j 0)) ∧
      z = ∑ l ∈ Finset.range (curveRdeFastL Fc h logs ws).length,
        algebraMap Kc E (β.getD l 0) *
          (cM hC S hx Fc hSF).sem ((curveRdeFastL Fc h logs ws).getD l ([], [])).2 := by
  classical
  set M := cM hC S hx Fc hSF
  set n := cvN Fc with hn
  set frw := ws.map fun w ↦ fracOf (cvRed Fc w) with hfrw
  set Dw := prodQs frw
  set Vw := scaledWs frw with hVw
  have hVwl : Vw.length = ws.length := by rw [hVw, length_scaledWs, hfrw, List.length_map]
  set Q : Kc[X] := (toPoly Dw).map (algebraMap ℚ Kc) with hQ
  have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr
    (prodQs_ne_zero frw fun p hp ↦ by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp; exact codeQ_ne_zero _)
  set Ww : Kc[X][X] := ∑ j ∈ Finset.range Vw.length, Polynomial.C (Polynomial.C (c.getD j 0)) *
    (toB (Vw.getD j [])).map (mapRingHom (algebraMap ℚ Kc)) with hWw
  set DW := (Vw.map (boundDW (cvK Fc))).foldr max 0
  set w : E := ∑ j ∈ Finset.range ws.length, algebraMap Kc E (c.getD j 0) * M.sem (ws.getD j [])
    with hw
  have hwrep : w * aeval S.x Q = S.evXY Ww := by
    rw [hw, hWw, hVwl]; exact rhs_repr hC S hx Fc hSF ws c
  have hwK : w ∈ Kc⟮S.x⟯⟮S.y⟯ := by
    rw [hw]
    exact sum_mem fun j _ ↦ mul_mem (S.const_mem _) (sem_mem hC S hx Fc hSF _)
  set L := logs.length
  set cf : ℕ → ℚ := fun i ↦ (logs.getD i (0, [])).1
  set uc : ℕ → GPoly (GFrac ℚ) := fun i ↦ (logs.getD i (0, [])).2
  set uf : ℕ → Kc⟮S.x⟯⟮S.y⟯ := fun i ↦ ⟨M.sem (uc i), sem_mem hC S hx Fc hSF _⟩
  set Wu : ℕ → Kc[X][X] := fun i ↦
    (toB (codeW (cvRed Fc (uc i)))).map (mapRingHom (algebraMap ℚ Kc))
  set Wi : ℕ → Kc[X][X] := fun i ↦
    (toB (codeW (cvRed Fc ((curveOps Fc).inv (uc i))))).map (mapRingHom (algebraMap ℚ Kc))
  set Qu : ℕ → Kc[X] := fun i ↦ (toPoly (codeQ (cvRed Fc (uc i)))).map (algebraMap ℚ Kc)
  set Qi : ℕ → Kc[X] := fun i ↦
    (toPoly (codeQ (cvRed Fc ((curveOps Fc).inv (uc i))))).map (algebraMap ℚ Kc)
  have hQu : ∀ i ∈ Finset.range L, Qu i ≠ 0 := fun i _ ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr (codeQ_ne_zero _)
  have hQi : ∀ i ∈ Finset.range L, Qi i ≠ 0 := fun i _ ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr (codeQ_ne_zero _)
  have hu : ∀ i ∈ Finset.range L, uf i ≠ 0 := fun i hi h0 ↦
    hu0 i (Finset.mem_range.mp hi) (congrArg Subtype.val h0)
  have hru : ∀ i ∈ Finset.range L, (uf i : E) * aeval S.x (Qu i) = S.evXY (Wu i) := fun i _ ↦
    rep_code hC S hx Fc hSF (uc i)
  have hri : ∀ i ∈ Finset.range L, (uf i : E)⁻¹ * aeval S.x (Qi i) = S.evXY (Wi i) := fun i _ ↦ by
    have := rep_code hC S hx Fc hSF ((curveOps Fc).inv (uc i))
    rwa [CField.sem_inv] at this
  have hE' : z′ + ((M.sem h)′ + ∑ i ∈ Finset.range L, (cf i : E) * logDeriv (uf i : E)) * z =
      w := hE
  obtain ⟨Wz, hWzn, hWzc, hWz⟩ := S.rdeL_ansatz hC hx ⟨z, hzK⟩ ⟨M.sem h, sem_mem hC S hx Fc hSF h⟩
    ⟨w, hwK⟩ (Finset.range L) cf uf hu hE' (cvK Fc) (coeff_F_natDegree_le S Fc hSF) Ww Q hQ0 hwrep
    DW (fun i hi ↦ rhs_bound Fc Vw c i hi) Wu Wi Qu Qi hQu hQi hru hri
    (fun i ↦ boundDW (cvK Fc) (codeW (cvRed Fc (uc i))))
    (fun i ↦ boundDW (cvK Fc) (codeW (cvRed Fc ((curveOps Fc).inv (uc i)))))
    (fun i _ j hj ↦ bound_code Fc (uc i) j hj)
    (fun i _ j hj ↦ bound_code Fc ((curveOps Fc).inv (uc i)) j hj)
    (fun i ↦ kOf (cf i)) (fun i _ ↦ Nat.le_ceil _)
  set P : Kc[X] := ∏ i ∈ Finset.range L, (Qu i * Qi i) ^ kOf (cf i) with hP
  have hPq : (toPoly (logDen Fc logs)).map (algebraMap ℚ Kc) = P := by
    rw [toPoly_logDen, Polynomial.map_prod, hP]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_pow, logQ, toPoly_mul, Polynomial.map_mul]
  have hdenQ : (toPoly (denL Fc logs ws)).map (algebraMap ℚ Kc) = S.discR * (Q * P) := by
    rw [denL, toPoly_mul, Polynomial.map_mul, rdeDen, toPoly_mul, Polynomial.map_mul,
      discR_eq_cv S Fc hSF hmon hdeg, hPq]
    ring
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦
    pow_ne_zero _ (mul_ne_zero (hQu i hi) (hQi i hi))
  have hSn := natDegree_F_cvN S Fc hSF hmon hdeg
  have hdB := degB_le S Fc hSF
  have hQdeg : Q.natDegree ≤ Dw.length - 1 := by
    rw [hQ, natDegree_map_eq_of_injective (algebraMap ℚ Kc).injective]
    exact natDegree_toPoly_le_length _
  have hPdeg : P.natDegree ≤ (logDen Fc logs).length - 1 := by
    rw [← hPq, natDegree_map_eq_of_injective (algebraMap ℚ Kc).injective]
    exact natDegree_toPoly_le_length _
  have hcE : ∀ j, (Wz.coeff j).natDegree ≤ EL Fc logs ws := fun j ↦ by
    have h1 := hWzc j
    rw [hSn, ← hn, natDegree_mul hQ0 hP0] at h1
    have h2 : ((n - 1) * (n - 1) + (n - 1)) * S.degB ≤ ((n - 1) * (n - 1) + (n - 1)) * cvDegB Fc :=
      Nat.mul_le_mul_left _ hdB
    have key : ∀ a a' D : ℕ, a ≤ a' → a + (D + 1 - a) ≤ a' + (D + 1 - a') := by intros; omega
    have hk := key _ _ DW hQdeg
    have hld : ∑ i ∈ Finset.range L, kOf (cf i) *
        (boundDW (cvK Fc) (codeW (cvRed Fc (uc i))) +
          boundDW (cvK Fc) (codeW (cvRed Fc ((curveOps Fc).inv (uc i))))) = logDeg Fc logs :=
      (logDeg_eq Fc logs).symm
    show _ ≤ (Dw.length - 1) + (DW + 1 - (Dw.length - 1)) + ((logDen Fc logs).length - 1) +
      logDeg Fc logs + ((n - 1) * (n - 1) + (n - 1)) * cvDegB Fc
    rw [← hld]
    omega
  exact curveRdeFastG_complete hC S hx Fc hSF (fcodeL Fc h logs) (denL Fc logs ws) (EL Fc logs ws)
    ws (S.discR * (Q * P)) hdenQ (mul_ne_zero S.discR_ne_zero (mul_ne_zero hQ0 hP0)) c z
    (by rw [sem_fcodeL]; exact hE) Wz (by rw [← hSn]; exact hWzn) hcE hWz

theorem curveRdeFast_sound (h : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    ∀ r ∈ curveRdeFast Fc h ws,
      ((cM hC S hx Fc hSF).sem r.2)′ +
        ((cM hC S hx Fc hSF).sem h)′ * (cM hC S hx Fc hSF).sem r.2 =
      ∑ j ∈ Finset.range ws.length,
        ((r.1.getD j 0 : ℚ) : E) * (cM hC S hx Fc hSF).sem (ws.getD j []) := by
  intro r hr
  have := curveRdeFastL_sound hC S hx Fc hSF h [] ws r hr
  simpa using this

include hC hx in
theorem curveRdeFast_complete (hmon : (toB Fc).Monic) (hdeg : (toB Fc).natDegree = cvN Fc)
    (h : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) (c : List Kc)
    (z : E) (hzK : z ∈ Kc⟮S.x⟯⟮S.y⟯)
    (hE : z′ + ((cM hC S hx Fc hSF).sem h)′ * z = ∑ j ∈ Finset.range ws.length,
      algebraMap Kc E (c.getD j 0) * (cM hC S hx Fc hSF).sem (ws.getD j [])) :
    ∃ β : List Kc,
      (∀ j < ws.length, c.getD j 0 = ∑ l ∈ Finset.range (curveRdeFast Fc h ws).length,
        β.getD l 0 * algebraMap ℚ Kc (((curveRdeFast Fc h ws).getD l ([], [])).1.getD j 0)) ∧
      z = ∑ l ∈ Finset.range (curveRdeFast Fc h ws).length,
        algebraMap Kc E (β.getD l 0) *
          (cM hC S hx Fc hSF).sem ((curveRdeFast Fc h ws).getD l ([], [])).2 :=
  curveRdeFastL_complete hC S hx Fc hSF hmon hdeg h [] (by simp) ws c z hzK (by simpa using hE)

end FastCurveRdeProofs

end Curves

