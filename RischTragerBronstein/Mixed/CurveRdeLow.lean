import RischTragerBronstein.Mixed.CurveRdeSound
import RischTragerBronstein.Mixed.NullBasisInc

/-!
# The curve Risch solver `curveRde`, compiled with a checked lcm and the incremental `nullBasis`

`curveRde` (`Mixed/CurveRde.lean`) clears the denominators of the columns of its linear system by
their product (`scaledWs`) and solves it with `nullBasis`. `Mixed/CurveRdeCs.lean` proves that
the lcm-scaled solver is the same function and installs it by `@[csimp]`, but only for code
compiled after `Mixed/MTAlg.lean`; the deciders compiled before it (`LogCurveDecide`, `LTExact`,
`ExpCurveDecide`, the curve lifts) still ran the product version. This file repeats that proof
directly on `curveRde` and its imports only (the lcm candidate `Low.scaledWsLcm` with its exact
divisibility check, the congruence of `nullBasis` under the same linear relations), so that
`Mixed/CurveRdeComplete.lean` can import it:

* `CPoly.Low.nullBasis_congr : SameRel vs ws → nullBasis vs = nullBasis ws`;
* `Curves.Low.sameRel_rdeCols`: the product-scaled and the lcm-scaled columns have the same
  relations over `ℚ`;
* **`Curves.Low.curveRde_eq_lcm : curveRde Fc h ws = curveRdeLcm Fc h ws`**;
* `@[csimp] Curves.Low.curveRde_eq_curveRdeLcm : @curveRde = @curveRdeLcm`.

`curveRdeLcm` is compiled after `Mixed/NullBasisInc.lean`, so its `nullBasis` is the
incremental one. Nothing changes but the time.
-/

open Polynomial

namespace CPoly

namespace Low

section Congr

set_option linter.unusedSectionVars false

variable {R : Type*} [Field R] [DecidableEq R]

/-- Two lists of vectors with the same linear relations over `R`. -/
def SameRel (A B : List (CPoly R)) : Prop :=
  A.length = B.length ∧ ∀ cs : List R, cs.length = A.length → (lcomb cs A = 0 ↔ lcomb cs B = 0)

lemma lcomb_append' (cs ds : List R) (A Rr : List (CPoly R)) (h : cs.length = A.length) :
    lcomb (cs ++ ds) (A ++ Rr) = lcomb cs A + lcomb ds Rr := by
  simp only [lcomb]
  rw [List.zipWith_append h, List.sum_append]

lemma lcomb_cons' (c : R) (cs : List R) (a : CPoly R) (A : List (CPoly R)) :
    lcomb (c :: cs) (a :: A) = C c * toPoly a + lcomb cs A := by
  simp [lcomb]

lemma lcomb_replicate_zero : ∀ (n : ℕ) (A : List (CPoly R)), lcomb (List.replicate n 0) A = 0
  | 0, A => by simp [lcomb]
  | n + 1, [] => by simp [lcomb]
  | n + 1, a :: A => by
    rw [List.replicate_succ, lcomb_cons', lcomb_replicate_zero n A]; simp

lemma lcombS_id (cs : List R) (vs : List (CPoly R)) :
    lcombS (RingHom.id R) cs vs = lcomb cs vs := by
  have := lcombS_map_ns (RingHom.id R) cs vs
  simpa using this

lemma lcomb_mid (cs ds : List R) (c : R) (A Rr : List (CPoly R)) (a : CPoly R)
    (h : cs.length = A.length) :
    lcomb (cs ++ c :: ds) (A ++ a :: Rr) = lcomb cs A + C c * toPoly a + lcomb ds Rr := by
  rw [lcomb_append' _ _ _ _ h, lcomb_cons', add_assoc]

lemma sameRel_key {A B Rr Rr' : List (CPoly R)} {a b : CPoly R}
    (hS : SameRel (A ++ a :: Rr) (B ++ b :: Rr')) (hAB : A.length = B.length) (cs : List R)
    (c : R) (hcs : cs.length = A.length) :
    lcomb cs A + C c * toPoly a = 0 ↔ lcomb cs B + C c * toPoly b = 0 := by
  have h := hS.2 (cs ++ c :: List.replicate Rr.length 0) (by simp [hcs])
  rw [lcomb_mid _ _ _ _ _ _ hcs, lcomb_mid _ _ _ _ _ _ (hcs.trans hAB), lcomb_replicate_zero,
    lcomb_replicate_zero, add_zero, add_zero] at h
  exact h

lemma sameRel_rest {A B Rr Rr' : List (CPoly R)} {a b : CPoly R}
    (hS : SameRel (A ++ a :: Rr) (B ++ b :: Rr')) (hAB : A.length = B.length) :
    SameRel (A ++ Rr) (B ++ Rr') := by
  have hl := hS.1
  simp only [List.length_append, List.length_cons] at hl
  refine ⟨by simp; omega, fun cs' hcs' ↦ ?_⟩
  simp only [List.length_append] at hcs'
  have ht : (cs'.take A.length).length = A.length := by simp; omega
  have h := hS.2 (cs'.take A.length ++ 0 :: cs'.drop A.length) (by simp; omega)
  rw [lcomb_mid _ _ _ _ _ _ ht, lcomb_mid _ _ _ _ _ _ (ht.trans hAB)] at h
  simp only [map_zero, zero_mul, add_zero] at h
  rw [← List.take_append_drop A.length cs', lcomb_append' _ _ _ _ ht,
    lcomb_append' _ _ _ _ (ht.trans hAB)]
  exact h

lemma nsStep_none (st : List (CPoly R × CPoly R) × List (CPoly R)) (x : CPoly R × CPoly R)
    (h : linSolve (st.1.map Prod.fst) x.1 = none) : nsStep st x = (st.1 ++ [x], st.2) := by
  simp [nsStep, h]

lemma nsStep_some (st : List (CPoly R × CPoly R) × List (CPoly R)) (x : CPoly R × CPoly R)
    (a : List R) (h : linSolve (st.1.map Prod.fst) x.1 = some a) :
    nsStep st x = (st.1, st.2 ++ [sub x.2 (lcombL a (st.1.map Prod.snd))]) := by
  simp [nsStep, h]

/-- A solution found by `linSolve` on the vectors of an elimination state transfers. -/
lemma lcomb_transfer {A B : List (CPoly R)} {a b : CPoly R} {c : List R}
    (hkey : ∀ cs : List R, ∀ c : R, cs.length = A.length →
      (lcomb cs A + C c * toPoly a = 0 ↔ lcomb cs B + C c * toPoly b = 0))
    (hl : c.length = A.length) (hc : lcomb c A = toPoly a) : lcomb c B = toPoly b := by
  have h := (hkey c (-1) hl).mp (by rw [hc]; simp)
  rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

/-- **Elimination depends only on the relations**: two runs of `nsStep` on items with the same
second components and first components with the same linear relations record the same
relations. -/
theorem fold_congr : ∀ (R1 R2 P1 P2 : List (CPoly R × CPoly R))
    (st1 st2 : List (CPoly R × CPoly R) × List (CPoly R)),
    NsInv (RingHom.id R) P1 st1 → NsInv (RingHom.id R) P2 st2 →
    st1.2 = st2.2 → st1.1.map Prod.snd = st2.1.map Prod.snd → R1.map Prod.snd = R2.map Prod.snd →
    SameRel (st1.1.map Prod.fst ++ R1.map Prod.fst) (st2.1.map Prod.fst ++ R2.map Prod.fst) →
    (R1.foldl nsStep st1).2 = (R2.foldl nsStep st2).2
  | [], [], _, _, _, _, _, _, h2, _, _, _ => by simpa using h2
  | [], _ :: _, _, _, _, _, _, _, _, _, hR, _ => by simp at hR
  | _ :: _, [], _, _, _, _, _, _, _, _, hR, _ => by simp at hR
  | x1 :: R1, x2 :: R2, P1, P2, st1, st2, hI1, hI2, h2, hsn, hR, hS => by
    simp only [List.map_cons, List.cons.injEq] at hR
    obtain ⟨hx, hR⟩ := hR
    rw [List.foldl_cons, List.foldl_cons]
    have hAB : (st1.1.map Prod.fst).length = (st2.1.map Prod.fst).length := by
      simpa using congrArg List.length hsn
    simp only [List.map_cons] at hS
    have hkey := sameRel_key hS hAB
    have hrest := sameRel_rest hS hAB
    have hI1' := nsInv_step (RingHom.id R) P1 st1 x1 hI1
    have hI2' := nsInv_step (RingHom.id R) P2 st2 x2 hI2
    cases h1 : linSolve (st1.1.map Prod.fst) x1.1 with
    | none =>
      cases h2' : linSolve (st2.1.map Prod.fst) x2.1 with
      | none =>
        rw [nsStep_none _ _ h1] at hI1' ⊢
        rw [nsStep_none _ _ h2'] at hI2' ⊢
        refine fold_congr R1 R2 _ _ _ _ hI1' hI2' h2 (by simp [hsn, hx]) hR ?_
        simpa using hS
      | some c2 =>
        exfalso
        obtain ⟨hl2, hc2⟩ := linSolve_sound _ _ _ h2'
        have hb : lcomb c2 (st1.1.map Prod.fst) = toPoly x1.1 :=
          lcomb_transfer (fun cs c hcs ↦ (hkey cs c (hcs.trans hAB.symm)).symm)
            hl2 hc2
        exact linSolve_complete_map (RingHom.id R) _ _ c2 (hl2.trans hAB.symm)
          (by rw [lcombS_id, hb, Polynomial.map_id]) h1
    | some c1 =>
      obtain ⟨hl1, hc1⟩ := linSolve_sound _ _ _ h1
      have hb : lcomb c1 (st2.1.map Prod.fst) = toPoly x2.1 := lcomb_transfer hkey hl1 hc1
      cases h2' : linSolve (st2.1.map Prod.fst) x2.1 with
      | none =>
        exact absurd h2' (linSolve_complete_map (RingHom.id R) _ _ c1 (hl1.trans hAB)
          (by rw [lcombS_id, hb, Polynomial.map_id]))
      | some c2 =>
        obtain ⟨hl2, hc2⟩ := linSolve_sound _ _ _ h2'
        -- the two solutions agree: the vectors of the state are independent
        have heq : c1 = c2 := by
          set α := List.zipWith (· + ·) c1 (c2.map ((-1 : R) * ·)) with hα
          have hαl : α.length = st2.1.length := by
            simp only [hα, List.length_zipWith, List.length_map]
            rw [hl1, hl2, hAB]; simp
          have h0 : lcombS (RingHom.id R) α (st2.1.map Prod.fst) = 0 := by
            rw [hα, lcombS_add _ _ _ _ (by simp [hl1, hl2, hAB]), lcombS_mapMul, lcombS_id,
              lcombS_id, hb, hc2]
            simp
          have hz := hI2.1 α hαl h0
          apply List.ext_getElem (by rw [hl1, hl2, hAB])
          intro i hi1 hi2
          have hi : i < α.length := by simp [hα]; omega
          have := hz (α[i]) (List.getElem_mem hi)
          simp only [hα, List.getElem_zipWith, List.getElem_map] at this
          linear_combination this
        subst heq
        rw [nsStep_some _ _ _ h1] at hI1' ⊢
        rw [nsStep_some _ _ _ h2'] at hI2' ⊢
        refine fold_congr R1 R2 _ _ _ _ hI1' hI2' (by simp [h2, hx, hsn]) hsn hR hrest

lemma nsItems_snd (vs : List (CPoly R)) :
    (nsItems vs).map Prod.snd = (List.range vs.length).map unitL := by
  simp [nsItems]

/-- **`nullBasis` depends only on the linear relations of its vectors.** -/
theorem nullBasis_congr {vs ws : List (CPoly R)} (h : SameRel vs ws) :
    nullBasis vs = nullBasis ws := by
  refine fold_congr (nsItems vs) (nsItems ws) [] [] ([], []) ([], []) (nsInv_nil _)
    (nsInv_nil _) rfl rfl (by rw [nsItems_snd, nsItems_snd, h.1]) ?_
  simpa [nsItems_fst] using h

end Congr

end Low

end CPoly

namespace Curves

namespace Low

open CPoly CPoly.Low Sup

set_option linter.unusedSectionVars false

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

lemma scaledWsLcm_length (fr : List (BPoly ℚ × CPoly ℚ)) :
    (scaledWsLcm fr).2.length = fr.length := by
  unfold scaledWsLcm
  dsimp only
  split_ifs
  · exact List.length_map _
  · exact length_scaledWs fr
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

/-- The Kronecker flattenings of bivariate numerators have the relations of the numerators. -/
lemma flat_rel (Vs : List (BPoly ℚ)) (b : ℕ) (hb : ∀ V ∈ Vs, ∀ p ∈ V, p.length ≤ b)
    (cs : List ℚ) :
    lcomb cs (Vs.map fun V ↦ flatV V b) = 0 ↔
      ∑ k ∈ Finset.range Vs.length, Polynomial.C (Polynomial.C (cs.getD k 0)) *
        toB (Vs.getD k []) = 0 := by
  set T : ℚ[X][X] := ∑ k ∈ Finset.range Vs.length, Polynomial.C (Polynomial.C (cs.getD k 0)) *
    toB (Vs.getD k []) with hT
  set M := (Vs.map List.length).foldr max 0 with hM
  have hVM : ∀ k, (Vs.getD k []).length ≤ M := by
    intro k
    by_cases hk : k < Vs.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact le_foldr_max_self (List.mem_map_of_mem (List.getElem_mem hk))
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  have hcoef : ∀ i, T.coeff i = ∑ k ∈ Finset.range Vs.length,
      Polynomial.C (cs.getD k 0) * toPoly ((Vs.getD k []).getD i []) := by
    intro i
    simp only [hT, finsetSum_coeff, coeff_C_mul, coeff_toB]
  have hgetD : ∀ k, (Vs.map fun V ↦ flatV V b).getD k [] = flatV (Vs.getD k []) b := by
    intro k
    rw [show ([] : CPoly ℚ) = flatV [] b from rfl, List.getD_map]
  have hbk : ∀ k, ∀ p ∈ Vs.getD k [], p.length ≤ b := by
    intro k p hp
    by_cases hk : k < Vs.length
    · rw [List.getD_eq_getElem _ _ hk] at hp
      exact hb _ (List.getElem_mem hk) p hp
    · rw [List.getD_eq_default _ _ (by omega)] at hp; simp at hp
  have hflat : lcomb cs (Vs.map fun V ↦ flatV V b) =
      ∑ i ∈ Finset.range M, X ^ (b * i) * T.coeff i := by
    rw [lcomb_eq_range', List.length_map]
    simp_rw [hgetD, hcoef, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toPoly_flatV b _ (hbk k), Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (hVM k))]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [List.getD_eq_default _ _ hi]; simp
  have hdeg : ∀ i, (T.coeff i).degree < b := by
    intro i
    rw [hcoef, ← Polynomial.mem_degreeLT]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    rw [Polynomial.mem_degreeLT]
    by_cases hp : i < (Vs.getD k []).length
    · have := hbk k _ (List.getElem_mem hp)
      rw [List.getD_eq_getElem _ _ hp]
      exact lt_of_lt_of_le (degree_toPoly_lt _) (by exact_mod_cast this)
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  rw [hflat]
  constructor
  · intro h0
    have hz := kronecker_eq_zero b M (fun i ↦ T.coeff i) (fun i _ ↦ hdeg i) h0
    ext1 i
    rw [Polynomial.coeff_zero]
    by_cases hi : i < M
    · exact hz i hi
    · rw [hcoef]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [List.getD_eq_default (Vs.getD k []) [] (by have := hVM k; omega)]; simp
  · intro h0
    simp [h0]

/-- The columns of `curveRde`, scaled by the checked lcm. -/
def rdeColsLcm (Fc : BPoly ℚ) (h : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    List (CPoly ℚ) :=
  let bs := bcodes (rdeDen Fc ws) (cvN Fc) (rdeE Fc ws)
  let fr := ((bs.map (rdeOp Fc h)) ++ ws.map (GPoly.neg xOps)).map fun a ↦ fracOf (cvRed Fc a)
  let Vs := (scaledWsLcm fr).2
  Vs.map fun V ↦ flatV V (maxLenB Vs)

/-- `curveRde` with the lcm-scaled columns. -/
def curveRdeLcm (Fc : BPoly ℚ) (h : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    List (List ℚ × GPoly (GFrac ℚ)) :=
  (nullBasis (rdeColsLcm Fc h ws)).map (rdeOut Fc ws)

/-- **The product-scaled and the lcm-scaled columns have the same relations.** -/
theorem sameRel_rdeCols (Fc : BPoly ℚ) (h : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    SameRel (rdeCols Fc h ws) (rdeColsLcm Fc h ws) := by
  unfold rdeCols rdeColsLcm
  set fr := ((bcodes (rdeDen Fc ws) (cvN Fc) (rdeE Fc ws)).map (rdeOp Fc h) ++
    ws.map (GPoly.neg xOps)).map fun a ↦ fracOf (cvRed Fc a) with hfr
  have hfr0 : ∀ p ∈ fr, toPoly p.2 ≠ 0 := fun p hp ↦ by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    exact codeQ_ne_zero _
  have hl1 : (scaledWs fr).length = fr.length := length_scaledWs fr
  have hl2 : (scaledWsLcm fr).2.length = fr.length := scaledWsLcm_length fr
  refine ⟨by simp only [List.length_map]; rw [hl1, hl2], fun cs _ ↦ ?_⟩
  rw [flat_rel _ _ (length_le_maxLenB _), flat_rel _ _ (length_le_maxLenB _), hl1, hl2]
  have hcross : Polynomial.C (toPoly (scaledWsLcm fr).1) *
      (∑ k ∈ Finset.range fr.length, Polynomial.C (Polynomial.C (cs.getD k 0)) *
        toB ((scaledWs fr).getD k [])) =
      Polynomial.C (toPoly (prodQs fr)) *
      (∑ k ∈ Finset.range fr.length, Polynomial.C (Polynomial.C (cs.getD k 0)) *
        toB ((scaledWsLcm fr).2.getD k [])) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := scaledWsLcm_cross fr hfr0 k (Finset.mem_range.mp hk)
    linear_combination (Polynomial.C (Polynomial.C (cs.getD k 0))) * this
  have hL : (Polynomial.C (toPoly (scaledWsLcm fr).1) : ℚ[X][X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (scaledWsLcm_ne_zero fr hfr0)
  have hP : (Polynomial.C (toPoly (prodQs fr)) : ℚ[X][X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (prodQs_ne_zero fr hfr0)
  constructor
  · intro h0
    rw [h0, mul_zero] at hcross
    exact (mul_eq_zero.mp hcross.symm).resolve_left hP
  · intro h0
    rw [h0, mul_zero] at hcross
    exact (mul_eq_zero.mp hcross).resolve_left hL

/-- **`curveRde` is the lcm-scaled solver.** -/
theorem curveRde_eq_lcm (Fc : BPoly ℚ) (h : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    curveRde Fc h ws = curveRdeLcm Fc h ws := by
  unfold curveRde curveRdeLcm
  rw [nullBasis_congr (sameRel_rdeCols Fc h ws)]

/-- **The compiled `curveRde` scales its columns by the checked lcm** (and, compiled after
`Mixed/NullBasisInc.lean`, solves them incrementally). -/
@[csimp] theorem curveRde_eq_curveRdeLcm : @curveRde = @curveRdeLcm := by
  funext Fc h ws
  exact curveRde_eq_lcm Fc h ws

end Low

end Curves
