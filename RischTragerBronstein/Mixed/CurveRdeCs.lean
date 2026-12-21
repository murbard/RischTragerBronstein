import RischTragerBronstein.Mixed.CurveRdeFast

/-!
# The compiled curve Risch solvers clear denominators by a checked lcm

`curveRdeG`, `curveRdeL` and `curveRde` clear the denominators of the columns of their linear
system by their product (`scaledWs`). On `y³ = x³ + 1` with the right-hand side `1/x` (the tower
certificate of `log x`, `certC`) the product has degree in the hundreds and the solver takes
34 s interpreted; with the checked lcm of `Mixed/CurveRdeFast.lean` (`scaledWsLcm`) 1.2 s.

The columns of the two systems differ by the non-zero polynomial factor `P/L` (product over
lcm), so they have the same linear relations over `ℚ` (`sameRel_cols`), and `nullBasis`
(elimination in the order of the columns, `CPoly.nsStep`) depends only on these relations
(`CPoly.nullBasis_congr`). Hence the two solvers are **equal functions**
(`curveRdeG_eq_fastG`), and `@[csimp]` makes the fast one the compiled code of `curveRdeG`,
`curveRdeL` and `curveRde` in every module compiled after this one is imported
(`Mixed/MTAlg.lean` and above: the tower certificate `certC`, the deciders `elM`, `elMW`).
Nothing changes but the time.
-/

open Polynomial

namespace CPoly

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

end CPoly

namespace Curves

open CPoly Sup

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

/-- **The product-scaled and the lcm-scaled columns have the same relations.** -/
theorem sameRel_cols (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) :
    SameRel (rdeColsG Fc fc den Eb ws) (rdeColsFastG Fc fc den Eb ws) := by
  unfold rdeColsG rdeColsFastG
  set fr := ((bcodes den (cvN Fc) Eb).map (rdeOpF Fc fc) ++ ws.map (GPoly.neg xOps)).map
    fun a ↦ fracOf (cvRed Fc a) with hfr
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

/-- **The two generic solvers are the same function.** -/
theorem curveRdeG_eq_fastG (Fc : BPoly ℚ) (fc : GPoly (GFrac ℚ)) (den : CPoly ℚ) (Eb : ℕ)
    (ws : List (GPoly (GFrac ℚ))) :
    curveRdeG Fc fc den Eb ws = curveRdeFastG Fc fc den Eb ws := by
  unfold curveRdeG curveRdeFastG
  rw [nullBasis_congr (sameRel_cols Fc fc den Eb ws)]

/-- `curveRde` with the lcm-scaled columns. -/
def curveRdeF (Fc : BPoly ℚ) (h : GPoly (GFrac ℚ)) (ws : List (GPoly (GFrac ℚ))) :
    List (List ℚ × GPoly (GFrac ℚ)) :=
  curveRdeFastG Fc ((curveOps Fc).deriv h) (rdeDen Fc ws) (rdeE Fc ws) ws

/-- **The compiled generic solver on a curve scales its columns by the checked lcm.** -/
@[csimp] theorem curveRdeG_eq_curveRdeFastG : @curveRdeG = @curveRdeFastG := by
  funext Fc fc den Eb ws
  exact curveRdeG_eq_fastG Fc fc den Eb ws

/-- **The same for `curveRdeL`** (logarithmic potential). -/
@[csimp] theorem curveRdeL_eq_curveRdeFastL : @curveRdeL = @curveRdeFastL := by
  funext Fc h logs ws
  exact curveRdeG_eq_fastG _ _ _ _ _

/-- **The same for `curveRde`.** -/
@[csimp] theorem curveRde_eq_curveRdeF : @curveRde = @curveRdeF := by
  funext Fc h ws
  exact curveRdeG_eq_fastG _ _ _ _ _

end Curves
