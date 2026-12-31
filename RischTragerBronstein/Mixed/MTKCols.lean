import RischTragerBronstein.Mixed.QRel

/-!
# Glued column blocks and null-space coordinates over any constant field

The column tools of `Computable/NestP.lean` / `NestPConsys.lean` (`padL`, `glueU`, `maxLen`,
`lcombS_glueU`, `coeff_lcombS`, `lcombS_getD`) and `Tower.NestM.nullBasis_coeffs`, with the
coefficient field `ℚ` replaced by any field `Rk` with decidable equality (generated from those
files by `port/gen_cols.py`; the proofs are the same text).
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace MTK

open CPoly

variable {Rk : Type*} [Field Rk] [DecidableEq Rk]

/-- Pad (or cut) a coefficient list to length `L`. -/
def padL (L : ℕ) (p : CPoly Rk) : CPoly Rk := p.take L ++ List.replicate (L - p.length) 0

/-- Glue column blocks of uniform length `L`: column `j` is the concatenation of the padded
`j`-th columns of the blocks. -/
def glueU (n L : ℕ) : List (List (CPoly Rk)) → List (CPoly Rk)
  | [] => List.replicate n []
  | B :: Bs => List.zipWith (fun a r ↦ padL L a ++ r) B (glueU n L Bs)

/-- The maximal length of the columns of the blocks. -/
def maxLen (blocks : List (List (CPoly Rk))) : ℕ :=
  (blocks.map fun B ↦ (B.map List.length).foldr max 0).foldr max 0

section Glue

variable {S : Type*} [Field S] (ι : Rk →+* S)

lemma length_padL (L : ℕ) (p : CPoly Rk) : (padL L p).length = L := by
  simp only [padL, List.length_append, List.length_take, List.length_replicate]
  omega

lemma toPoly_padL {L : ℕ} {p : CPoly Rk} (h : p.length ≤ L) : toPoly (padL L p) = toPoly p := by
  rw [padL, List.take_of_length_le h, toPoly_append]
  have : toPoly (List.replicate (L - p.length) (0 : Rk)) = 0 := by
    induction L - p.length with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  rw [this, mul_zero, add_zero]

lemma degree_toPoly_lt {p : CPoly Rk} {L : ℕ} (h : p.length ≤ L) : (toPoly p).degree < L := by
  induction p generalizing L with
  | nil => simp
  | cons a p ih =>
    cases L with
    | zero => simp at h
    | succ L =>
      have := ih (L := L) (by simpa using h)
      rw [toPoly_cons]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos L)
      · rw [degree_mul, degree_X]
        rcases eq_or_ne (toPoly p) 0 with h0 | h0
        · simp [h0]
        · rw [degree_eq_natDegree h0] at this ⊢
          have h1 : (toPoly p).natDegree < L := by exact_mod_cast this
          have : ((1 : ℕ) : WithBot ℕ) + ((toPoly p).natDegree : WithBot ℕ) =
              ((1 + (toPoly p).natDegree : ℕ) : WithBot ℕ) := by push_cast; ring
          rw [show (1 : WithBot ℕ) = ((1 : ℕ) : WithBot ℕ) from rfl, this]
          exact_mod_cast (by omega : 1 + (toPoly p).natDegree < L + 1)

lemma degree_lcombS_lt {L : ℕ} : ∀ (c : List S) (B : List (CPoly Rk)), (∀ a ∈ B, a.length ≤ L) →
    (lcombS ι c B).degree < L
  | [], B, _ => by simp [lcombS]
  | c :: cs, [], _ => by simp [lcombS]
  | c :: cs, a :: B, h => by
    have ih := degree_lcombS_lt cs B fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    simp only [lcombS, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ih)
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    rcases eq_or_ne c 0 with hc | hc
    · simp [hc, WithBot.bot_lt_coe]
    · rw [degree_C hc, zero_add, degree_map]
      exact degree_toPoly_lt (h a List.mem_cons_self)

lemma lcombS_zipWith_pad (L : ℕ) : ∀ (c : List S) (B R : List (CPoly Rk)),
    (∀ a ∈ B, a.length ≤ L) → B.length = R.length →
    lcombS ι c (List.zipWith (fun a r ↦ padL L a ++ r) B R) =
      lcombS ι c B + X ^ L * lcombS ι c R
  | [], B, R, _, _ => by simp [lcombS]
  | c :: cs, [], [], _, _ => by simp [lcombS]
  | c :: cs, a :: B, r :: R, h, hl => by
    have ih := lcombS_zipWith_pad L cs B R (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
      (by simpa using hl)
    simp only [List.zipWith_cons_cons, lcombS, List.sum_cons] at ih ⊢
    rw [ih, toPoly_append, length_padL, toPoly_padL (h a List.mem_cons_self), Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, map_X]
    ring
  | c :: cs, [], _ :: _, _, hl => by simp at hl
  | c :: cs, _ :: _, [], _, hl => by simp at hl

lemma length_glueU (n L : ℕ) : ∀ blocks : List (List (CPoly Rk)), (∀ B ∈ blocks, B.length = n) →
    (glueU n L blocks).length = n
  | [], _ => by simp [glueU]
  | B :: Bs, h => by
    simp only [glueU, List.length_zipWith, h B List.mem_cons_self,
      length_glueU n L Bs fun B' hB' ↦ h B' (List.mem_cons_of_mem _ hB'), min_self]

lemma lcombS_replicate_nil (c : List S) (n : ℕ) : lcombS ι c (List.replicate n []) = 0 := by
  induction c generalizing n with
  | nil => simp [lcombS]
  | cons c cs ih =>
    cases n with
    | zero => simp [lcombS]
    | succ n =>
      have := ih n
      simp only [List.replicate_succ, lcombS, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [this]; simp

/-- **Glued blocks vanish iff each block does.** -/
lemma lcombS_glueU (n L : ℕ) (c : List S) : ∀ blocks : List (List (CPoly Rk)),
    (∀ B ∈ blocks, B.length = n ∧ ∀ a ∈ B, a.length ≤ L) →
    (lcombS ι c (glueU n L blocks) = 0 ↔ ∀ B ∈ blocks, lcombS ι c B = 0)
  | [], _ => by simp [glueU, lcombS_replicate_nil]
  | B :: Bs, h => by
    have ih := lcombS_glueU n L c Bs fun B' hB' ↦ h B' (List.mem_cons_of_mem _ hB')
    obtain ⟨hBn, hBL⟩ := h B List.mem_cons_self
    have hlen : B.length = (glueU n L Bs).length := by
      rw [hBn, length_glueU n L Bs fun B' hB' ↦ (h B' (List.mem_cons_of_mem _ hB')).1]
    simp only [glueU]
    rw [lcombS_zipWith_pad ι L c B _ hBL hlen, List.forall_mem_cons, ← ih]
    have hdeg := degree_lcombS_lt ι c B hBL
    constructor
    · intro h0
      have hP : lcombS ι c B = 0 := by
        by_contra hne
        have hco := congrArg (fun P : S[X] ↦ P.coeff (lcombS ι c B).natDegree) h0
        simp only [coeff_add, coeff_X_pow_mul', coeff_zero] at hco
        have hlt : (lcombS ι c B).natDegree < L := by
          rw [degree_eq_natDegree hne] at hdeg; exact_mod_cast hdeg
        rw [if_neg (by omega), add_zero] at hco
        exact hne (leadingCoeff_eq_zero.mp hco)
      refine ⟨hP, ?_⟩
      rw [hP, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ X_ne_zero)
    · rintro ⟨h1, h2⟩
      rw [h1, h2, mul_zero, add_zero]

end Glue

lemma le_foldr_max (l : List ℕ) : ∀ a ∈ l, a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_max_left _ _
    · exact (ih a ha).trans (le_max_right _ _)

lemma le_maxLen (blocks : List (List (CPoly Rk))) : ∀ B ∈ blocks, ∀ a ∈ B, a.length ≤ maxLen blocks := by
  intro B hB a ha
  exact (le_foldr_max _ _ (List.mem_map_of_mem ha)).trans
    (le_foldr_max _ _ (List.mem_map.mpr ⟨B, hB, rfl⟩))

lemma toPoly_unitL (j : ℕ) : toPoly (unitL j : CPoly Rk) = X ^ j := by
  rw [unitL, toPoly_append]
  have : toPoly (List.replicate j (0 : Rk)) = 0 := by
    induction j with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp [this]

lemma lcombS_range_unitL {S : Type*} [Field S] (ι : Rk →+* S) :
    ∀ (c : List S), lcombS ι c ((List.range c.length).map unitL) = toPoly c := by
  classical
  intro c
  induction c using List.reverseRecOn with
  | nil => simp [lcombS]
  | append_singleton c x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
      List.map_singleton, lcombS_append ι _ _ _ _ (by simp), ih, toPoly_append, toPoly_unitL]
    simp

lemma coeff_lcombS {S : Type*} [Field S] (ι : Rk →+* S) (j : ℕ) :
    ∀ (β : List S) (ws : List (CPoly Rk)), (lcombS ι β ws).coeff j =
      (List.zipWith (fun b w ↦ b * ι (w.getD j 0)) β ws).sum
  | [], _ => by simp [lcombS]
  | _ :: _, [] => by simp [lcombS]
  | b :: β, w :: ws => by
    have ih := coeff_lcombS ι j β ws
    simp only [lcombS] at ih
    simp only [lcombS, List.zipWith_cons_cons, List.sum_cons, coeff_add, coeff_C_mul, coeff_map,
      coeff_toPoly, ih]

lemma lcombS_getD {S : Type*} [Field S] (ι : Rk →+* S) : ∀ (cols : List (CPoly Rk)) (w : CPoly Rk),
    lcombS ι ((List.range cols.length).map fun j ↦ ι (w.getD j 0)) cols = lcombS ι (w.map ι) cols
  | [], w => by simp [lcombS]
  | a :: as, w => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    cases w with
    | nil =>
      rw [lcombS_of_zero ι _ _ (by simp)]
      simp [lcombS]
    | cons x w =>
      have ih := lcombS_getD ι as w
      have e : ((fun j ↦ ι ((x :: w).getD j 0)) ∘ Nat.succ) = fun j ↦ ι (w.getD j 0) := by
        funext j; simp
      rw [e]
      simp only [List.getD_cons_zero, List.map_cons, lcombS, List.zipWith_cons_cons,
        List.sum_cons] at ih ⊢
      rw [ih]

/-- **Coordinates from the null-space basis**: a relation with coefficients in an extension `Kc`
of `Rk` is a `Kc`-combination of the basis vectors, coordinatewise. -/
lemma nullBasis_coeffs {Kc : Type*} [Field Kc] (ι : Rk →+* Kc) (cols : List (CPoly Rk))
    (cv : List Kc) (hl : cv.length = cols.length) (h0 : lcombS ι cv cols = 0) :
    ∃ β : List Kc, β.length = (nullBasis cols).length ∧
      ∀ j, cv.getD j 0 = ∑ k ∈ Finset.range (nullBasis cols).length,
        β.getD k 0 * ι (((nullBasis cols).getD k []).getD j 0) := by
  obtain ⟨β, hβ, heq⟩ := nullBasis_complete ι cols cv hl h0
  refine ⟨β, hβ, fun j ↦ ?_⟩
  have hsnd : (nsItems cols).map Prod.snd = (List.range cv.length).map unitL := by
    simp only [nsItems, List.map_map]
    rw [← hl]
    rfl
  rw [hsnd, lcombS_range_unitL] at heq
  have := congrArg (fun P : Kc[X] ↦ P.coeff j) heq
  simp only [coeff_toPoly] at this
  rw [this, coeff_lcombS, Tower.NestP.NestTower.zipWith_sum_range _ 0 [] _ _ hβ, hβ]

end MTK
