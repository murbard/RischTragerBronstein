import RischTragerBronstein.Computable.NullSpace

/-!
# `nullBasis` by an incremental echelon form, proved equal to the original

`CPoly.nullBasis vs` walks through the columns `vⱼ` and calls `linSolve` on the independent
columns found so far for every new column: the elimination is redone from scratch each time
(cubic in the number of columns, times the column length).

`CPoly.nullBasisInc` keeps, next to the state of `nullBasis` (`nsStep`), an echelon form of the
independent columns: rows `r` with a pivot position `d` (`r[d] ≠ 0`, later rows vanish at `d`)
and the combination `κ` of the independent columns giving `r`. A new column is reduced by the
rows once; if the rest vanishes, the accumulated combination is the solution of the linear
system (unique, the independent columns being independent), else the rest is a new row.

* `CPoly.Inc.incStep_spec`: one step of `nullBasisInc` performs `nsStep` on the state of `nullBasis`
  and keeps the echelon invariant `IncInv`;
* **`CPoly.nullBasis_eq_inc : nullBasis vs = nullBasisInc vs`**;
* `@[csimp] CPoly.nullBasis_eq_nullBasisInc : @nullBasis = @nullBasisInc`: every module
  compiled after this one is imported runs the incremental version.
-/

open Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace CPoly

variable {R : Type*} [Field R] [DecidableEq R]

/-! ### The algorithm -/

namespace Inc

/-- Index of the first non-zero entry (offset `i`). -/
def firstNZ : List R → ℕ → Option ℕ
  | [], _ => none
  | a :: l, i => if a = 0 then firstNZ l (i + 1) else some i

/-- Reduce `(w, acc)` by one echelon row `(r, d, κ)`: remove the `d` entry of `w`, recording
the multiple of `κ` in `acc`. -/
def incRedStep (s : CPoly R × CPoly R) (p : CPoly R × ℕ × CPoly R) : CPoly R × CPoly R :=
  let f := s.1.getD p.2.1 0 / p.1.getD p.2.1 0
  if f = 0 then s else (sub s.1 (smul f p.1), add s.2 (smul f p.2.2))

/-- Reduce by all echelon rows, in order. -/
def incRed (piv : List (CPoly R × ℕ × CPoly R)) (s : CPoly R × CPoly R) : CPoly R × CPoly R :=
  piv.foldl incRedStep s

/-- `c` padded with zeros to length `n`. -/
def padTo (c : CPoly R) (n : ℕ) : CPoly R := c ++ List.replicate (n - c.length) 0

/-- One step: the `nsStep` state and the echelon rows. -/
def incStep (s : (List (CPoly R × CPoly R) × List (CPoly R)) × List (CPoly R × ℕ × CPoly R))
    (x : CPoly R × CPoly R) :
    (List (CPoly R × CPoly R) × List (CPoly R)) × List (CPoly R × ℕ × CPoly R) :=
  let k := s.1.1.length
  let wa := incRed s.2 (x.1, [])
  match firstNZ wa.1 0 with
  | none => ((s.1.1, s.1.2 ++ [sub x.2 (lcombL (padTo wa.2 k) (s.1.1.map Prod.snd))]), s.2)
  | some d => ((s.1.1 ++ [x], s.1.2), s.2 ++ [(wa.1, d, add (neg wa.2) (unitL k))])

end Inc

open Inc in
/-- **`nullBasis` by an incremental echelon form.** -/
def nullBasisInc (vs : List (CPoly R)) : List (CPoly R) :=
  ((nsItems vs).foldl incStep (([], []), [])).1.2

namespace Inc

/-! ### List lemmas -/

lemma firstNZ_none : ∀ (l : List R) (i : ℕ), firstNZ l i = none → toPoly l = 0
  | [], _, _ => by simp
  | a :: l, i, h => by
    unfold firstNZ at h
    split_ifs at h with ha
    rw [toPoly_cons, ha, firstNZ_none l (i + 1) h]; simp

lemma firstNZ_some : ∀ (l : List R) (i d : ℕ), firstNZ l i = some d →
    i ≤ d ∧ l.getD (d - i) 0 ≠ 0
  | [], _, _, h => by simp [firstNZ] at h
  | a :: l, i, d, h => by
    unfold firstNZ at h
    split_ifs at h with ha
    · obtain ⟨h1, h2⟩ := firstNZ_some l (i + 1) d h
      refine ⟨by omega, ?_⟩
      have : d - i = (d - (i + 1)) + 1 := by omega
      rw [this]
      simpa using h2
    · simp only [Option.some.injEq] at h
      subst h
      simpa using ha

lemma getD_sub' (p q : CPoly R) (d : ℕ) : (sub p q).getD d 0 = p.getD d 0 - q.getD d 0 := by
  rw [← coeff_toPoly, ← coeff_toPoly, ← coeff_toPoly, toPoly_sub, coeff_sub]

lemma getD_smul' (c : R) (p : CPoly R) (d : ℕ) : (smul c p).getD d 0 = c * p.getD d 0 := by
  rw [← coeff_toPoly, ← coeff_toPoly, toPoly_smul, coeff_C_mul]

lemma length_add' : ∀ (p q : CPoly R), (add p q).length = max p.length q.length
  | [], q => by simp [add]
  | a :: p, [] => by simp [add]
  | a :: p, b :: q => by
    simp only [add, List.length_cons, length_add' p q]
    omega

lemma length_neg' (p : CPoly R) : (neg p).length = p.length := by
  simp [neg, smul]

lemma length_smul' (c : R) (p : CPoly R) : (smul c p).length = p.length := by
  simp [smul]

lemma lcomb_nil_right' (c : List R) : lcomb c ([] : List (CPoly R)) = 0 := by
  cases c <;> simp [lcomb]

lemma lcomb_append_le : ∀ (c : List R) (A B : List (CPoly R)), c.length ≤ A.length →
    lcomb c (A ++ B) = lcomb c A
  | [], A, B, _ => by simp [lcomb]
  | γ :: c, [], B, h => by simp at h
  | γ :: c, a :: A, B, h => by
    have ih := lcomb_append_le c A B (by simpa using h)
    simp only [lcomb, List.cons_append, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]

lemma lcomb_append_single : ∀ (c : List R) (A : List (CPoly R)) (x : CPoly R),
    lcomb c (A ++ [x]) = lcomb (c.take A.length) A + C (c.getD A.length 0) * toPoly x
  | [], A, x => by simp [lcomb]
  | γ :: c, [], x => by simp [lcomb]
  | γ :: c, a :: A, x => by
    have ih := lcomb_append_single c A x
    simp only [lcomb, List.cons_append, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
      List.take_succ_cons, List.getD_cons_succ] at ih ⊢
    rw [ih]; ring

lemma lcomb_replicate_zero' : ∀ (n : ℕ) (A : List (CPoly R)), lcomb (List.replicate n 0) A = 0
  | 0, A => by simp [lcomb]
  | n + 1, [] => by simp [lcomb]
  | n + 1, a :: A => by
    have ih := lcomb_replicate_zero' n A
    simp only [lcomb, List.replicate_succ, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp

lemma lcomb_padTo : ∀ (c : List R) (n : ℕ) (A : List (CPoly R)), lcomb (padTo c n) A = lcomb c A
  | [], n, A => by
    rw [padTo, List.nil_append, List.length_nil, Nat.sub_zero, lcomb_replicate_zero']
    simp [lcomb]
  | γ :: c, n, [] => by simp [padTo, lcomb]
  | γ :: c, n, a :: A => by
    have ih := lcomb_padTo c (n - 1) A
    have hr : n - (γ :: c).length = n - 1 - c.length := by simp; omega
    simp only [padTo, lcomb, List.cons_append, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [hr, ih]

lemma length_padTo (c : List R) (n : ℕ) (h : c.length ≤ n) : (padTo c n).length = n := by
  simp [padTo]; omega

lemma lcomb_neg' (a : CPoly R) (vs : List (CPoly R)) : lcomb (neg a) vs = -lcomb a vs := by
  rw [neg, lcomb_smul1, C_neg, C_1]; ring

lemma lcombS_id' (cs : List R) (vs : List (CPoly R)) :
    lcombS (RingHom.id R) cs vs = lcomb cs vs := by
  simpa using lcombS_map_ns (RingHom.id R) cs vs

/-! ### Reduction by the echelon rows -/

lemma incRed_cons (p : CPoly R × ℕ × CPoly R) (ps : List (CPoly R × ℕ × CPoly R))
    (s : CPoly R × CPoly R) : incRed (p :: ps) s = incRed ps (incRedStep s p) := rfl

lemma incRed_sem (P : List (CPoly R)) : ∀ (piv : List (CPoly R × ℕ × CPoly R)),
    (∀ p ∈ piv, toPoly p.1 = lcomb p.2.2 P) → ∀ s : CPoly R × CPoly R,
    toPoly (incRed piv s).1 + lcomb (incRed piv s).2 P = toPoly s.1 + lcomb s.2 P
  | [], _, s => rfl
  | p :: ps, h, s => by
    rw [incRed_cons, incRed_sem P ps (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))]
    unfold incRedStep
    dsimp only
    split_ifs
    · rfl
    · rw [toPoly_sub, toPoly_smul, lcomb_add1, lcomb_smul1, h p List.mem_cons_self]; ring

lemma incRed_len (n : ℕ) : ∀ (piv : List (CPoly R × ℕ × CPoly R)),
    (∀ p ∈ piv, p.2.2.length ≤ n) → ∀ s : CPoly R × CPoly R, s.2.length ≤ n →
    (incRed piv s).2.length ≤ n
  | [], _, s, hs => hs
  | p :: ps, h, s, hs => by
    rw [incRed_cons]
    refine incRed_len n ps (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)) _ ?_
    unfold incRedStep
    dsimp only
    split_ifs
    · exact hs
    · rw [length_add', length_smul']
      exact max_le hs (h p List.mem_cons_self)

lemma incRed_keep (d : ℕ) : ∀ (piv : List (CPoly R × ℕ × CPoly R)),
    (∀ p ∈ piv, p.1.getD d 0 = 0) → ∀ s : CPoly R × CPoly R, s.1.getD d 0 = 0 →
    (incRed piv s).1.getD d 0 = 0
  | [], _, s, hs => hs
  | p :: ps, h, s, hs => by
    rw [incRed_cons]
    refine incRed_keep d ps (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)) _ ?_
    unfold incRedStep
    dsimp only
    split_ifs
    · exact hs
    · rw [getD_sub', getD_smul', hs, h p List.mem_cons_self]; ring

lemma incRedStep_kill (s : CPoly R × CPoly R) (p : CPoly R × ℕ × CPoly R)
    (hp : p.1.getD p.2.1 0 ≠ 0) : (incRedStep s p).1.getD p.2.1 0 = 0 := by
  unfold incRedStep
  dsimp only
  split_ifs with hf
  · rcases div_eq_zero_iff.mp hf with h | h
    · exact h
    · exact absurd h hp
  · rw [getD_sub', getD_smul']
    field_simp
    ring

/-- After the reduction, the rest vanishes at every pivot position. -/
lemma incRed_zero : ∀ (piv : List (CPoly R × ℕ × CPoly R)),
    piv.Pairwise (fun p q ↦ q.1.getD p.2.1 0 = 0) → (∀ p ∈ piv, p.1.getD p.2.1 0 ≠ 0) →
    ∀ s : CPoly R × CPoly R, ∀ p ∈ piv, (incRed piv s).1.getD p.2.1 0 = 0
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hpw, hnz, s, p, hp => by
    rw [List.pairwise_cons] at hpw
    rw [incRed_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact incRed_keep _ ps hpw.1 _ (incRedStep_kill s p (hnz p List.mem_cons_self))
    · exact incRed_zero ps hpw.2 (fun r hr ↦ hnz r (List.mem_cons_of_mem _ hr)) _ p hp

/-! ### The invariant -/

/-- The echelon invariant over the independent columns `P = st.1.map Prod.fst`. -/
def IncInv (st : List (CPoly R × CPoly R) × List (CPoly R))
    (piv : List (CPoly R × ℕ × CPoly R)) : Prop :=
  (∀ p ∈ piv, toPoly p.1 = lcomb p.2.2 (st.1.map Prod.fst)) ∧
  (∀ p ∈ piv, p.2.2.length ≤ st.1.length) ∧
  (∀ p ∈ piv, p.1.getD p.2.1 0 ≠ 0) ∧
  piv.Pairwise (fun p q ↦ q.1.getD p.2.1 0 = 0) ∧
  ∀ c : List R, (∀ p ∈ piv, (lcomb c (st.1.map Prod.fst)).coeff p.2.1 = 0) →
    lcomb c (st.1.map Prod.fst) = 0

lemma incInv_nil : IncInv (([], []) : List (CPoly R × CPoly R) × List (CPoly R)) [] := by
  refine ⟨by simp, by simp, by simp, List.Pairwise.nil, fun c _ ↦ ?_⟩
  simp [lcomb_nil_right']

/-- **One incremental step is `nsStep`, and keeps the invariants.** -/
theorem incStep_spec (L : List (CPoly R × CPoly R))
    (s : (List (CPoly R × CPoly R) × List (CPoly R)) × List (CPoly R × ℕ × CPoly R))
    (x : CPoly R × CPoly R) (hN : NsInv (RingHom.id R) L s.1) (hI : IncInv s.1 s.2) :
    (incStep s x).1 = nsStep s.1 x ∧ NsInv (RingHom.id R) (L ++ [x]) (incStep s x).1 ∧
      IncInv (incStep s x).1 (incStep s x).2 := by
  obtain ⟨st, piv⟩ := s
  obtain ⟨hI1, hI5, hI2, hI3, hI4⟩ := hI
  dsimp only at hN hI1 hI5 hI2 hI3 hI4 ⊢
  set P := st.1.map Prod.fst with hP
  have hPl : P.length = st.1.length := by simp [hP]
  set wa := incRed piv (x.1, []) with hwa
  have hsem : toPoly wa.1 + lcomb wa.2 P = toPoly x.1 := by
    have := incRed_sem P piv hI1 (x.1, [])
    simpa [lcomb] using this
  have hlen : wa.2.length ≤ st.1.length := incRed_len _ piv hI5 (x.1, []) (by simp)
  have hzero : ∀ p ∈ piv, wa.1.getD p.2.1 0 = 0 := incRed_zero piv hI3 hI2 _
  have hstep : incStep (st, piv) x = match firstNZ wa.1 0 with
      | none => ((st.1, st.2 ++ [sub x.2 (lcombL (padTo wa.2 st.1.length) (st.1.map Prod.snd))]),
          piv)
      | some d => ((st.1 ++ [x], st.2), piv ++ [(wa.1, d, add (neg wa.2) (unitL st.1.length))]) :=
    rfl
  have hstepN := nsInv_step (RingHom.id R) L st x hN
  cases hf : firstNZ wa.1 0 with
  | none =>
    have hw0 : toPoly wa.1 = 0 := firstNZ_none _ _ hf
    rw [hw0, zero_add] at hsem
    -- the padded accumulated combination solves the system
    set a := padTo wa.2 st.1.length with ha
    have hal : a.length = P.length := by rw [hPl]; exact length_padTo _ _ hlen
    have hsol : lcomb a P = toPoly x.1 := by rw [ha, lcomb_padTo, hsem]
    have hne : linSolve P x.1 ≠ none :=
      linSolve_complete_map (RingHom.id R) P x.1 a hal (by rw [lcombS_id', hsol]; simp)
    obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨hl', hs'⟩ := linSolve_sound _ _ _ ha'
    have heq : a' = a := by
      set α := List.zipWith (· + ·) a' (a.map ((-1 : R) * ·)) with hα
      have hαl : α.length = st.1.length := by
        simp only [hα, List.length_zipWith, List.length_map, hl', hal, hPl, min_self]
      have h0 : lcombS (RingHom.id R) α (st.1.map Prod.fst) = 0 := by
        rw [hα, lcombS_add _ _ _ _ (by simp [hl', hal]), lcombS_mapMul, lcombS_id',
          lcombS_id', ← hP, hs', hsol]
        simp
      have hz := hN.1 α hαl h0
      apply List.ext_getElem (by rw [hl', hal])
      intro i hi1 hi2
      have hi : i < α.length := by simp [hα]; omega
      have := hz (α[i]) (List.getElem_mem hi)
      simp only [hα, List.getElem_zipWith, List.getElem_map] at this
      linear_combination this
    have hns : nsStep st x =
        (st.1, st.2 ++ [sub x.2 (lcombL a (st.1.map Prod.snd))]) := by
      rw [nsStep, ← hP, ha']; dsimp only; rw [heq]
    rw [hns] at hstepN
    rw [hstep, hf]
    exact ⟨hns.symm, hstepN, hI1, hI5, hI2, hI3, hI4⟩
  | some d =>
    obtain ⟨-, hd⟩ := firstNZ_some _ _ _ hf
    rw [Nat.sub_zero] at hd
    have hwne : toPoly wa.1 ≠ 0 := by
      intro h0
      rw [← coeff_toPoly, h0, coeff_zero] at hd
      exact hd rfl
    -- no solution: a solution would make the rest a combination vanishing at all pivots
    have hnone : linSolve P x.1 = none := by
      cases h : linSolve P x.1 with
      | none => rfl
      | some a' =>
        exfalso
        obtain ⟨-, hs'⟩ := linSolve_sound _ _ _ h
        have hw : toPoly wa.1 = lcomb (sub a' wa.2) P := by
          rw [lcomb_sub1, hs', ← hsem]; ring
        refine hwne (hw.trans (hI4 _ fun p hp ↦ ?_))
        rw [← hw, coeff_toPoly]
        exact hzero p hp
    have hns : nsStep st x = (st.1 ++ [x], st.2) := by
      rw [nsStep, ← hP, hnone]
    rw [hns] at hstepN
    rw [hstep, hf]
    refine ⟨hns.symm, hstepN, ?_⟩
    have hP' : (st.1 ++ [x]).map Prod.fst = P ++ [x.1] := by simp [hP]
    have hκ : toPoly wa.1 = lcomb (add (neg wa.2) (unitL st.1.length)) (P ++ [x.1]) := by
      rw [lcomb_add1, lcomb_neg', lcomb_append_le _ _ _ (by rw [hPl]; exact hlen),
        lcomb_unitL _ _ (by simp [hPl])]
      have : (P ++ [x.1]).getD st.1.length [] = x.1 := by
        rw [← hPl]; simp
      rw [this, ← hsem]; ring
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, ?_, fun c hc ↦ ?_⟩
    · rw [hP']
      rcases List.mem_append.mp hp with hp | hp
      · rw [hI1 p hp, lcomb_append_le _ _ _ (by rw [hPl]; exact hI5 p hp)]
      · simp only [List.mem_singleton] at hp; subst hp; exact hκ
    · rcases List.mem_append.mp hp with hp | hp
      · have := hI5 p hp; simp; omega
      · simp only [List.mem_singleton] at hp; subst hp
        simp only [length_add', length_neg', unitL, List.length_append, List.length_replicate,
          List.length_cons]
        omega
    · rcases List.mem_append.mp hp with hp | hp
      · exact hI2 p hp
      · simp only [List.mem_singleton] at hp; subst hp; exact hd
    · rw [List.pairwise_append]
      refine ⟨hI3, List.pairwise_singleton _ _, fun p hp q hq ↦ ?_⟩
      simp only [List.mem_singleton] at hq; subst hq
      exact hzero p hp
    · -- a combination of `P ++ [x.1]` vanishing at all pivots is zero
      rw [hP'] at hc ⊢
      set γ := c.getD P.length 0 with hγ
      have hv : lcomb c (P ++ [x.1]) =
          lcomb (add (c.take P.length) (smul γ wa.2)) P + C γ * toPoly wa.1 := by
        rw [lcomb_append_single, lcomb_add1, lcomb_smul1, ← hsem]; ring
      have hu : lcomb (add (c.take P.length) (smul γ wa.2)) P = 0 := by
        refine hI4 _ fun p hp ↦ ?_
        have h1 := hc p (List.mem_append_left _ hp)
        rw [hv, coeff_add, coeff_C_mul, coeff_toPoly, hzero p hp, mul_zero, add_zero] at h1
        exact h1
      have h2 := hc (wa.1, d, add (neg wa.2) (unitL st.1.length))
        (List.mem_append_right _ (List.mem_singleton_self _))
      rw [hv, hu, zero_add, coeff_C_mul, coeff_toPoly] at h2
      have hγ0 : γ = 0 := (mul_eq_zero.mp h2).resolve_right hd
      rw [hv, hu, hγ0, C_0, zero_mul, add_zero]

/-- The incremental fold computes the fold of `nsStep`. -/
theorem incFold_spec : ∀ (Rs L : List (CPoly R × CPoly R))
    (s : (List (CPoly R × CPoly R) × List (CPoly R)) × List (CPoly R × ℕ × CPoly R)),
    NsInv (RingHom.id R) L s.1 → IncInv s.1 s.2 → (Rs.foldl incStep s).1 = Rs.foldl nsStep s.1
  | [], _, _, _, _ => rfl
  | x :: Rs, L, s, hN, hI => by
    obtain ⟨h1, h2, h3⟩ := incStep_spec L s x hN hI
    rw [List.foldl_cons, List.foldl_cons, ← h1]
    exact incFold_spec Rs (L ++ [x]) _ h2 h3

end Inc

open Inc in
/-- **The incremental null space basis is the original one.** -/
theorem nullBasis_eq_inc (vs : List (CPoly R)) : nullBasis vs = nullBasisInc vs := by
  unfold nullBasis nullBasisInc
  rw [incFold_spec (nsItems vs) [] (([], []), []) (nsInv_nil _) incInv_nil]

/-- **The compiled `nullBasis` is the incremental one.** -/
@[csimp] theorem nullBasis_eq_nullBasisInc : @nullBasis = @nullBasisInc := by
  funext R _ _ vs
  exact nullBasis_eq_inc vs

end CPoly
