import RischTragerBronstein.Mixed.NKExactWitE
import RischTragerBronstein.Mixed.NKExactTGQ230

/-!
# (a230) The witness of the exact part on the rows `nkRowsQ`

`exactTLEVSWQ`: `exactTLEVSW` (`Mixed/NKExactWitE.lean`: the exact test in a basis `w = T θ` at an
exponential level, with its solution read in the power basis) on the operations `MOq` (the
checked fast reduction, `Mixed/NKExactTGQ230.lean`); **`exactTLEVSWQ_valid`**: every witness is an
explicit exact part in the power basis (`ExW`), the statement of `exactTLEVSW_valid`;
`exactTLEVSWQ_eq_tgWQ`: it is its exact test on the data `tgWQ` of the rows `nkRowsQ`.

The proof is that of `exactTLEVSW_valid`, for the model `MPq`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Curves.MT

open Sup Curves.LT Tower.Sys Tower.NestP Tower.NestM Tower.NestX CPoly

section Defs

variable (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m)

/-- Coordinates in the basis `wᵢ = ∑ₖ Tᵢₖ θᵏ` as coordinates in the power basis (operations
`MOq`). -/
def thetaYQ (m N : ℕ) (Tc : List (List (LC (m + 1)))) (Y : List (LC (m + 1))) : List (LC (m + 1)) :=
  (List.range N).map fun k ↦ lsumC (MOq Fc ks (m + 1)) ((List.range N).map fun i ↦
    (MOq Fc ks (m + 1)).mul (Y.getD i (MOq Fc ks (m + 1)).zero)
      ((Tc.getD i []).getD k (MOq Fc ks (m + 1)).zero))

/-- **`exactTLEVSW` on the operations `MOq`** (the witness of the exact part in the power basis). -/
def exactTLEVSWQ (m : ℕ) (a : LC m) (solve : SysSolver m) (r : ℕ → ℤ) (C Ci : List (List (LC m)))
    (dg0 : List (ℚ × ℚ × LC m)) (P : GPoly (LC (m + 1)))
    (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) (gs : List (List (LC (m + 1)))) :
    Option (Option (List ℚ × List (LC (m + 1)))) :=
  let O1 := MOq Fc ks (m + 1)
  let N := P.length - 1
  let tm : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Tc.getD i []).getD j O1.zero
  let ti : ℕ → ℕ → LC (m + 1) := fun i j ↦ (Ti.getD i []).getD j O1.zero
  if !(O1.isZero (O1.add (P.getD N O1.zero) (O1.neg O1.one))) || N = 0 ||
    !(prodIdCQ Fc ks m N tm ti && prodIdCQ Fc ks m N ti tm) then none else
  match dThetaC O1 P with
  | none => none
  | some dθ =>
    let mθ : ℕ → ℕ → LC (m + 1) := fun i j ↦ (dPowC O1 P dθ i).getD j O1.zero
    let Mw := (List.range N).map fun i ↦ (List.range N).map fun j ↦
      lsumC O1 ((List.range N).map fun l ↦ O1.mul (O1.add (O1.deriv (tm i l))
        (lsumC O1 ((List.range N).map fun k ↦ O1.mul (tm i k) (mθ k l)))) (ti l j))
    let cw : List (LC (m + 1)) → List (LC (m + 1)) := fun g ↦ (List.range N).map fun j ↦
      lsumC O1 ((List.range N).map fun k ↦ O1.mul (g.getD k O1.zero) (ti k j))
    (exactWREVLSW Fc ks m a solve N (Mw.map fun l ↦ l.map (redQ Fc ks m))
      ((cw f).map (redQ Fc ks m)) (gs.map fun g ↦ (cw g).map (redQ Fc ks m)) r C Ci dg0).map
        (Option.map fun w ↦ (w.1, thetaYQ Fc ks m N Tc w.2))

/-- **`exactTLEVSWQ` without parameters is its exact test on the data `tgWQ` of the rows
`nkRowsQ`.** -/
theorem exactTLEVSWQ_eq_tgWQ (m : ℕ) (a : LC m) (solve : SysSolver m) (r : ℕ → ℤ)
    (C Ci : List (List (LC m))) (dg0 : List (ℚ × ℚ × LC m)) (P : GPoly (LC (m + 1)))
    (Tc Ti : List (List (LC (m + 1)))) (f : List (LC (m + 1))) :
    exactTLEVSWQ Fc ks m a solve r C Ci dg0 P Tc Ti f [] =
      match tgWQ Fc ks m P Tc Ti f (nkRowsQ Fc ks m P) with
      | none => none
      | some d => (exactWREVLSW Fc ks m a solve d.1 (d.2.1.map fun l ↦ l.map (redQ Fc ks m))
          (d.2.2.map (redQ Fc ks m)) [] r C Ci dg0).map
            (Option.map fun w ↦ (w.1, thetaYQ Fc ks m d.1 Tc w.2)) := by
  unfold exactTLEVSWQ tgWQ nkRowsQ
  dsimp only
  split_ifs
  · rfl
  rcases dThetaC (MOq Fc ks (m + 1)) P with _ | dθ
  · rfl
  simp only [Option.map_some, List.map_nil]
  rw [mwFast_eq]
  rfl

end Defs

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L) (m : ℕ) (h1 : T.Tr (m + 1))

/-- `ExW` written with the model `MPq` (the values are the same). -/
def ExWQ (N : ℕ) (θw : ℕ → L) (f : List (LC (m + 1)))
    (gs : List (List (LC (m + 1)))) (w : List ℚ × List (LC (m + 1))) : Prop :=
  (∑ i ∈ Finset.range N,
      (((T.MPq (m + 1) h1).sem (w.2.getD i (MOq Fc ks (m + 1)).zero) : T.F (m + 1)) : L) * θw i)′ =
    ∑ j ∈ Finset.range N,
      (((T.MPq (m + 1) h1).sem (f.getD j (MOq Fc ks (m + 1)).zero) : L) -
        ∑ i ∈ Finset.range gs.length, ((w.1.getD i 0 : ℚ) : L) *
          ((T.MPq (m + 1) h1).sem ((gs.getD i []).getD j (MOq Fc ks (m + 1)).zero) : L)) * θw j

lemma exW_of_Q (N : ℕ) (θw : ℕ → L) (f : List (LC (m + 1)))
    (gs : List (List (LC (m + 1)))) (w : List ℚ × List (LC (m + 1)))
    (h : T.ExWQ m h1 N θw f gs w) : T.ExW m h1 N θw f gs w := h

/-- `redQ` keeps the value (model `MPq`). -/
lemma sem_getD_map_redQQ {m : ℕ} (h1 : T.Tr (m + 1)) (l : List (LC (m + 1))) (j : ℕ) :
    (T.MPq (m + 1) h1).sem ((l.map (redQ Fc ks m)).getD j (MOq Fc ks (m + 1)).zero) =
      (T.MPq (m + 1) h1).sem (l.getD j (MOq Fc ks (m + 1)).zero) :=
  T.sem_getD_map_redQ h1 l j

set_option maxHeartbeats 3200000 in
/-- `exactTLEVSWQ_valid`, written with the model `MPq`. -/
theorem exactTLEVSWQ_valid0 (hm : m < T.n) {a : LC m} (hk : ks m = .exp a)
    (htr : Transcendental (T.F m) (T.ts m))
    (solve : SysSolver m)
    (hspec : T.SolverSpecB m h1.of_succ 0 ((T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a)) solve)
    (hom : ∀ z : T.F m, z ≠ 0 → ∀ j : ℤ, j ≠ 0 →
      z′ + (j : T.F m) * (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) * z ≠ 0)
    (r : ℕ → ℤ) (C Ci : List (List (LC m)))
    (dg0 : List (ℚ × ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (θ : L) (hP : T.evθQ m h1 θ P = 0)
    (hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range (P.length - 1), (a j : L) * θ ^ j = 0 →
      ∀ j < P.length - 1, a j = 0)
    (Tc Ti : List (List (LC (m + 1)))) (gs : List (List (LC (m + 1))))
    (wt : List ℚ × List (LC (m + 1)))
    (hres : exactTLEVSWQ Fc ks m a solve r C Ci dg0 P Tc Ti f gs = some (some wt)) :
    T.ExWQ m h1 (P.length - 1) (fun k ↦ θ ^ k) f gs wt := by
  classical
  unfold exactTLEVSWQ at hres
  simp only at hres
  split_ifs at hres with hPc0
  split at hres
  · exact absurd hres (by simp)
  rename_i dθ hd
  have hPc : ¬((!(MOq Fc ks (m + 1)).isZero ((MOq Fc ks (m + 1)).add
      (P.getD (P.length - 1) (MOq Fc ks (m + 1)).zero) ((MOq Fc ks (m + 1)).neg
        (MOq Fc ks (m + 1)).one)) || decide (P.length - 1 = 0)) = true) := by
    intro h; apply hPc0; simp only [Bool.or_eq_true] at h ⊢; exact Or.inl h
  have hok : ((prodIdCQ Fc ks m (P.length - 1) (fun i j ↦ (Tc.getD i []).getD j (MOq Fc ks (m + 1)).zero)
      (fun i j ↦ (Ti.getD i []).getD j (MOq Fc ks (m + 1)).zero) &&
      prodIdCQ Fc ks m (P.length - 1) (fun i j ↦ (Ti.getD i []).getD j (MOq Fc ks (m + 1)).zero)
      (fun i j ↦ (Tc.getD i []).getD j (MOq Fc ks (m + 1)).zero)) = true) := by
    by_contra h; apply hPc0; simp only [Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
    right; simpa using h
  set O1 := MOq Fc ks (m + 1) with hO1
  set M1 := T.MPq (m + 1) h1 with hM1
  -- `P` is monic of degree `(P.length - 1)`
  have hPc' : O1.isZero (O1.add (P.getD (P.length - 1) O1.zero) (O1.neg O1.one)) = true ∧ (P.length - 1) ≠ 0 := by
    revert hPc
    cases O1.isZero (O1.add (P.getD (P.length - 1) O1.zero) (O1.neg O1.one)) <;> simp
  have hlead : M1.sem (P.getD (P.length - 1) O1.zero) = 1 := by
    have := (M1.isZero_iff _).mp hPc'.1
    rw [M1.sem_add, M1.sem_neg, M1.sem_one, add_neg_eq_zero] at this
    exact this
  have hPlen : P.length = (P.length - 1) + 1 := by
    have : P ≠ [] := fun h0' ↦ by rw [h0'] at hPc'; exact hPc'.2 rfl
    have := List.length_pos_of_ne_nil this
    omega
  have hPdeg : (GPoly.toPoly M1 P).natDegree = (P.length - 1) := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_toPoly_sem, List.getD_eq_default _ _ (by
        have : (P.length - 1) < k := by exact_mod_cast hk
        omega), M1.sem_zero]
    · exact le_natDegree_of_ne_zero (by rw [coeff_toPoly_sem, hlead]; exact one_ne_zero)
  have hPm : (GPoly.toPoly M1 P).Monic := by
    rw [Monic, leadingCoeff, hPdeg, coeff_toPoly_sem, hlead]
  set N := P.length - 1 with hN
  have hN0 : N ≠ 0 := hPc'.2
  have hok' : prodIdCQ Fc ks m N (fun i j ↦ (Tc.getD i []).getD j O1.zero)
      (fun i j ↦ (Ti.getD i []).getD j O1.zero) = true ∧
      prodIdCQ Fc ks m N (fun i j ↦ (Ti.getD i []).getD j O1.zero)
      (fun i j ↦ (Tc.getD i []).getD j O1.zero) = true := by
    revert hok
    cases prodIdCQ Fc ks m N (fun i j ↦ (Tc.getD i []).getD j O1.zero)
      (fun i j ↦ (Ti.getD i []).getD j O1.zero) <;>
    cases prodIdCQ Fc ks m N (fun i j ↦ (Ti.getD i []).getD j O1.zero)
      (fun i j ↦ (Tc.getD i []).getD j O1.zero) <;> simp
  -- the values
  set t : ℕ → ℕ → L := fun i j ↦ (M1.sem ((Tc.getD i []).getD j O1.zero) : L) with ht
  set s : ℕ → ℕ → L := fun i j ↦ (M1.sem ((Ti.getD i []).getD j O1.zero) : L) with hs
  have hts := T.prodIdC_soundQ m h1 N _ _ hok'.1
  have hst := T.prodIdC_soundQ m h1 N _ _ hok'.2
  set w : ℕ → L := fun i ↦ ∑ k ∈ Finset.range N, t i k * θ ^ k with hw
  have hθw : ∀ l < N, θ ^ l = ∑ j ∈ Finset.range N, s l j * w j := fun l hl ↦
    (sum_inv_basis N t s (fun k ↦ θ ^ k) hst l hl).symm
  have hθd := fun i ↦ T.deriv_θ_pow_sumQ m h1 θ P hP hPm dθ hd i
  rw [hPdeg] at hθd
  -- the derivation matrix of `w`
  have hwd : ∀ i < N, (w i)′ = ∑ j ∈ Finset.range N,
      ((M1.sem ((((List.range N).map fun i ↦ (List.range N).map fun j ↦
        lsumC O1 ((List.range N).map fun l ↦ O1.mul (O1.add (O1.deriv ((Tc.getD i []).getD l O1.zero))
          (lsumC O1 ((List.range N).map fun k ↦ O1.mul ((Tc.getD i []).getD k O1.zero)
            ((dPowC O1 P dθ k).getD l O1.zero)))) ((Ti.getD l []).getD j O1.zero))).getD i []).getD
              j O1.zero) : T.F (m + 1)) : L) * w j := by
    intro i hi
    have hA : (w i)′ = ∑ l ∈ Finset.range N, (((M1.sem ((Tc.getD i []).getD l O1.zero))′ : T.F (m + 1)) +
        ∑ k ∈ Finset.range N, t i k * (T.MθQ m h1 P dθ k l : L)) * θ ^ l := by
      rw [hw, map_sum]
      simp only [Derivation.leibniz, smul_eq_mul]
      rw [Finset.sum_add_distrib]
      simp only [add_mul, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]; rfl
      · rw [Finset.sum_congr rfl fun k hk ↦ by rw [hθd k, Finset.mul_sum], Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hA]
    refine (Finset.sum_congr rfl fun l hl ↦ by rw [hθw l (Finset.mem_range.mp hl)]).trans ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [NestTower.getD_range_map _ _ hi, NestTower.getD_range_map _ _ (Finset.mem_range.mp hj),
      T.sem_lsum_rangeQ m h1]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hO1, (T.MPq (m + 1) h1).sem_mul, (T.MPq (m + 1) h1).sem_add,
      (T.MPq (m + 1) h1).sem_deriv, T.sem_lsum_rangeQ m h1,
      IntermediateField.coe_mul, IntermediateField.coe_add, AddSubmonoidClass.coe_finsetSum,
      MTower.coe_deriv, MθQ, ht, hs, Finset.sum_mul]
    ring
  -- independence of `w`
  have hindw : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range N, (a j : L) * w j = 0 →
      ∀ j < N, a j = 0 := by
    intro a ha j hj
    have h0 : ∑ k ∈ Finset.range N, ((∑ i ∈ Finset.range N, a i * M1.sem ((Tc.getD i []).getD k O1.zero) :
        T.F (m + 1)) : L) * θ ^ k = 0 := by
      rw [← ha, hw]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hz := hind _ h0
    have := coords_inv N t s (fun i ↦ (a i : L)) hts j hj
    apply Subtype.ext
    change (a j : L) = 0
    rw [← this]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have := congrArg (fun z : T.F (m + 1) ↦ (z : L)) (hz k (Finset.mem_range.mp hk))
    push_cast at this
    simp only [ht]
    rw [this, zero_mul]
  -- the coordinates in the basis `w`
  have ecoords : ∀ l : List (LC (m + 1)), ∑ j ∈ Finset.range N,
        ((M1.sem ((((List.range N).map fun j ↦ lsumC O1 ((List.range N).map fun k ↦
          O1.mul (l.getD k O1.zero) ((Ti.getD k []).getD j O1.zero)))).getD j O1.zero) :
            T.F (m + 1)) : L) * w j = ∑ k ∈ Finset.range N,
        ((M1.sem (l.getD k O1.zero) : T.F (m + 1)) : L) * θ ^ k := by
    intro l
    refine (Finset.sum_congr rfl fun j hj ↦ by
      rw [NestTower.getD_range_map _ _ (Finset.mem_range.mp hj), T.sem_lsum_rangeQ m h1]).trans ?_
    symm
    refine (Finset.sum_congr rfl fun k hk ↦ by rw [hθw k (Finset.mem_range.mp hk)]).trans ?_
    push_cast
    simp only [hO1, (T.MPq (m + 1) h1).sem_mul, IntermediateField.coe_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  set cw : List (LC (m + 1)) → List (LC (m + 1)) := fun g ↦ (List.range N).map fun j ↦
      lsumC O1 ((List.range N).map fun k ↦
        O1.mul (g.getD k O1.zero) ((Ti.getD k []).getD j O1.zero)) with hcw
  have hfw : ∀ c : ℕ → Cc, ∑ j ∈ Finset.range N,
      (((M1.sem ((cw f).getD j O1.zero) : T.F (m + 1)) : L) -
        ∑ i ∈ Finset.range (gs.map cw).length, algebraMap Cc L (c i) *
          ((M1.sem (((gs.map cw).getD i []).getD j O1.zero) : T.F (m + 1)) : L)) * w j =
      ∑ k ∈ Finset.range N, (((M1.sem (f.getD k O1.zero) : T.F (m + 1)) : L) -
        ∑ i ∈ Finset.range gs.length, algebraMap Cc L (c i) *
          ((M1.sem ((gs.getD i []).getD k O1.zero) : T.F (m + 1)) : L)) * θ ^ k := by
    intro c
    simp only [List.length_map, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · exact ecoords f
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hgi : (gs.map cw).getD i [] = cw (gs.getD i []) := by
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
          List.getD_eq_getElem _ _ (Finset.mem_range.mp hi)]
      rw [hgi]
      exact (ecoords _).symm
  have hwd' : ∀ i < N, (w i)′ = ∑ j ∈ Finset.range N,
      ((M1.sem (((((List.range N).map fun i ↦ (List.range N).map fun j ↦
        lsumC O1 ((List.range N).map fun l ↦ O1.mul (O1.add (O1.deriv ((Tc.getD i []).getD l O1.zero))
          (lsumC O1 ((List.range N).map fun k ↦ O1.mul ((Tc.getD i []).getD k O1.zero)
            ((dPowC O1 P dθ k).getD l O1.zero)))) ((Ti.getD l []).getD j O1.zero))).map
              fun l ↦ l.map (redQ Fc ks m)).getD i []).getD j O1.zero) : T.F (m + 1)) : L) * w j := by
    intro i hi
    rw [hwd i hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [getD_map_map_redQ (Fc := Fc) (ks := ks), T.sem_getD_map_redQQ h1]
  have hfw' : ∀ c : ℕ → Cc, ∑ j ∈ Finset.range N,
      (((M1.sem (((cw f).map (redQ Fc ks m)).getD j O1.zero) : T.F (m + 1)) : L) -
        ∑ i ∈ Finset.range (gs.map fun g ↦ (cw g).map (redQ Fc ks m)).length,
          algebraMap Cc L (c i) * ((M1.sem (((gs.map fun g ↦ (cw g).map (redQ Fc ks m)).getD i
            []).getD j O1.zero) : T.F (m + 1)) : L)) * w j =
      ∑ k ∈ Finset.range N, (((M1.sem (f.getD k O1.zero) : T.F (m + 1)) : L) -
        ∑ i ∈ Finset.range gs.length, algebraMap Cc L (c i) *
          ((M1.sem ((gs.getD i []).getD k O1.zero) : T.F (m + 1)) : L)) * θ ^ k := by
    intro c
    rw [← hfw c]
    simp only [List.length_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    · rw [T.sem_getD_map_redQQ h1]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h1' : (gs.map fun g ↦ (cw g).map (redQ Fc ks m)).getD i [] =
          (cw (gs.getD i [])).map (redQ Fc ks m) := by
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
          List.getD_eq_getElem _ _ (Finset.mem_range.mp hi)]
      have h2' : (gs.map cw).getD i [] = cw (gs.getD i []) := by
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
          List.getD_eq_getElem _ _ (Finset.mem_range.mp hi)]
      rw [h1', h2', T.sem_getD_map_redQQ h1]
  obtain ⟨w', hw', hww⟩ := Option.map_eq_some_iff.mp hres
  obtain ⟨w0, hw0, rfl⟩ := Option.map_eq_some_iff.mp hww
  rw [hw0] at hw'
  have hv : T.ExWQ m h1 N w _ _ w0 :=
    T.exactWREVLSW_valid m h1 hm hk htr solve hspec hom N _ _ _ r C Ci dg0 w hwd' hindw w0 hw'
  have hcast : ∀ x : ℚ, ((x : ℚ) : L) = algebraMap Cc L ((x : ℚ) : Cc) := fun x ↦
    (map_ratCast _ x).symm
  unfold ExWQ at hv ⊢
  simp only [hcast] at hv ⊢
  rw [hfw'] at hv
  rw [← hv]
  congr 1
  rw [hw]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [thetaYQ]
  rw [NestTower.getD_range_map _ _ (Finset.mem_range.mp hk), T.sem_lsum_rangeQ m h1]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hO1, (T.MPq (m + 1) h1).sem_mul, IntermediateField.coe_mul, ht]
  ring

/-- **Every witness returned by `exactTLEVSWQ` is an explicit exact part in the power basis**:
the statement of `exactTLEVSW_valid`. -/
theorem exactTLEVSWQ_valid (hm : m < T.n) {a : LC m} (hk : ks m = .exp a)
    (htr : Transcendental (T.F m) (T.ts m))
    (solve : SysSolver m)
    (hspec : T.SolverSpecB m h1.of_succ 0 ((T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a)) solve)
    (hom : ∀ z : T.F m, z ≠ 0 → ∀ j : ℤ, j ≠ 0 →
      z′ + (j : T.F m) * (T.MP m h1.of_succ).sem ((MO Fc ks m).deriv a) * z ≠ 0)
    (r : ℕ → ℤ) (C Ci : List (List (LC m)))
    (dg0 : List (ℚ × ℚ × LC m))
    (P : GPoly (LC (m + 1))) (f : List (LC (m + 1))) (θ : L) (hP : T.evθ m h1 θ P = 0)
    (hind : ∀ a : ℕ → T.F (m + 1), ∑ j ∈ Finset.range (P.length - 1), (a j : L) * θ ^ j = 0 →
      ∀ j < P.length - 1, a j = 0)
    (Tc Ti : List (List (LC (m + 1)))) (gs : List (List (LC (m + 1))))
    (wt : List ℚ × List (LC (m + 1)))
    (hres : exactTLEVSWQ Fc ks m a solve r C Ci dg0 P Tc Ti f gs = some (some wt)) :
    T.ExW m h1 (P.length - 1) (fun k ↦ θ ^ k) f gs wt :=
  T.exW_of_Q m h1 _ _ _ _ _ (T.exactTLEVSWQ_valid0 m h1 hm hk htr solve hspec hom r C Ci dg0 P f θ
    (by rw [T.evθQ_eq]; exact hP) hind Tc Ti gs wt hres)

end MTower

end Curves.MT
