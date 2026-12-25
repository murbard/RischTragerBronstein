import RischTragerBronstein.Computable.VandFast218
import RischTragerBronstein.Computable.VandTrue

/-!
# (a237) The values of the indicial norm by elimination

`indValC` computes `ρ(k) = det multMat(q, det(A₀ − k dq I))` with `d = deg q` divisions of
`P Xʲ` by `q` (products by a monomial through the general product) and a determinant of size `d`
by Laplace expansion. Here, with the *same value* (`sem_indValG237`, the statement of
`sem_indValC`):

* `detG237`: the determinant of a matrix of codes by Gaussian elimination with the exact zero test
  and the inverse of the model (`d³/3` products instead of `d 2ᵈ⁻¹`); **`detG237_spec`**: its
  value is the determinant of the values.
* `shiftCols237`: the columns `P Xʲ mod q` one from the other (`X · (P Xʲ mod q) mod q`);
  `toPoly_shiftCols237`.
* `indValG237`, `indCoeffsG237` (the matrix `A₀` as a table, the Lagrange basis once):
  **`sem_indCoeffsG237`**, **`indCoeffsG237_root`**, the statements of `sem_indCoeffsC`,
  `indCoeffsC_root`.

The codes computed differ from those of `indValC` (other operations, the same values), so this is
not an equality of functions: the bound built on it (`indBound237`, `Mixed/SysIndG237.lean`) is a
new function with the specification of `indBound2`.
-/

open Polynomial Matrix

set_option linter.unusedSectionVars false

namespace Tower.Sys

variable {α K : Type*} [Field K] [Differential K] (O : COps α)

/-- A row after elimination by the pivot row `piv` (`ainv` the inverse of its first entry): the
first entry dropped. -/
def elimRow237 (ainv : α) (piv r : List α) : List α :=
  List.zipWith (fun x y ↦ O.add x (O.neg (O.mul (O.mul (r.headD O.zero) ainv) y))) r.tail piv.tail

/-- **The determinant by Gaussian elimination** of the matrix with rows `rows` (size `n`). -/
def detG237 : ℕ → List (List α) → α
  | 0, _ => O.one
  | n + 1, rows =>
    match rows.findIdx? (fun r ↦ !O.isZero (r.headD O.zero)) with
    | none => O.zero
    | some i =>
      let piv := rows.getD i []
      let v := O.mul (piv.headD O.zero)
        (detG237 n ((rows.eraseIdx i).map (elimRow237 O (O.inv (piv.headD O.zero)) piv)))
      if i % 2 = 0 then v else O.neg v

/-- The columns `r, X r mod q, X² r mod q, …` (`d` of them). -/
def shiftCols237 (q : GPoly α) : ℕ → GPoly α → List (GPoly α)
  | 0, _ => []
  | d + 1, r => r :: shiftCols237 q d (GPoly.divMod O (O.zero :: r) q).2

/-- The value `ρ(k)` of the indicial norm, by elimination. -/
def indValG237 (d n : ℕ) (q dq : GPoly α) (A0 : Fin n → Fin n → GPoly α) (k : ℕ) : α :=
  let P := pdetC O n (indMatC O dq A0 k)
  let cols := shiftCols237 O q d (GPoly.divMod O P q).2
  detG237 O d (cols.map fun c ↦ (List.range d).map fun i ↦ c.getD i O.zero)

/-- The coefficients of the indicial norm by interpolation of the values `indValG237` (the shape
of `indCoeffsC`). -/
def indCoeffsG0237 (rc : ℚ → α) (d n : ℕ) (q dq : GPoly α) (A0 : Fin n → Fin n → GPoly α) :
    List α :=
  let vals := (List.range (d * n + 1)).map (indValG237 O d n q dq A0)
  (List.range (d * n + 1)).map fun j ↦
    ((List.range (d * n + 1)).map fun k ↦
      O.mul (rc ((lagrangeL (d * n) k).getD j 0)) (vals.getD k O.zero)).foldr O.add O.zero

/-- **The coefficients of the indicial norm**, the values by elimination, the matrix `A₀` as a
table and the Lagrange basis computed once. -/
def indCoeffsG237 (rc : ℚ → α) (d n : ℕ) (q dq : GPoly α) (A0 : Fin n → Fin n → GPoly α) :
    List α :=
  let A0t := (List.finRange n).map fun i ↦ (List.finRange n).map fun j ↦ A0 i j
  let vals := (List.range (d * n + 1)).map
    (indValG237 O d n q dq fun i j ↦ (A0t.getD (i : ℕ) []).getD (j : ℕ) [])
  let Ls := (List.range (d * n + 1)).map (lagrangeL (d * n))
  (List.range (d * n + 1)).map fun j ↦
    ((List.range (d * n + 1)).map fun k ↦
      O.mul (rc ((Ls.getD k []).getD j 0)) (vals.getD k O.zero)).foldr O.add O.zero

/-- **`indCoeffsG237` is `indCoeffsG0237`.** -/
theorem indCoeffsG237_eq (rc : ℚ → α) (d n : ℕ) (q dq : GPoly α)
    (A0 : Fin n → Fin n → GPoly α) :
    indCoeffsG237 O rc d n q dq A0 = indCoeffsG0237 O rc d n q dq A0 := by
  unfold indCoeffsG237 indCoeffsG0237
  dsimp only
  have hA : (fun (i j : Fin n) ↦ (((List.finRange n).map fun i ↦ (List.finRange n).map
      fun j ↦ A0 i j).getD (i : ℕ) []).getD (j : ℕ) []) = A0 := by
    funext i j
    rw [getD_map_finRange218 (fun i ↦ (List.finRange n).map fun j ↦ A0 i j) [] i,
      getD_map_finRange218 (fun j ↦ A0 i j) [] j]
  rw [hA]
  refine List.map_congr_left fun j _ ↦ ?_
  congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  have hL : ((List.range (d * n + 1)).map (lagrangeL (d * n))).getD k [] = lagrangeL (d * n) k := by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  rw [hL]

variable {O} (M : CField α K O)

lemma headD_eq_getD237 (r : List α) : r.headD O.zero = r.getD 0 O.zero := by
  cases r <;> rfl

/-- An entry of the matrix after elimination. -/
lemma getD_elim237 {n : ℕ} (rows : List (List α)) (hl : rows.length = n + 1)
    (hr : ∀ r ∈ rows, r.length = n + 1) (i : ℕ) (hi : i < n + 1) (ainv : α) (piv : List α)
    (hp : piv.length = n + 1) (j k : ℕ) (hj : j < n) (hk : k < n) :
    (((rows.eraseIdx i).map (elimRow237 O ainv piv)).getD j []).getD k O.zero =
      O.add ((rows.getD (if j < i then j else j + 1) []).getD (k + 1) O.zero)
        (O.neg (O.mul (O.mul ((rows.getD (if j < i then j else j + 1) []).getD 0 O.zero) ainv)
          (piv.getD (k + 1) O.zero))) := by
  obtain ⟨s, hs, hsv, he⟩ : ∃ s, s < rows.length ∧ (if j < i then j else j + 1) = s ∧
      (rows.eraseIdx i)[j]? = some (rows.getD s []) := by
    by_cases h : j < i
    · have hlt : j < rows.length := by omega
      refine ⟨j, hlt, if_pos h, ?_⟩
      rw [List.getElem?_eraseIdx, if_pos h, List.getD_eq_getElem _ _ hlt]
      exact List.getElem?_eq_getElem hlt
    · have hlt : j + 1 < rows.length := by omega
      refine ⟨j + 1, hlt, if_neg h, ?_⟩
      rw [List.getElem?_eraseIdx, if_neg h, List.getD_eq_getElem _ _ hlt]
      exact List.getElem?_eq_getElem hlt
  rw [hsv]
  have e1 : ((rows.eraseIdx i).map (elimRow237 O ainv piv)).getD j [] =
      elimRow237 O ainv piv (rows.getD s []) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, he]
    rfl
  rw [e1]
  set r := rows.getD s [] with hrdef
  have hrl : r.length = n + 1 := by
    rw [hrdef, List.getD_eq_getElem _ _ hs]; exact hr _ (List.getElem_mem _)
  have hz : k < (elimRow237 O ainv piv r).length := by
    simp [elimRow237, hrl, hp, hk]
  rw [List.getD_eq_getElem _ _ hz]
  simp only [elimRow237, List.getElem_zipWith, List.getElem_tail]
  rw [List.getD_eq_getElem _ _ (by omega : k + 1 < r.length),
    List.getD_eq_getElem _ _ (by omega : k + 1 < piv.length), ← headD_eq_getD237 r]

/-- **The value of `detG237` is the determinant of the values.** -/
theorem detG237_spec : ∀ (n : ℕ) (rows : List (List α)), rows.length = n →
    (∀ r ∈ rows, r.length = n) →
    M.sem (detG237 O n rows) =
      (Matrix.of fun (i j : Fin n) ↦ M.sem ((rows.getD (i : ℕ) []).getD (j : ℕ) O.zero)).det
  | 0, rows, _, _ => by simp [detG237, M.sem_one]
  | n + 1, rows, hl, hr => by
    set A : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun (i j : Fin (n + 1)) ↦ M.sem ((rows.getD (i : ℕ) []).getD (j : ℕ) O.zero)
      with hA
    have hA' : ∀ i j : Fin (n + 1), A i j = M.sem ((rows.getD (i : ℕ) []).getD (j : ℕ) O.zero) :=
      fun _ _ ↦ rfl
    rw [detG237]
    split
    · -- no pivot: the first column is zero
      rename_i hnone
      rw [M.sem_zero]
      symm
      refine Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ ?_
      have hi : (i : ℕ) < rows.length := by rw [hl]; exact i.isLt
      have hmem : rows.getD (i : ℕ) [] ∈ rows := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
      have h0 := List.findIdx?_eq_none_iff.mp hnone _ hmem
      simp only [Bool.not_eq_false'] at h0
      rw [hA' i 0, show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, ← headD_eq_getD237]
      exact (M.isZero_iff _).mp h0
    · rename_i i hsome
      dsimp only
      obtain ⟨hi, hp0, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hsome
      have hp : (!O.isZero ((rows[i]).headD O.zero)) = true := hp0
      have hin : i < n + 1 := by rw [← hl]; exact hi
      have hpv : rows.getD i [] = rows[i] := List.getD_eq_getElem _ _ hi
      have hpl : (rows.getD i []).length = n + 1 := by
        rw [hpv]; exact hr _ (List.getElem_mem _)
      set piv := rows.getD i [] with hpiv
      set a : K := M.sem (piv.headD O.zero) with ha
      have ha0 : a ≠ 0 := by
        intro h0
        have hz := (M.isZero_iff (piv.headD O.zero)).mpr h0
        rw [← hpv] at hp
        rw [hz] at hp
        exact Bool.noConfusion hp
      set i' : Fin (n + 1) := ⟨i, hin⟩ with hi'
      have hAi : ∀ k : Fin (n + 1), A i' k = M.sem (piv.getD (k : ℕ) O.zero) := fun k ↦ rfl
      have hAi0 : A i' 0 = a := by
        rw [hAi 0, show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, ← headD_eq_getD237]
      -- the eliminated matrix
      set c : Fin (n + 1) → K := fun j ↦ if j = i' then 0 else -(A j 0 * a⁻¹) with hc
      set B : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
        Matrix.of fun j k ↦ A j k + c j * A i' k with hB
      have hB' : ∀ j k, B j k = A j k + c j * A i' k := fun _ _ ↦ rfl
      have hdet : B.det = A.det :=
        Matrix.det_eq_of_forall_row_eq_smul_add_const c i' (by simp [hc]) hB'
      have hB0 : ∀ j, j ≠ i' → B j 0 = 0 := by
        intro j hj
        rw [hB' j 0, hAi0]
        simp only [hc, if_neg hj]
        rw [neg_mul, inv_mul_cancel_right₀ ha0, add_neg_cancel]
      have hBi : B i' 0 = a := by
        rw [hB' i' 0, hAi0]
        simp [hc]
      -- the minor is the matrix of the recursive call
      have hrows' : ((rows.eraseIdx i).map
          (elimRow237 O (O.inv (piv.headD O.zero)) piv)).length = n := by
        rw [List.length_map, List.length_eraseIdx, if_pos hi, hl]; rfl
      have hlen' : ∀ r ∈ (rows.eraseIdx i).map (elimRow237 O (O.inv (piv.headD O.zero)) piv),
          r.length = n := by
        intro r hr'
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr'
        have h1 := hr r0 (List.mem_of_mem_eraseIdx hr0)
        simp [elimRow237, h1, hpl]
      have ih := detG237_spec n _ hrows' hlen'
      have hsub : (Matrix.of fun (j k : Fin n) ↦ M.sem ((((rows.eraseIdx i).map
          (elimRow237 O (O.inv (piv.headD O.zero)) piv)).getD (j : ℕ) []).getD (k : ℕ) O.zero)) =
          B.submatrix i'.succAbove Fin.succ := by
        ext j k
        rw [Matrix.of_apply, Matrix.submatrix_apply,
          getD_elim237 rows hl hr i hin _ piv hpl j k j.isLt k.isLt, hB']
        have hiv' : ((i' : Fin (n + 1)) : ℕ) = i := rfl
        have hsv : ((i'.succAbove j : Fin (n + 1)) : ℕ) = if (j : ℕ) < i then (j : ℕ)
            else (j : ℕ) + 1 := by
          by_cases hji : (j : ℕ) < i
          · rw [if_pos hji, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hji))]
            rfl
          · rw [if_neg hji, Fin.succAbove_of_le_castSucc _ _
              (Fin.le_def.mpr (by simpa using Nat.le_of_not_lt hji))]
            rfl
        have hne : i'.succAbove j ≠ i' := Fin.succAbove_ne i' j
        simp only [hc, if_neg hne, hA', M.sem_add, M.sem_neg, M.sem_mul, M.sem_inv, hsv,
          Fin.val_succ, show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, hiv', ← hpiv, ← ha]
        ring
      rw [← hdet, Matrix.det_succ_column_zero, Finset.sum_eq_single i'
        (fun j _ hj ↦ by rw [hB0 j hj]; ring) (fun h ↦ absurd (Finset.mem_univ _) h), hBi, ← hsub,
        ← ih]
      have hiv : ((i' : Fin (n + 1)) : ℕ) = i := rfl
      rw [hiv]
      split_ifs with hpar
      · obtain ⟨r, hr2⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
        have hpow : (-1 : K) ^ i = 1 := by rw [hr2, pow_mul]; simp
        rw [M.sem_mul, hpow, one_mul]
      · obtain ⟨r, hr2⟩ : ∃ r, i = 2 * r + 1 := ⟨i / 2, by omega⟩
        have hpow : (-1 : K) ^ i = -1 := by rw [hr2, pow_succ, pow_mul]; simp
        rw [M.sem_neg, M.sem_mul, hpow]
        ring

/-- The columns of `shiftCols237`: `R Xʲ mod q` when the first one is `R mod q`. -/
lemma toPoly_shiftCols237 (q : GPoly α) (hq : (GPoly.toPoly M q).Monic) :
    ∀ (d : ℕ) (r : GPoly α) (R : K[X]), GPoly.toPoly M r = R %ₘ GPoly.toPoly M q →
      ∀ j < d, GPoly.toPoly M ((shiftCols237 O q d r).getD j []) =
        (R * X ^ j) %ₘ GPoly.toPoly M q
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | d + 1, r, R, hr, 0, _ => by
    rw [shiftCols237, List.getD_cons_zero, hr, pow_zero, mul_one]
  | d + 1, r, R, hr, j + 1, hj => by
    rw [shiftCols237, List.getD_cons_succ]
    have hnext : GPoly.toPoly M (GPoly.divMod O (O.zero :: r) q).2 =
        (R * X) %ₘ GPoly.toPoly M q := by
      rw [toPoly_divMod_snd M _ _ hq, GPoly.toPoly_cons, M.sem_zero, C_0, zero_add, hr]
      refine modByMonic_eq_of_dvd_sub hq ⟨-(X * (R /ₘ GPoly.toPoly M q)), ?_⟩
      have h := modByMonic_add_div R (GPoly.toPoly M q)
      linear_combination (X : K[X]) * h
    rw [toPoly_shiftCols237 q hq d _ (R * X) hnext j (by omega), pow_succ]
    congr 1
    ring

lemma length_shiftCols237 (q : GPoly α) : ∀ (d : ℕ) (r : GPoly α),
    (shiftCols237 O q d r).length = d
  | 0, _ => rfl
  | d + 1, r => by rw [shiftCols237, List.length_cons, length_shiftCols237 q d]

variable {n : ℕ}

/-- **The value of `indValG237`**: the statement of `sem_indValC`. -/
lemma sem_indValG237 (d : ℕ) (q dq : GPoly α) (A0 : Fin n → Fin n → GPoly α) (k : ℕ)
    (hq : (GPoly.toPoly M q).Monic) (hd : (GPoly.toPoly M q).natDegree = d) :
    M.sem (indValG237 O d n q dq A0 k) =
      (indNorm' (GPoly.toPoly M q) (GPoly.toPoly M dq) (semMat M A0)).eval (k : K) := by
  rw [← sem_indValC M d q dq A0 k hq hd]
  subst hd
  rw [indValC, detF_spec _ _ _ _ _ M.sem M.sem_zero M.sem_one M.sem_add M.sem_mul M.sem_neg,
    indValG237]
  set P := pdetC O n (indMatC O dq A0 k) with hP
  set d := (GPoly.toPoly M q).natDegree with hd
  have hlen := length_shiftCols237 (O := O) q d (GPoly.divMod O P q).2
  rw [detG237_spec M d _ (by rw [List.length_map, hlen]) (fun r hr ↦ by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
    simp), ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, multMatC]
  have hj : (j : ℕ) < (shiftCols237 O q d (GPoly.divMod O P q).2).length := by
    rw [hlen]; exact j.isLt
  have hcol : ((shiftCols237 O q d (GPoly.divMod O P q).2).map fun c ↦
      (List.range d).map fun i ↦ c.getD i O.zero).getD (j : ℕ) [] =
      (List.range d).map fun i ↦
        ((shiftCols237 O q d (GPoly.divMod O P q).2).getD (j : ℕ) []).getD i O.zero := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
  rw [hcol, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    ← coeff_toPoly_sem, ← coeff_toPoly_sem,
    toPoly_shiftCols237 M q hq d _ (GPoly.toPoly M P) (toPoly_divMod_snd M _ _ hq) j j.isLt,
    toPoly_divMod_snd M _ _ hq, GPoly.toPoly_mul, GPoly.toPoly_monomial, M.sem_one, C_1, one_mul]

/-- **The interpolated coefficients are the coefficients of the indicial norm**: the statement
of `sem_indCoeffsC`. -/
theorem sem_indCoeffsG237 (rc : ℚ → α) (hrc : ∀ r, M.sem (rc r) = r) [CharZero K] (d : ℕ)
    (q dq : GPoly α) (A0 : Fin n → Fin n → GPoly α)
    (hq : (GPoly.toPoly M q).Monic) (hd : (GPoly.toPoly M q).natDegree = d) (j : ℕ) :
    M.sem ((indCoeffsG237 O rc d n q dq A0).getD j O.zero) =
      (indNorm' (GPoly.toPoly M q) (GPoly.toPoly M dq) (semMat M A0)).coeff j := by
  have hv : vandCheck (d * n) = true := vandCheck_true _
  have hdeg := natDegree_indNorm' (GPoly.toPoly M q) (GPoly.toPoly M dq) (semMat M A0)
  rw [hd] at hdeg
  rw [indCoeffsG237_eq]
  by_cases hj : j ≤ d * n
  · rw [coeff_eq_interp (d * n) hv _ hdeg j hj, indCoeffsG0237]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      sem_foldr_add, List.map_map, sum_map_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    simp only [Function.comp_apply, M.sem_mul, hrc]
    have hl : k < ((List.range (d * n + 1)).map (indValG237 O d n q dq A0)).length := by
      simp; omega
    rw [List.getD_eq_getElem _ _ hl, List.getElem_map, List.getElem_range,
      sem_indValG237 M d q dq A0 k hq hd]
  · rw [List.getD_eq_default _ _ (by simp [indCoeffsG0237]; omega), M.sem_zero,
      coeff_eq_zero_of_natDegree_lt (by omega)]

lemma length_indCoeffsG237 (rc : ℚ → α) (d : ℕ) (q dq : GPoly α)
    (A0 : Fin n → Fin n → GPoly α) :
    (indCoeffsG237 O rc d n q dq A0).length = d * n + 1 := by
  simp [indCoeffsG237]

/-- **A root of the indicial norm is a root of the coded coefficient list**: the statement of
`indCoeffsC_root`. -/
theorem indCoeffsG237_root (rc : ℚ → α) (hrc : ∀ r, M.sem (rc r) = r) [CharZero K] (d : ℕ)
    (q dq : GPoly α) (A0 : Fin n → Fin n → GPoly α)
    (hq : (GPoly.toPoly M q).Monic) (hd : (GPoly.toPoly M q).natDegree = d) (e : K)
    (he : (indNorm' (GPoly.toPoly M q) (GPoly.toPoly M dq) (semMat M A0)).eval e = 0) :
    ∑ j ∈ Finset.range (indCoeffsG237 O rc d n q dq A0).length,
      e ^ j * M.sem ((indCoeffsG237 O rc d n q dq A0).getD j O.zero) = 0 := by
  have hdeg := natDegree_indNorm' (GPoly.toPoly M q) (GPoly.toPoly M dq) (semMat M A0)
  rw [hd] at hdeg
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)] at he
  rw [length_indCoeffsG237, ← he]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sem_indCoeffsG237 M rc hrc d q dq A0 hq hd, mul_comm]

end Tower.Sys
