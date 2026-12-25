import RischTragerBronstein.Computable.DetF

/-!
# (a237) The Laplace determinant with the minors computed once

`detF` (the determinant of every exact test: `pdetC`, `indValC`, …) expands along the first row
and recomputes each minor for every path leading to it: `≈ e · n!` products. The minors met are
those of the last `n − r` rows on a set of `n − r` columns: `2ⁿ` values in all. `detF237` computes
them once, row by row from the last one, in a table indexed by the set of columns as a bit mask
(`n · 2ⁿ⁻¹` products), by the *same* expansion: the value is the same expression in the
operations, so the equality `detF = detF237` (`detF_eq_237`) holds for arbitrary operations, with
no ring law, and is given to the compiler (`detF_eq_detF237`, `@[csimp]`). No statement changes.

Measured through the indicial bound `indBound2` (interpolation of the indicial norm at `d n + 1`
points, each a determinant of size `d = deg q`): see `notes` (a237).
-/

namespace Tower.Sys

variable {β : Type*} (zero one : β) (add mul : β → β → β) (neg : β → β)

/-- The Laplace expansion on rows given as arrays and a list of columns (the specification). -/
def detL237 : List (Array β) → List ℕ → β
  | [], _ => one
  | row :: rows, cols => (List.range cols.length).foldr (fun p acc ↦
      add (let c := mul (row.getD (cols.getD p 0) zero)
             (detL237 rows (cols.filter (· != cols.getD p 0)))
           if p % 2 = 0 then c else neg c) acc) zero

lemma filter_bne_getD237 (cols : List ℕ) (hnd : cols.Nodup) (j : ℕ) (hj : j < cols.length) :
    cols.filter (· != cols.getD j 0) = cols.eraseIdx j := by
  rw [List.getD_eq_getElem _ _ hj, ← List.Nodup.erase_eq_filter hnd, hnd.erase_getElem j hj]

/-- **`detF` is the expansion on rows and columns.** -/
theorem detF_eq_detL237 : ∀ (n : ℕ) (M : Fin n → Fin n → β) (rows : List (Array β))
    (cols : List ℕ), cols.Nodup → cols.length = n → rows.length = n →
    (∀ i k : Fin n, M i k = (rows.getD (i : ℕ) #[]).getD (cols.getD (k : ℕ) 0) zero) →
    detF zero one add mul neg n M = detL237 zero one add mul neg rows cols
  | 0, M, rows, cols, _, _, hr, _ => by
    obtain rfl : rows = [] := List.length_eq_zero_iff.mp hr
    rfl
  | n + 1, M, rows, cols, hnd, hc, hr, hM => by
    obtain ⟨row, rows', rfl⟩ : ∃ row rows', rows = row :: rows' := by
      cases rows with
      | nil => simp at hr
      | cons a l => exact ⟨a, l, rfl⟩
    have hr' : rows'.length = n := by simpa using hr
    rw [detF, detL237, hc, ← List.map_coe_finRange_eq_range, List.foldr_map]
    refine List.foldr_ext _ _ _ fun j _ acc ↦ ?_
    have hj : (j : ℕ) < cols.length := by rw [hc]; exact j.isLt
    have hF := filter_bne_getD237 cols hnd j hj
    have h0 : M 0 j = row.getD (cols.getD (j : ℕ) 0) zero := by
      rw [hM 0 j]; rfl
    have hmin : detF zero one add mul neg n (fun i k ↦ M i.succ (j.succAbove k)) =
        detL237 zero one add mul neg rows' (cols.filter (· != cols.getD (j : ℕ) 0)) := by
      refine detF_eq_detL237 n _ rows' _ (hnd.filter _) ?_ hr' fun i k ↦ ?_
      · rw [hF, List.length_eraseIdx, if_pos hj, hc]; rfl
      · show M i.succ (j.succAbove k) = _
        rw [hM, hF]
        simp only [Fin.val_succ, List.getD_cons_succ]
        congr 1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
        by_cases hkj : (k : ℕ) < j
        · rw [if_pos hkj, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hkj))]
          rfl
        · rw [if_neg hkj, Fin.succAbove_of_le_castSucc _ _
            (Fin.le_def.mpr (by simpa using Nat.le_of_not_lt hkj))]
          rfl
    simp only [h0, hmin]

/-- The columns of a bit mask, in increasing order. -/
def bits237 (n mask : ℕ) : List ℕ := (List.range n).filter fun c ↦ mask.testBit c

lemma bits237_nodup (n mask : ℕ) : (bits237 n mask).Nodup := List.nodup_range.filter _

lemma bits237_xor (n mask c : ℕ) (hc : mask.testBit c = true) :
    bits237 n (mask ^^^ 2 ^ c) = (bits237 n mask).filter (· != c) := by
  unfold bits237
  rw [List.filter_filter]
  refine List.filter_congr fun a _ ↦ ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : c = a
  · subst h; simp [hc]
  · have h' : a ≠ c := fun e ↦ h e.symm
    simp [h, h']

lemma bits237_full (n : ℕ) : bits237 n (2 ^ n - 1) = List.range n := by
  unfold bits237
  rw [List.filter_eq_self]
  intro a ha
  simp [Nat.testBit_two_pow_sub_one, List.mem_range.mp ha]

variable (n : ℕ)

/-- The expansion with the columns as a bit mask. -/
def detM237 : List (Array β) → ℕ → β
  | [], _ => one
  | row :: rows, mask => (List.range (bits237 n mask).length).foldr (fun p acc ↦
      add (let c := mul (row.getD ((bits237 n mask).getD p 0) zero)
             (detM237 rows (mask ^^^ 2 ^ (bits237 n mask).getD p 0))
           if p % 2 = 0 then c else neg c) acc) zero

lemma bits237_getD_mem {mask p : ℕ} (hp : p < (bits237 n mask).length) :
    (bits237 n mask).getD p 0 ∈ bits237 n mask := by
  rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _

lemma bits237_testBit {mask c : ℕ} (hc : c ∈ bits237 n mask) : mask.testBit c = true :=
  (List.mem_filter.mp hc).2

lemma bits237_lt {mask c : ℕ} (hc : c ∈ bits237 n mask) : c < n :=
  List.mem_range.mp (List.mem_filter.mp hc).1

theorem detM237_eq : ∀ (rows : List (Array β)) (mask : ℕ),
    detM237 zero one add mul neg n rows mask =
      detL237 zero one add mul neg rows (bits237 n mask)
  | [], _ => rfl
  | row :: rows, mask => by
    rw [detM237, detL237]
    refine List.foldr_ext _ _ _ fun p hp acc ↦ ?_
    have hmem := bits237_getD_mem n (List.mem_range.mp hp)
    simp only [detM237_eq rows, bits237_xor n mask _ (bits237_testBit n hmem)]

/-- One row of the table: the minors of `row :: rows` on the sets of `k` columns, from the table
`T` of the minors of `rows`. -/
def detStep237 (k : ℕ) (row : Array β) (T : Array β) : Array β :=
  Array.ofFn (n := 2 ^ n) fun mask ↦
    if (bits237 n mask).length = k then
      (List.range (bits237 n mask).length).foldr (fun p acc ↦
        add (let c := mul (row.getD ((bits237 n mask).getD p 0) zero)
               (T.getD ((mask : ℕ) ^^^ 2 ^ (bits237 n mask).getD p 0) zero)
             if p % 2 = 0 then c else neg c) acc) zero
    else zero

/-- The table of the minors of the rows `rows` (the last rows of the matrix): at the mask of a
set of `rows.length` columns, the minor on these columns. -/
def detTab237 : List (Array β) → Array β
  | [] => Array.replicate (2 ^ n) one
  | row :: rows => detStep237 zero add mul neg n (rows.length + 1) row (detTab237 rows)

theorem detTab237_getD : ∀ (rows : List (Array β)) (mask : ℕ), mask < 2 ^ n →
    (bits237 n mask).length = rows.length →
    (detTab237 zero one add mul neg n rows)[mask]?.getD zero =
      detM237 zero one add mul neg n rows mask
  | [], mask, hm, _ => by
    simp [detTab237, detM237, hm]
  | row :: rows, mask, hm, hl => by
    rw [detTab237, detStep237, detM237, Array.getElem?_ofFn, dif_pos hm, Option.getD_some]
    have hl' : (bits237 n mask).length = rows.length + 1 := by simpa using hl
    dsimp only
    rw [if_pos hl']
    refine List.foldr_ext _ _ _ fun p hp acc ↦ ?_
    have hp' : p < (bits237 n mask).length := List.mem_range.mp hp
    have hmem := bits237_getD_mem n hp'
    have hb := bits237_testBit n hmem
    have hlt : mask ^^^ 2 ^ (bits237 n mask).getD p 0 < 2 ^ n :=
      Nat.xor_lt_two_pow hm (Nat.pow_lt_pow_right (by norm_num) (bits237_lt n hmem))
    have hlen : (bits237 n (mask ^^^ 2 ^ (bits237 n mask).getD p 0)).length = rows.length := by
      rw [bits237_xor n mask _ hb, ← List.Nodup.erase_eq_filter (bits237_nodup n mask),
        List.length_erase_of_mem hmem, hl']
      rfl
    have hT := detTab237_getD rows _ hlt hlen
    simp only [Array.getD_eq_getD_getElem?, hT]

/-- **The determinant with the minors computed once** (the expansion of `detF`). -/
def detF237 (n : ℕ) (M : Fin n → Fin n → β) : β :=
  (detTab237 zero one add mul neg n
    ((List.finRange n).map fun i ↦ Array.ofFn (M i)))[2 ^ n - 1]?.getD zero

/-- **`detF237` is `detF`**, for arbitrary operations. -/
theorem detF_eq_237 (M : Fin n → Fin n → β) :
    detF zero one add mul neg n M = detF237 zero one add mul neg n M := by
  unfold detF237
  rw [detTab237_getD zero one add mul neg n _ _ (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
    (by rw [bits237_full]; simp), detM237_eq, bits237_full]
  refine detF_eq_detL237 zero one add mul neg n M _ _ List.nodup_range (by simp) (by simp)
    fun i k ↦ ?_
  have h1 : ((List.finRange n).map fun i ↦ Array.ofFn (M i)).getD (i : ℕ) #[] =
      Array.ofFn (M i) := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    rfl
  have h2 : (List.range n).getD (k : ℕ) 0 = k := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_range]
  rw [h1, h2]
  simp

/-- **The compiled `detF` is `detF237`.** -/
@[csimp] theorem detF_eq_detF237 : @detF = @detF237 := by
  funext β zero one add mul neg n M
  exact detF_eq_237 zero one add mul neg n M

end Tower.Sys
