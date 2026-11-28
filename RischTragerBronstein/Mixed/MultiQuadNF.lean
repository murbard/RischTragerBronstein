import RischTragerBronstein.Mixed.Biquad4

/-!
# Expressions in `x` and `k` square roots, in normal form

`MV k` is the type of the elements `∑_S n_S y_S` (`S ⊆ {0, …, k-1}`, `y_S = ∏_{i ∈ S} y_i`,
`n_S ∈ ℚ[x]`) of `ℚ[x][y₀, …, y_{k-1}]/(y_i² − a_i)`, as a binary tree: `node A B` of depth
`j + 1` is `A + B y_j`. The operations are defined by recursion on the depth; `MV.normCof`
gives a cofactor `c` and a polynomial `n` with `z c = n` (the product of the conjugates of `z`),
so that an inverse is `c/n` whenever `n` is a nonzero polynomial.

`normK as k e` puts a tree `e` over the atoms `0 ↦ x`, `i + 1 ↦ y_i` in the form `N/d`,
`N : MV k`, `d ∈ ℚ[x]`. `normK_val`: in any field with `y_i² = a_i(x)` in which nonzero
polynomials in `x` do not vanish, the value of the normal form is the value of the tree.
-/

open Polynomial

namespace MultiQuad

open CPoly GenAnti Biquad

/-- `∑_S n_S y_S`, `S ⊆ {0, …, k-1}`. -/
inductive MV : ℕ → Type
  | base (p : CPoly ℚ) : MV 0
  | node {j : ℕ} (A B : MV j) : MV (j + 1)

namespace MV

/-- The zero. -/
def zero : (k : ℕ) → MV k
  | 0 => base []
  | j + 1 => node (zero j) (zero j)

/-- A polynomial in `x`. -/
def ofPoly (p : CPoly ℚ) : (k : ℕ) → MV k
  | 0 => base p
  | j + 1 => node (ofPoly p j) (zero j)

/-- The generator `y_i` (zero when `k ≤ i`). -/
def gen (i : ℕ) : (k : ℕ) → MV k
  | 0 => base []
  | j + 1 => if i = j then node (zero j) (ofPoly [1] j) else node (gen i j) (zero j)

def add : {k : ℕ} → MV k → MV k → MV k
  | 0, base p, base q => base (CPoly.add p q)
  | _ + 1, node A B, node C D => node (add A C) (add B D)

def neg : {k : ℕ} → MV k → MV k
  | 0, base p => base (CPoly.neg p)
  | _ + 1, node A B => node (neg A) (neg B)

/-- The product by a polynomial in `x`. -/
def smul (c : CPoly ℚ) : {k : ℕ} → MV k → MV k
  | 0, base p => base (CPoly.mul c p)
  | _ + 1, node A B => node (smul c A) (smul c B)

/-- The product: `(A + B y)(C + D y) = (AC + a BD) + (AD + BC) y`, `a = as[j]` at depth
`j + 1`. -/
def mul (as : List (CPoly ℚ)) : {k : ℕ} → MV k → MV k → MV k
  | 0, base p, base q => base (CPoly.mul p q)
  | j + 1, node A B, node C D =>
    node (add (mul as A C) (smul (as.getD j [1]) (mul as B D))) (add (mul as A D) (mul as B C))

/-- The embedding of depth `j` in depth `j + 1`. -/
def lift {j : ℕ} (A : MV j) : MV (j + 1) := node A (zero j)

/-- **A cofactor and the norm**: `z · (normCof z).1 = (normCof z).2`, a polynomial in `x`. -/
def normCof (as : List (CPoly ℚ)) : {k : ℕ} → MV k → MV k × CPoly ℚ
  | 0, base p => (base [1], p)
  | j + 1, node A B =>
    let r := normCof as (add (mul as A A) (neg (smul (as.getD j [1]) (mul as B B))))
    (mul as (node A (neg B)) (lift r.1), r.2)

section Val

variable {M : Type*} [Field M] [CharZero M] (x : M) (ys : ℕ → M)

/-- The value. -/
noncomputable def val : {k : ℕ} → MV k → M
  | 0, base p => P x p
  | j + 1, node A B => val A + val B * ys j

lemma val_zero : ∀ k : ℕ, (zero k).val x ys = 0
  | 0 => by simp [zero, val, P_nil]
  | j + 1 => by simp [zero, val, val_zero j]

lemma val_ofPoly (p : CPoly ℚ) : ∀ k : ℕ, (ofPoly p k).val x ys = P x p
  | 0 => rfl
  | j + 1 => by simp [ofPoly, val, val_ofPoly p j, val_zero]

lemma val_gen (i : ℕ) : ∀ k : ℕ, i < k → (gen i k).val x ys = ys i
  | 0, h => absurd h (Nat.not_lt_zero i)
  | j + 1, h => by
    by_cases hij : i = j
    · simp [gen, hij, val, val_zero, val_ofPoly, P_one]
    · have hlt : i < j := by omega
      simp [gen, hij, val, val_zero, val_gen i j hlt]

lemma val_add : ∀ {k : ℕ} (z w : MV k), (add z w).val x ys = z.val x ys + w.val x ys
  | 0, base p, base q => by simp [add, val, P_add]
  | _ + 1, node A B, node C D => by
    simp only [add, val, val_add A C, val_add B D]
    ring

lemma val_neg : ∀ {k : ℕ} (z : MV k), (neg z).val x ys = -z.val x ys
  | 0, base p => by simp [neg, val, P_neg]
  | _ + 1, node A B => by
    simp only [neg, val, val_neg A, val_neg B]
    ring

lemma val_smul (c : CPoly ℚ) : ∀ {k : ℕ} (z : MV k), (smul c z).val x ys = P x c * z.val x ys
  | 0, base p => by simp [smul, val, P_mul]
  | _ + 1, node A B => by
    simp only [smul, val, val_smul c A, val_smul c B]
    ring

lemma val_lift {j : ℕ} (A : MV j) : (lift A).val x ys = A.val x ys := by
  simp [lift, val, val_zero]

variable (as : List (CPoly ℚ))

lemma val_mul : ∀ {k : ℕ} (z w : MV k), (∀ i < k, ys i ^ 2 = P x (as.getD i [1])) →
    (mul as z w).val x ys = z.val x ys * w.val x ys
  | 0, base p, base q, _ => by simp [mul, val, P_mul]
  | j + 1, node A B, node C D, h => by
    have hj : ∀ i < j, ys i ^ 2 = P x (as.getD i [1]) := fun i hi ↦ h i (by omega)
    simp only [mul, val, val_add, val_smul, val_mul A C hj, val_mul B D hj, val_mul A D hj,
      val_mul B C hj]
    linear_combination (val x ys B * val x ys D) * (h j (Nat.lt_succ_self j)).symm

/-- `z · cofactor = norm`. -/
lemma val_normCof : ∀ {k : ℕ} (z : MV k), (∀ i < k, ys i ^ 2 = P x (as.getD i [1])) →
    z.val x ys * (normCof as z).1.val x ys = P x (normCof as z).2
  | 0, base p, _ => by simp [normCof, val, P_one]
  | j + 1, node A B, h => by
    have hj : ∀ i < j, ys i ^ 2 = P x (as.getD i [1]) := fun i hi ↦ h i (by omega)
    have ih := val_normCof (add (mul as A A) (neg (smul (as.getD j [1]) (mul as B B)))) hj
    simp only [val_add, val_neg, val_smul, val_mul x ys as A A hj, val_mul x ys as B B hj] at ih
    simp only [normCof]
    rw [← ih, val_mul x ys as _ _ h, val_lift]
    simp only [val, val_neg]
    linear_combination (-(val x ys B * val x ys B *
      (normCof as (add (mul as A A) (neg (smul (as.getD j [1]) (mul as B B))))).1.val x ys)) *
        (h j (Nat.lt_succ_self j))

end Val

end MV

open MV

/-- **The normal form `N/d`** of a tree over the atoms `0 ↦ x`, `i + 1 ↦ y_i` (`i < k`). -/
def normK (as : List (CPoly ℚ)) (k : ℕ) : ME → Option (MV k × CPoly ℚ)
  | .atom i =>
    if i = 0 then some (ofPoly [0, 1] k, [1])
    else if i - 1 < k then some (gen (i - 1) k, [1]) else none
  | .cst q => some (ofPoly [q] k, [1])
  | .add e₁ e₂ =>
    (normK as k e₁).bind fun z ↦ (normK as k e₂).bind fun w ↦
      some (MV.add (MV.smul w.2 z.1) (MV.smul z.2 w.1), CPoly.mul z.2 w.2)
  | .mul e₁ e₂ =>
    (normK as k e₁).bind fun z ↦ (normK as k e₂).bind fun w ↦
      some (MV.mul as z.1 w.1, CPoly.mul z.2 w.2)
  | .neg e₁ => (normK as k e₁).bind fun z ↦ some (MV.neg z.1, z.2)
  | .inv e₁ =>
    (normK as k e₁).bind fun z ↦
      if isZero (normCof as z.1).2 then none
      else some (MV.smul z.2 (normCof as z.1).1, (normCof as z.1).2)

section Sem

variable {M : Type*} [Field M] [CharZero M] (x : M) (ys : ℕ → M) (as : List (CPoly ℚ)) (k : ℕ)
  (hy : ∀ i < k, ys i ^ 2 = P x (as.getD i [1]))
  (hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0)

/-- The denominator of a normal form is a nonzero polynomial. -/
lemma normK_den : ∀ (e : ME) (z : MV k × CPoly ℚ), normK as k e = some z → isZero z.2 = false
  | .atom i, z, h => by
    simp only [normK] at h
    split_ifs at h <;> first
      | (obtain rfl := Option.some.inj h; exact isZero_one)
      | cases h
  | .cst q, z, h => by
    obtain rfl := Option.some.inj h
    exact isZero_one
  | .add e₁ e₂, z, h => by
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact isZero_mul_false (normK_den e₁ z₁ h₁) (normK_den e₂ z₂ h₂)
  | .mul e₁ e₂, z, h => by
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact isZero_mul_false (normK_den e₁ z₁ h₁) (normK_den e₂ z₂ h₂)
  | .neg e₁, z, h => by
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact normK_den e₁ z₁ h₁
  | .inv e₁, z, h => by
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    simpa using hz

include hy hP in
/-- **The value of the normal form is the value of the tree.** -/
theorem normK_val (g : ℕ → M) (h0 : g 0 = x) (hg : ∀ i < k, g (i + 1) = ys i) :
    ∀ (e : ME) (z : MV k × CPoly ℚ), normK as k e = some z →
      z.1.val x ys / P x z.2 = e.ev g
  | .atom i, z, h => by
    simp only [normK] at h
    split_ifs at h with i0 i1
    · obtain rfl := Option.some.inj h
      simp [val_ofPoly, P_X, P_one, ME.ev, i0, h0]
    · obtain rfl := Option.some.inj h
      have hi : i = (i - 1) + 1 := by omega
      rw [val_gen x ys (i - 1) k i1, ME.ev, hi, hg (i - 1) i1]
      simp [P_one]
  | .cst q, z, h => by
    obtain rfl := Option.some.inj h
    simp [val_ofPoly, P_cst, P_one, ME.ev]
  | .add e₁ e₂, z, h => by
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    have hd₁ := hP _ (normK_den as k e₁ z₁ h₁)
    have hd₂ := hP _ (normK_den as k e₂ z₂ h₂)
    rw [ME.ev, ← normK_val g h0 hg e₁ z₁ h₁, ← normK_val g h0 hg e₂ z₂ h₂,
      div_add_div _ _ hd₁ hd₂]
    simp only [val_add, val_smul, P_mul]
    congr 1
    ring
  | .mul e₁ e₂, z, h => by
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, ← normK_val g h0 hg e₁ z₁ h₁, ← normK_val g h0 hg e₂ z₂ h₂, div_mul_div_comm]
    simp only [val_mul x ys as _ _ hy, P_mul]
  | .neg e₁, z, h => by
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, ← normK_val g h0 hg e₁ z₁ h₁]
    simp only [val_neg]
    ring
  | .inv e₁, z, h => by
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    have hn : P x (normCof as z₁.1).2 ≠ 0 := hP _ (by simpa using hz)
    have hK := val_normCof x ys as z₁.1 hy
    have hN : z₁.1.val x ys ≠ 0 := fun h0' ↦ hn (by rw [← hK, h0', zero_mul])
    rw [ME.ev, ← normK_val g h0 hg e₁ z₁ h₁, inv_div]
    simp only [val_smul]
    rw [div_eq_div_iff hn hN, ← hK]
    ring

end Sem

end MultiQuad
