import RischTragerBronstein.Mixed.Unified

/-!
# Laurent polynomials in `τ = exp(i u)` with coefficients `a + i b` (a231)

The normal form of an expression of the unified language that is a Laurent polynomial in the one
node `τ = exp(κ u)`, `κ = root(−1, 2)`, with coefficients `re + κ im`, `re` and `im` expressions
without `κ` and `τ`: a list of terms `(j, re, im)` with distinct exponents (`lau`).

`lau_val`: the value of the expression is the value of its normal form,
`∑ (re + κ im) τʲ` — in every field, for every value `κ` with `κ² = −1` and `τ ≠ 0`. No
hypothesis on `u`. The reading `sin u = (τ − 1/τ)/(2κ)`, `cos u = (τ + 1/τ)/2` of
`UnifiedTrig` is of this form.
-/

set_option linter.unusedSectionVars false

namespace Uni

namespace TT231

/-- `i`, the node `root(−1, 2)`. -/
def kap : UE := .root 2 (.cst (-1))

/-- `exp(i u)`. -/
def tau (b : UE) : UE := .exp (.mul kap b)

/-- A Laurent polynomial: terms `(j, re, im)` for `(re + κ im) τʲ`. -/
abbrev LP : Type := List (ℤ × UE × UE)

/-- `a + b`, a zero summand dropped. -/
def sAdd (a b : UE) : UE :=
  if a = .cst 0 then b else if b = .cst 0 then a else .add a b

/-- `a b`, with the factors `0` and `1` simplified. -/
def sMul (a b : UE) : UE :=
  if a = .cst 0 ∨ b = .cst 0 then .cst 0
  else if a = .cst 1 then b else if b = .cst 1 then a else .mul a b

/-- `−a`. -/
def sNeg (a : UE) : UE := if a = .cst 0 then .cst 0 else .neg a

/-- One more term. -/
def lpIns (t : ℤ × UE × UE) : LP → LP
  | [] => [t]
  | s :: l =>
    if s.1 = t.1 then (s.1, sAdd s.2.1 t.2.1, sAdd s.2.2 t.2.2) :: l else s :: lpIns t l

def lpAdd (l₁ l₂ : LP) : LP := l₂.foldr lpIns l₁

def lpNeg (l : LP) : LP := l.map fun t ↦ (t.1, sNeg t.2.1, sNeg t.2.2)

/-- The product of two terms. -/
def tMul (s t : ℤ × UE × UE) : ℤ × UE × UE :=
  (s.1 + t.1, sAdd (sMul s.2.1 t.2.1) (sNeg (sMul s.2.2 t.2.2)),
    sAdd (sMul s.2.1 t.2.2) (sMul s.2.2 t.2.1))

def lpMul (l₁ l₂ : LP) : LP :=
  l₁.foldr (fun s acc ↦ l₂.foldr (fun t acc' ↦ lpIns (tMul s t) acc') acc) []

/-- The inverse of a single term `re τʲ` or `κ im τʲ`. -/
def lpInv : LP → Option LP
  | [t] =>
    if t.2.2 = .cst 0 then some [(-t.1, .inv t.2.1, .cst 0)]
    else if t.2.1 = .cst 0 then some [(-t.1, .cst 0, .neg (.inv t.2.2))] else none
  | _ => none

/-- **The normal form** in `τ = exp(κ b)`. -/
def lau (b : UE) : UE → Option LP
  | .x => some [(0, .x, .cst 0)]
  | .cst q => some [(0, .cst q, .cst 0)]
  | .add a c => (lau b a).bind fun l₁ ↦ (lau b c).bind fun l₂ ↦ some (lpAdd l₁ l₂)
  | .mul a c => (lau b a).bind fun l₁ ↦ (lau b c).bind fun l₂ ↦ some (lpMul l₁ l₂)
  | .neg a => (lau b a).bind fun l ↦ some (lpNeg l)
  | .inv a => (lau b a).bind lpInv
  | .root n a => if UE.root n a = kap then some [(0, .cst 0, .cst 1)]
      else some [(0, .root n a, .cst 0)]
  | .exp a => if a = .mul kap b then some [(1, .cst 1, .cst 0)] else some [(0, .exp a, .cst 0)]
  | .log a => some [(0, .log a, .cst 0)]
  | .atan a => some [(0, .atan a, .cst 0)]

section Val

variable {E : Type*} [Field E] (x : E) (ρ : UE → E) (κ τ : E)

/-- The value of a term. -/
noncomputable def tV (t : ℤ × UE × UE) : E :=
  (UE.val x ρ t.2.1 + κ * UE.val x ρ t.2.2) * τ ^ t.1

/-- The value of a Laurent polynomial. -/
noncomputable def lpV (l : LP) : E := (l.map (tV x ρ κ τ)).sum

lemma lpV_nil : lpV x ρ κ τ [] = 0 := rfl

lemma lpV_cons (t : ℤ × UE × UE) (l : LP) :
    lpV x ρ κ τ (t :: l) = tV x ρ κ τ t + lpV x ρ κ τ l := by
  simp [lpV]

lemma val_sAdd (a b : UE) : UE.val x ρ (sAdd a b) = UE.val x ρ a + UE.val x ρ b := by
  unfold sAdd
  split_ifs with h1 h2
  · rw [h1]; simp [UE.val]
  · rw [h2]; simp [UE.val]
  · rfl

lemma val_sMul (a b : UE) : UE.val x ρ (sMul a b) = UE.val x ρ a * UE.val x ρ b := by
  unfold sMul
  split_ifs with h1 h2 h3
  · rcases h1 with h | h <;> rw [h] <;> simp [UE.val]
  · rw [h2]; simp [UE.val]
  · rw [h3]; simp [UE.val]
  · rfl

lemma val_sNeg (a : UE) : UE.val x ρ (sNeg a) = -UE.val x ρ a := by
  unfold sNeg
  split_ifs with h1
  · rw [h1]; simp [UE.val]
  · rfl

lemma lpV_ins (t : ℤ × UE × UE) : ∀ l : LP,
    lpV x ρ κ τ (lpIns t l) = tV x ρ κ τ t + lpV x ρ κ τ l
  | [] => by simp [lpIns, lpV]
  | s :: l => by
    unfold lpIns
    split_ifs with h
    · rw [lpV_cons, lpV_cons]
      simp only [tV, val_sAdd]
      rw [h]
      ring
    · rw [lpV_cons, lpV_cons, lpV_ins t l]
      ring

lemma lpV_add (l₁ : LP) : ∀ l₂ : LP,
    lpV x ρ κ τ (lpAdd l₁ l₂) = lpV x ρ κ τ l₁ + lpV x ρ κ τ l₂
  | [] => by simp [lpAdd, lpV]
  | t :: l₂ => by
    have ih := lpV_add l₁ l₂
    unfold lpAdd at ih ⊢
    rw [List.foldr_cons, lpV_ins, ih, lpV_cons]
    ring

lemma lpV_neg : ∀ l : LP, lpV x ρ κ τ (lpNeg l) = -lpV x ρ κ τ l
  | [] => by simp [lpNeg, lpV]
  | t :: l => by
    have ih := lpV_neg l
    unfold lpNeg at ih ⊢
    rw [List.map_cons, lpV_cons, lpV_cons, ih]
    simp only [tV, val_sNeg]
    ring

lemma tV_mul (hκ : κ ^ 2 = -1) (hτ : τ ≠ 0) (s t : ℤ × UE × UE) :
    tV x ρ κ τ (tMul s t) = tV x ρ κ τ s * tV x ρ κ τ t := by
  simp only [tV, tMul, val_sAdd, val_sMul, val_sNeg]
  rw [zpow_add₀ hτ]
  linear_combination (-(UE.val x ρ s.2.2 * UE.val x ρ t.2.2 * τ ^ s.1 * τ ^ t.1)) * hκ

lemma lpV_mul_aux (hκ : κ ^ 2 = -1) (hτ : τ ≠ 0) (s : ℤ × UE × UE) (acc : LP) : ∀ l₂ : LP,
    lpV x ρ κ τ (l₂.foldr (fun t acc' ↦ lpIns (tMul s t) acc') acc) =
      tV x ρ κ τ s * lpV x ρ κ τ l₂ + lpV x ρ κ τ acc
  | [] => by simp [lpV]
  | t :: l₂ => by
    rw [List.foldr_cons, lpV_ins, lpV_mul_aux hκ hτ s acc l₂, tV_mul x ρ κ τ hκ hτ, lpV_cons]
    ring

lemma lpV_mul (hκ : κ ^ 2 = -1) (hτ : τ ≠ 0) (l₂ : LP) : ∀ l₁ : LP,
    lpV x ρ κ τ (lpMul l₁ l₂) = lpV x ρ κ τ l₁ * lpV x ρ κ τ l₂
  | [] => by simp [lpMul, lpV]
  | s :: l₁ => by
    have ih := lpV_mul hκ hτ l₂ l₁
    unfold lpMul at ih ⊢
    rw [List.foldr_cons, lpV_mul_aux x ρ κ τ hκ hτ, ih, lpV_cons]
    ring

lemma lpV_inv (hκ : κ ^ 2 = -1) (l l' : LP) (h : lpInv l = some l') :
    lpV x ρ κ τ l' = (lpV x ρ κ τ l)⁻¹ := by
  have hκi : κ⁻¹ = -κ := inv_eq_of_mul_eq_one_right (by linear_combination -hκ)
  rcases l with _ | ⟨t, _ | ⟨t2, l2⟩⟩
  · simp [lpInv] at h
  · simp only [lpInv] at h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      simp only [lpV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tV,
        h1, UE.val, zpow_neg, mul_inv]
      simp
    · obtain rfl := Option.some.inj h
      simp only [lpV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tV,
        h2, UE.val, zpow_neg, mul_inv]
      simp only [Rat.cast_zero, zero_add, mul_inv, hκi]
      ring
  · simp [lpInv] at h

/-- **The value of the normal form.** -/
theorem lau_val (b : UE) (hκ : ρ kap ^ 2 = -1) (hτ : ρ (tau b) ≠ 0) : ∀ (e : UE) (l : LP),
    lau b e = some l → UE.val x ρ e = lpV x ρ (ρ kap) (ρ (tau b)) l
  | .x, l, h => by
    obtain rfl := Option.some.inj h
    simp [lpV, tV, UE.val]
  | .cst q, l, h => by
    obtain rfl := Option.some.inj h
    simp [lpV, tV, UE.val]
  | .add a c, l, h => by
    obtain ⟨l₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [lpV_add, UE.val, lau_val b hκ hτ a l₁ h₁, lau_val b hκ hτ c l₂ h₂]
  | .mul a c, l, h => by
    obtain ⟨l₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [lpV_mul x ρ _ _ hκ hτ, UE.val, lau_val b hκ hτ a l₁ h₁, lau_val b hκ hτ c l₂ h₂]
  | .neg a, l, h => by
    obtain ⟨l₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [lpV_neg, UE.val, lau_val b hκ hτ a l₁ h₁]
  | .inv a, l, h => by
    obtain ⟨l₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    rw [lpV_inv x ρ _ _ hκ l₁ l h, UE.val, lau_val b hκ hτ a l₁ h₁]
  | .root n a, l, h => by
    unfold lau at h
    split_ifs at h with h1
    · obtain rfl := Option.some.inj h
      simp [lpV, tV, UE.val, ← h1]
    · obtain rfl := Option.some.inj h
      simp [lpV, tV, UE.val]
  | .exp a, l, h => by
    unfold lau at h
    split_ifs at h with h1
    · obtain rfl := Option.some.inj h
      simp [lpV, tV, UE.val, tau, h1]
    · obtain rfl := Option.some.inj h
      simp [lpV, tV, UE.val]
  | .log a, l, h => by
    obtain rfl := Option.some.inj h
    simp [lpV, tV, UE.val]
  | .atan a, l, h => by
    obtain rfl := Option.some.inj h
    simp [lpV, tV, UE.val]

/-- The terms of exponent `0` and the others. -/
lemma lpV_filter : ∀ l : LP, lpV x ρ κ τ l =
    lpV x ρ κ τ (l.filter fun t ↦ decide (t.1 = 0)) +
      lpV x ρ κ τ (l.filter fun t ↦ decide (t.1 ≠ 0))
  | [] => by simp [lpV]
  | t :: l => by
    by_cases h : t.1 = 0
    · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h),
        lpV_cons, lpV_cons, lpV_filter l]
      ring
    · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h),
        lpV_cons, lpV_cons, lpV_filter l]
      ring

end Val

/-- The term of exponent `0`: its part without `κ` and its part in `κ`. -/
def lpConst (l : LP) : Option (UE × UE) :=
  match l.filter fun t ↦ decide (t.1 = 0) with
  | [] => some (.cst 0, .cst 0)
  | [t] => some (t.2.1, t.2.2)
  | _ => none

lemma lpConst_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (κ τ : E) (l : LP) (c : UE × UE)
    (h : lpConst l = some c) :
    lpV x ρ κ τ (l.filter fun t ↦ decide (t.1 = 0)) = UE.val x ρ c.1 + κ * UE.val x ρ c.2 := by
  unfold lpConst at h
  split at h
  · rename_i heq
    obtain rfl := Option.some.inj h
    rw [heq]
    simp [lpV, UE.val]
  · rename_i t heq
    obtain rfl := Option.some.inj h
    have ht : t.1 = 0 := by
      have : t ∈ l.filter fun t ↦ decide (t.1 = 0) := by rw [heq]; exact List.mem_singleton_self t
      simpa using (List.mem_filter.mp this).2
    rw [heq]
    simp [lpV, tV, ht]
  · cases h

end TT231

end Uni
