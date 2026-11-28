import RischTragerBronstein.Mixed.GenAnti
import RischTragerBronstein.Computable.CPoly

/-!
# Expressions in `x`, `√a`, `√b` in normal form

`B4` is an element `(n₀ + n₁ y₁ + n₂ y₂ + n₃ y₁y₂)/d` of `ℚ(x)[y₁, y₂]/(y₁² − a, y₂² − b)`,
with `nᵢ, d ∈ ℚ[x]`. `norm4 a b e` puts a tree `e` over the atoms `0 ↦ x`, `1 ↦ y₁`, `2 ↦ y₂`
in this form; an inverse is computed with the conjugates
(`N · σ(N) = p₀ + p₂ y₂`, `(p₀ + p₂ y₂)(p₀ − p₂ y₂) = p₀² − b p₂²`) and is accepted only when
that norm is a nonzero polynomial.

`norm4_val`: in any field with `y₁² = a(x)`, `y₂² = b(x)` in which nonzero polynomials in `x`
do not vanish, the value of the normal form is the value of the tree.
-/

open Polynomial

namespace Biquad

open CPoly GenAnti

/-- `(n₀ + n₁ y₁ + n₂ y₂ + n₃ y₁y₂)/d`. -/
structure B4 where
  n0 : CPoly ℚ
  n1 : CPoly ℚ
  n2 : CPoly ℚ
  n3 : CPoly ℚ
  d : CPoly ℚ

variable {M : Type*} [Field M] [CharZero M]

/-- The value of a polynomial at `x`. -/
noncomputable def P (x : M) (q : CPoly ℚ) : M := aeval x (toPoly q)

lemma P_add (x : M) (p q : CPoly ℚ) : P x (CPoly.add p q) = P x p + P x q := by simp [P]
lemma P_mul (x : M) (p q : CPoly ℚ) : P x (CPoly.mul p q) = P x p * P x q := by simp [P]
lemma P_neg (x : M) (p : CPoly ℚ) : P x (CPoly.neg p) = -P x p := by simp [P]
lemma P_sub (x : M) (p q : CPoly ℚ) : P x (CPoly.sub p q) = P x p - P x q := by simp [P]
lemma P_smul (x : M) (c : ℚ) (p : CPoly ℚ) : P x (CPoly.smul c p) = (c : M) * P x p := by
  simp [P]
lemma P_nil (x : M) : P x [] = 0 := by simp [P, CPoly.toPoly]
lemma P_one (x : M) : P x [1] = 1 := by simp [P, CPoly.toPoly]
lemma P_cst (x : M) (c : ℚ) : P x [c] = (c : M) := by simp [P, CPoly.toPoly]
lemma P_X (x : M) : P x [0, 1] = x := by simp [P, CPoly.toPoly]

/-- The value. -/
noncomputable def B4.val (x y₁ y₂ : M) (z : B4) : M :=
  (P x z.n0 + P x z.n1 * y₁ + P x z.n2 * y₂ + P x z.n3 * (y₁ * y₂)) / P x z.d

/-- The product of the numerators. -/
def mulN (a b : CPoly ℚ) (z w : B4) : B4 where
  n0 := CPoly.add (CPoly.add (CPoly.mul z.n0 w.n0) (CPoly.mul a (CPoly.mul z.n1 w.n1)))
    (CPoly.add (CPoly.mul b (CPoly.mul z.n2 w.n2))
      (CPoly.mul (CPoly.mul a b) (CPoly.mul z.n3 w.n3)))
  n1 := CPoly.add (CPoly.add (CPoly.mul z.n0 w.n1) (CPoly.mul z.n1 w.n0))
    (CPoly.mul b (CPoly.add (CPoly.mul z.n2 w.n3) (CPoly.mul z.n3 w.n2)))
  n2 := CPoly.add (CPoly.add (CPoly.mul z.n0 w.n2) (CPoly.mul z.n2 w.n0))
    (CPoly.mul a (CPoly.add (CPoly.mul z.n1 w.n3) (CPoly.mul z.n3 w.n1)))
  n3 := CPoly.add (CPoly.add (CPoly.mul z.n0 w.n3) (CPoly.mul z.n3 w.n0))
    (CPoly.add (CPoly.mul z.n1 w.n2) (CPoly.mul z.n2 w.n1))
  d := CPoly.mul z.d w.d

/-- The sum. -/
def addB (z w : B4) : B4 where
  n0 := CPoly.add (CPoly.mul z.n0 w.d) (CPoly.mul w.n0 z.d)
  n1 := CPoly.add (CPoly.mul z.n1 w.d) (CPoly.mul w.n1 z.d)
  n2 := CPoly.add (CPoly.mul z.n2 w.d) (CPoly.mul w.n2 z.d)
  n3 := CPoly.add (CPoly.mul z.n3 w.d) (CPoly.mul w.n3 z.d)
  d := CPoly.mul z.d w.d

/-- The opposite. -/
def negB (z : B4) : B4 where
  n0 := CPoly.neg z.n0
  n1 := CPoly.neg z.n1
  n2 := CPoly.neg z.n2
  n3 := CPoly.neg z.n3
  d := z.d

/-- `p₀ = n₀² + b n₂² − a n₁² − a b n₃²`. -/
def invP0 (a b : CPoly ℚ) (z : B4) : CPoly ℚ :=
  CPoly.sub (CPoly.add (CPoly.mul z.n0 z.n0) (CPoly.mul b (CPoly.mul z.n2 z.n2)))
    (CPoly.add (CPoly.mul a (CPoly.mul z.n1 z.n1))
      (CPoly.mul (CPoly.mul a b) (CPoly.mul z.n3 z.n3)))

/-- `p₂ = 2 n₀ n₂ − 2 a n₁ n₃`. -/
def invP2 (a : CPoly ℚ) (z : B4) : CPoly ℚ :=
  CPoly.smul 2 (CPoly.sub (CPoly.mul z.n0 z.n2) (CPoly.mul a (CPoly.mul z.n1 z.n3)))

/-- The conjugate `n₀ − n₁ y₁ + n₂ y₂ − n₃ y₁y₂`. -/
def sigmaB (z : B4) : B4 := ⟨z.n0, CPoly.neg z.n1, z.n2, CPoly.neg z.n3, [1]⟩

/-- `p₀ − p₂ y₂`. -/
def pvecB (a b : CPoly ℚ) (z : B4) : B4 := ⟨invP0 a b z, [], CPoly.neg (invP2 a z), [], [1]⟩

/-- The cofactor `σ(N) (p₀ − p₂ y₂)`. -/
def invW (a b : CPoly ℚ) (z : B4) : B4 := mulN a b (sigmaB z) (pvecB a b z)

/-- The inverse: `d · σ(N) (p₀ − p₂ y₂) / (p₀² − b p₂²)`. -/
def invB (a b : CPoly ℚ) (z : B4) : B4 where
  n0 := CPoly.mul z.d (invW a b z).n0
  n1 := CPoly.mul z.d (invW a b z).n1
  n2 := CPoly.mul z.d (invW a b z).n2
  n3 := CPoly.mul z.d (invW a b z).n3
  d := CPoly.sub (CPoly.mul (invP0 a b z) (invP0 a b z))
    (CPoly.mul b (CPoly.mul (invP2 a z) (invP2 a z)))

/-- **The normal form of a tree** over the atoms `0 ↦ x`, `1 ↦ y₁`, `2 ↦ y₂`. -/
def norm4 (a b : CPoly ℚ) : ME → Option B4
  | .atom i =>
    if i = 0 then some ⟨[0, 1], [], [], [], [1]⟩
    else if i = 1 then some ⟨[], [1], [], [], [1]⟩
    else if i = 2 then some ⟨[], [], [1], [], [1]⟩
    else none
  | .cst q => some ⟨[q], [], [], [], [1]⟩
  | .add e₁ e₂ => do
    let z ← norm4 a b e₁
    let w ← norm4 a b e₂
    pure (addB z w)
  | .mul e₁ e₂ => do
    let z ← norm4 a b e₁
    let w ← norm4 a b e₂
    pure (mulN a b z w)
  | .neg e₁ => do
    let z ← norm4 a b e₁
    pure (negB z)
  | .inv e₁ => do
    let z ← norm4 a b e₁
    if isZero (invB a b z).d then none else pure (invB a b z)

section Sem

variable (x y₁ y₂ : M) (a b : CPoly ℚ) (hy₁ : y₁ ^ 2 = P x a) (hy₂ : y₂ ^ 2 = P x b)

/-- The value of the numerator. -/
noncomputable def B4.num (x y₁ y₂ : M) (z : B4) : M :=
  P x z.n0 + P x z.n1 * y₁ + P x z.n2 * y₂ + P x z.n3 * (y₁ * y₂)

lemma B4.val_eq (z : B4) : z.val x y₁ y₂ = z.num x y₁ y₂ / P x z.d := rfl

include hy₁ hy₂ in
lemma num_mulN (z w : B4) :
    (mulN a b z w).num x y₁ y₂ = z.num x y₁ y₂ * w.num x y₁ y₂ := by
  simp only [B4.num, mulN, P_add, P_mul]
  rw [← hy₁, ← hy₂]
  ring

include hy₁ hy₂ in
lemma val_mulN (z w : B4) :
    (mulN a b z w).val x y₁ y₂ = z.val x y₁ y₂ * w.val x y₁ y₂ := by
  rw [B4.val_eq, B4.val_eq, B4.val_eq, num_mulN x y₁ y₂ a b hy₁ hy₂, div_mul_div_comm]
  simp only [mulN, P_mul]

lemma val_addB (z w : B4) (hz : P x z.d ≠ 0) (hw : P x w.d ≠ 0) :
    (addB z w).val x y₁ y₂ = z.val x y₁ y₂ + w.val x y₁ y₂ := by
  simp only [B4.val, addB, P_add, P_mul]
  rw [div_add_div _ _ hz hw]
  congr 1
  ring

lemma val_negB (z : B4) : (negB z).val x y₁ y₂ = -z.val x y₁ y₂ := by
  simp only [B4.val, negB, P_neg]
  ring

include hy₁ hy₂ in
/-- `N · σ(N) (p₀ − p₂ y₂) = p₀² − b p₂²`. -/
lemma num_invW (z : B4) :
    z.num x y₁ y₂ * (invW a b z).num x y₁ y₂ = P x (invB a b z).d := by
  rw [invW, num_mulN x y₁ y₂ a b hy₁ hy₂]
  simp only [B4.num, sigmaB, pvecB, invB, invP0, invP2, P_add, P_mul, P_neg, P_sub, P_smul,
    P_nil]
  rw [← hy₁, ← hy₂]
  push_cast
  ring

include hy₁ hy₂ in
lemma val_invB (z : B4) (hd : P x (invB a b z).d ≠ 0) :
    (invB a b z).val x y₁ y₂ = (z.val x y₁ y₂)⁻¹ := by
  have K := num_invW x y₁ y₂ a b hy₁ hy₂ z
  have hN : z.num x y₁ y₂ ≠ 0 := fun h0 ↦ hd (by rw [← K, h0, zero_mul])
  have hnum : (invB a b z).num x y₁ y₂ = P x z.d * (invW a b z).num x y₁ y₂ := by
    simp only [B4.num, invB, P_mul]
    ring
  rw [B4.val_eq, B4.val_eq, inv_div, hnum, div_eq_div_iff hd hN, ← K]
  ring

variable (hP : ∀ q : CPoly ℚ, isZero q = false → P x q ≠ 0)

lemma isZero_one : isZero ([1] : CPoly ℚ) = false := by decide

lemma isZero_mul_false {p q : CPoly ℚ} (hp : isZero p = false) (hq : isZero q = false) :
    isZero (CPoly.mul p q) = false := by
  rw [Bool.eq_false_iff, ne_eq, isZero_iff, toPoly_mul] at *
  exact mul_ne_zero hp hq

/-- The denominator of a normal form is a nonzero polynomial. -/
lemma norm4_den : ∀ (e : ME) (z : B4), norm4 a b e = some z → isZero z.d = false
  | .atom i, z, h => by
    simp only [norm4] at h
    split_ifs at h <;> first
      | (obtain rfl := Option.some.inj h; exact isZero_one)
      | cases h
  | .cst q, z, h => by
    simp only [norm4] at h
    obtain rfl := Option.some.inj h
    exact isZero_one
  | .add e₁ e₂, z, h => by
    simp only [norm4, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact isZero_mul_false (norm4_den e₁ z₁ h₁) (norm4_den e₂ z₂ h₂)
  | .mul e₁ e₂, z, h => by
    simp only [norm4, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact isZero_mul_false (norm4_den e₁ z₁ h₁) (norm4_den e₂ z₂ h₂)
  | .neg e₁, z, h => by
    simp only [norm4, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact norm4_den e₁ z₁ h₁
  | .inv e₁, z, h => by
    simp only [norm4, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    simpa using hz

include hy₁ hy₂ hP in
/-- **The value of the normal form is the value of the tree.** -/
theorem norm4_val (g : ℕ → M) (h0 : g 0 = x) (h1 : g 1 = y₁) (h2 : g 2 = y₂) :
    ∀ (e : ME) (z : B4), norm4 a b e = some z → z.val x y₁ y₂ = e.ev g
  | .atom i, z, h => by
    simp only [norm4] at h
    split_ifs at h with i0 i1 i2
    · obtain rfl := Option.some.inj h
      simp [B4.val, P_X, P_nil, P_one, ME.ev, i0, h0]
    · obtain rfl := Option.some.inj h
      simp [B4.val, P_nil, P_one, ME.ev, i1, h1]
    · obtain rfl := Option.some.inj h
      simp [B4.val, P_nil, P_one, ME.ev, i2, h2]
  | .cst q, z, h => by
    simp only [norm4] at h
    obtain rfl := Option.some.inj h
    simp [B4.val, P_cst, P_nil, P_one, ME.ev]
  | .add e₁ e₂, z, h => by
    simp only [norm4, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val_addB x y₁ y₂ z₁ z₂ (hP _ (norm4_den a b e₁ z₁ h₁)) (hP _ (norm4_den a b e₂ z₂ h₂)),
      norm4_val g h0 h1 h2 e₁ z₁ h₁, norm4_val g h0 h1 h2 e₂ z₂ h₂]
    rfl
  | .mul e₁ e₂, z, h => by
    simp only [norm4, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val_mulN x y₁ y₂ a b hy₁ hy₂, norm4_val g h0 h1 h2 e₁ z₁ h₁,
      norm4_val g h0 h1 h2 e₂ z₂ h₂]
    rfl
  | .neg e₁, z, h => by
    simp only [norm4, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val_negB, norm4_val g h0 h1 h2 e₁ z₁ h₁]
    rfl
  | .inv e₁, z, h => by
    simp only [norm4, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨z₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    rw [val_invB x y₁ y₂ a b hy₁ hy₂ z₁ (hP _ (by simpa using hz)),
      norm4_val g h0 h1 h2 e₁ z₁ h₁]
    rfl

end Sem

end Biquad
