import RischTragerBronstein.Computable.CField

/-!
# The complexification of a computable model (a231)

`O.cplx : COps (α × α)`: the codes `(a, b)` of `a + κ b`, `κ² = −1`, with the operations of
`O`. `M.cplx κ … : CField (α × α) K O.cplx` is a model **in the same field `K`**, for a constant
`κ ∈ K` with `κ² = −1`, when `κ` is not in the image of the codes: `sem a + κ sem b = 0` only for
`sem a = sem b = 0` (`hinj`; this is what makes the zero test `isZero a && isZero b` correct).

Everything that is generic in a computable model (`GPoly`, `GPoly.rdeNC`, Hermite reduction, the
residue test, `COps.monomial`) is thereby available with coefficients in `K₀(i)` for the codes of
a field `K₀` given over `ℚ`.
-/

open Polynomial Differential

namespace COps

variable {α : Type*}

/-- **The operations on pairs `(a, b)`, read `a + κ b` with `κ² = −1`.** Products and inverses
of codes with a zero second component stay of that form. -/
def cplx (O : COps α) : COps (α × α) where
  zero := (O.zero, O.zero)
  one := (O.one, O.zero)
  add a b := (O.add a.1 b.1, O.add a.2 b.2)
  neg a := (O.neg a.1, O.neg a.2)
  mul a b :=
    if O.isZero a.2 && O.isZero b.2 then (O.mul a.1 b.1, O.zero)
    else (O.add (O.mul a.1 b.1) (O.neg (O.mul a.2 b.2)), O.add (O.mul a.1 b.2) (O.mul a.2 b.1))
  inv a :=
    if O.isZero a.2 then (O.inv a.1, O.zero)
    else
      let n := O.inv (O.add (O.mul a.1 a.1) (O.mul a.2 a.2))
      (O.mul a.1 n, O.neg (O.mul a.2 n))
  deriv a := (O.deriv a.1, O.deriv a.2)
  isZero a := O.isZero a.1 && O.isZero a.2
  natCast n := (O.natCast n, O.zero)

end COps

namespace CField

variable {α K : Type*} [Field K] [Differential K] {O : COps α}

/-- **The model of the pairs**: `sem (a, b) = sem a + κ sem b`. -/
def cplx (M : CField α K O) (κ : K) (hκ : κ ^ 2 = -1) (hκ' : κ′ = 0)
    (hinj : ∀ a b, M.sem a + κ * M.sem b = 0 → M.sem a = 0 ∧ M.sem b = 0) :
    CField (α × α) K O.cplx where
  sem a := M.sem a.1 + κ * M.sem a.2
  sem_zero := by simp [COps.cplx, M.sem_zero]
  sem_one := by simp [COps.cplx, M.sem_zero, M.sem_one]
  sem_add a b := by simp only [COps.cplx, M.sem_add]; ring
  sem_neg a := by simp only [COps.cplx, M.sem_neg]; ring
  sem_mul a b := by
    simp only [COps.cplx]
    split_ifs with h
    · rw [Bool.and_eq_true] at h
      have h1 := (M.isZero_iff _).mp h.1
      have h2 := (M.isZero_iff _).mp h.2
      simp only [M.sem_mul, M.sem_zero, h1, h2]; ring
    · simp only [M.sem_add, M.sem_neg, M.sem_mul]
      linear_combination (-(M.sem a.2 * M.sem b.2)) * hκ
  sem_inv a := by
    simp only [COps.cplx]
    split_ifs with h
    · have h1 := (M.isZero_iff _).mp h
      simp only [M.sem_inv, M.sem_zero, h1]; ring
    · simp only [M.sem_add, M.sem_neg, M.sem_mul, M.sem_inv]
      by_cases h0 : M.sem a.1 + κ * M.sem a.2 = 0
      · obtain ⟨h1, h2⟩ := hinj _ _ h0
        simp [h1, h2]
      · have h0' : M.sem a.1 - κ * M.sem a.2 ≠ 0 := fun hc ↦ by
          have := hinj a.1 (O.neg a.2) (by rw [M.sem_neg]; linear_combination hc)
          rw [M.sem_neg, neg_eq_zero] at this
          exact h0 (by rw [this.1, this.2]; ring)
        have hn : M.sem a.1 * M.sem a.1 + M.sem a.2 * M.sem a.2 =
            (M.sem a.1 + κ * M.sem a.2) * (M.sem a.1 - κ * M.sem a.2) := by
          linear_combination (M.sem a.2 * M.sem a.2) * hκ
        rw [hn]
        have e1 : M.sem a.1 * ((M.sem a.1 + κ * M.sem a.2) * (M.sem a.1 - κ * M.sem a.2))⁻¹ +
            κ * -(M.sem a.2 * ((M.sem a.1 + κ * M.sem a.2) * (M.sem a.1 - κ * M.sem a.2))⁻¹) =
            (M.sem a.1 - κ * M.sem a.2) *
              ((M.sem a.1 + κ * M.sem a.2) * (M.sem a.1 - κ * M.sem a.2))⁻¹ := by ring
        rw [e1, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ h0', mul_one]
  sem_deriv a := by
    simp only [COps.cplx, M.sem_deriv, map_add, Derivation.leibniz, hκ', smul_eq_mul]
    ring
  sem_natCast n := by simp [COps.cplx, M.sem_natCast, M.sem_zero]
  isZero_iff a := by
    simp only [COps.cplx, Bool.and_eq_true, M.isZero_iff]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]; ring
    · exact hinj _ _

@[simp] lemma sem_cplx (M : CField α K O) (κ : K) (hκ : κ ^ 2 = -1) (hκ' : κ′ = 0)
    (hinj : ∀ a b, M.sem a + κ * M.sem b = 0 → M.sem a = 0 ∧ M.sem b = 0) (a : α × α) :
    (M.cplx κ hκ hκ' hinj).sem a = M.sem a.1 + κ * M.sem a.2 := rfl

end CField
