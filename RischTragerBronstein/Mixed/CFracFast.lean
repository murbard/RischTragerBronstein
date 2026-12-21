import RischTragerBronstein.Computable.CFracIn

/-!
# The tower step with a fast path for polynomial codes (a195)

`COps.monomial O w` works on fractions `(num, den)` of coded polynomials without normalization:
a sum cross-multiplies, a derivative squares the denominator.  When the codes are polynomials
(`den = [1]`) these are multiplications by `1` at every level of a tower, and over three nested
levels one operation of the top level costs milliseconds (`Mixed/LaurentExp2Decide.lean`:
`cos(x) tan(exp(exp x))`, 3.4 s).

`COps.monomialF O w` has the same operations, with the sum, the product and the derivative
computed on the numerators when the denominators are literally `[O.one]`.  It models the same
semantics: `CField.monomialInF` is `CField.monomialIn` with the operations replaced
(`CField.ofSemEq`).
-/

open Polynomial Differential

namespace CField

/-- A model stays a model when its operations are replaced by operations with the same values. -/
def ofSemEq {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
    (O' : COps α) (hzero : M.sem O'.zero = 0) (hone : M.sem O'.one = 1)
    (hadd : ∀ a b, M.sem (O'.add a b) = M.sem a + M.sem b)
    (hneg : ∀ a, M.sem (O'.neg a) = -M.sem a)
    (hmul : ∀ a b, M.sem (O'.mul a b) = M.sem a * M.sem b)
    (hinv : ∀ a, M.sem (O'.inv a) = (M.sem a)⁻¹)
    (hderiv : ∀ a, M.sem (O'.deriv a) = (M.sem a)′)
    (hnat : ∀ n : ℕ, M.sem (O'.natCast n) = (n : K))
    (hz : ∀ a, O'.isZero a = true ↔ M.sem a = 0) : CField α K O' where
  sem := M.sem
  sem_zero := hzero
  sem_one := hone
  sem_add := hadd
  sem_neg := hneg
  sem_mul := hmul
  sem_inv := hinv
  sem_deriv := hderiv
  sem_natCast := hnat
  isZero_iff := hz

end CField

namespace COps

variable {α : Type*} (O : COps α) [DecidableEq α]

/-- **The tower step with a fast path**: the operations of `COps.monomial O w`, computed on the
numerators when the denominators are `[O.one]`. -/
def monomialF (w : GPoly α) : COps (GFrac α) where
  zero := ([], [O.one])
  one := ([O.one], [O.one])
  add := fun a b ↦
    if a.2 = [O.one] ∧ b.2 = [O.one] then (GPoly.add O a.1 b.1, [O.one])
    else (O.monomial w).add a b
  neg := fun a ↦ (GPoly.neg O a.1, a.2)
  mul := fun a b ↦
    if a.2 = [O.one] ∧ b.2 = [O.one] then (GPoly.mul O a.1 b.1, [O.one])
    else (O.monomial w).mul a b
  inv := fun a ↦ (a.2, a.1)
  deriv := fun a ↦
    if a.2 = [O.one] then (GPoly.derivT O w a.1, [O.one]) else (O.monomial w).deriv a
  isZero := fun a ↦ GPoly.isZero O a.1 || GPoly.isZero O a.2
  natCast := fun n ↦ ([O.natCast n], [O.one])

end COps

namespace CField

variable {α K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)
  [DecidableEq α]

/-- **The fast tower step models the same field**: `COps.monomialF O w` in any fraction field `L`
of `K[X]` with `P′ = implicitDeriv W P`, with the semantics of `CField.monomialIn`. -/
noncomputable def monomialInF (w : GPoly α) (L : Type*) [Field L] [Differential L]
    [Algebra K[X] L] [IsFractionRing K[X] L] [Differential K[X]] [DifferentialAlgebra K[X] L]
    (hD : ∀ P : K[X], P′ = implicitDeriv (GPoly.toPoly M w) P) :
    CField (GFrac α) L (O.monomialF w) :=
  have hone : GPoly.toPoly M [O.one] = 1 := by
    rw [GPoly.toPoly_cons, GPoly.toPoly_nil, mul_zero, add_zero, M.sem_one, C_1]
  (M.monomialIn w L hD).ofSemEq (O.monomialF w)
    (M.monomialIn w L hD).sem_zero (M.monomialIn w L hD).sem_one
    (fun a b ↦ by
      by_cases h : a.2 = [O.one] ∧ b.2 = [O.one]
      · have h1 : (O.monomialF w).add a b = (GPoly.add O a.1 b.1, [O.one]) := if_pos h
        rw [h1]
        change GFrac.semIn M L _ = GFrac.semIn M L a + GFrac.semIn M L b
        simp only [GFrac.semIn, h.1, h.2, hone, GPoly.toPoly_add, map_add, map_one, div_one]
      · have h1 : (O.monomialF w).add a b = (O.monomial w).add a b := if_neg h
        rw [h1]
        exact (M.monomialIn w L hD).sem_add a b)
    (M.monomialIn w L hD).sem_neg
    (fun a b ↦ by
      by_cases h : a.2 = [O.one] ∧ b.2 = [O.one]
      · have h1 : (O.monomialF w).mul a b = (GPoly.mul O a.1 b.1, [O.one]) := if_pos h
        rw [h1]
        change GFrac.semIn M L _ = GFrac.semIn M L a * GFrac.semIn M L b
        simp only [GFrac.semIn, h.1, h.2, hone, GPoly.toPoly_mul, map_mul, map_one, div_one]
      · have h1 : (O.monomialF w).mul a b = (O.monomial w).mul a b := if_neg h
        rw [h1]
        exact (M.monomialIn w L hD).sem_mul a b)
    (M.monomialIn w L hD).sem_inv
    (fun a ↦ by
      by_cases h : a.2 = [O.one]
      · have h1 : (O.monomialF w).deriv a = (GPoly.derivT O w a.1, [O.one]) := if_pos h
        rw [h1]
        change GFrac.semIn M L _ = (GFrac.semIn M L a)′
        simp only [GFrac.semIn, h, hone, map_one, div_one]
        rw [GPoly.toPoly_derivT, ← hD, deriv_algebraMap]
      · have h1 : (O.monomialF w).deriv a = (O.monomial w).deriv a := if_neg h
        rw [h1]
        exact (M.monomialIn w L hD).sem_deriv a)
    (M.monomialIn w L hD).sem_natCast
    (M.monomialIn w L hD).isZero_iff

@[simp] lemma sem_monomialInF (w : GPoly α) (L : Type*) [Field L] [Differential L]
    [Algebra K[X] L] [IsFractionRing K[X] L] [Differential K[X]] [DifferentialAlgebra K[X] L]
    (hD : ∀ P : K[X], P′ = implicitDeriv (GPoly.toPoly M w) P) (q : GFrac α) :
    (M.monomialInF w L hD).sem q = (M.monomialIn w L hD).sem q := rfl

end CField
