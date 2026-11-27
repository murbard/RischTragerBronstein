import RischTragerBronstein.Algebraic.NFRatTest
import RischTragerBronstein.Computable.RatRoots
import RischTragerBronstein.Computable.RDENonCancelExpBound

/-!
# A number field as a constant field of the tower deciders

`HasNatTest (NF M)` and `CPoly.HasRatRoots (NF M)` for `NF M = ℚ[θ]/(M)`: natural numbers are
recognised by `ratTest`, and a rational root of a polynomial over `NF M` is a root of each of its
coordinate polynomials over `ℚ` in the power basis. With these, `Tower.integrate3` and the tree
decisions `decide3_*_spec` run over `ℚ(i)`: sines and cosines together with a logarithm or an
arctangent.
-/

open Polynomial CPoly

namespace NFC

variable (M : CPoly ℚ) [hM : Fact (Irreducible (toPoly M))]

lemma eq_ratCast_of_ratTest {c : NF M} (h : ratTest M c = true) :
    c = ((c.1.getD 0 0 : ℚ) : NF M) := of_decide_eq_true h

lemma getD_zero_ratCast (q : ℚ) : ((q : ℚ) : NF M).1.getD 0 0 = q := by
  have h := eq_ratCast_of_ratTest M (ratTest_ratCast M q)
  exact (Rat.cast_injective h).symm

instance : HasNatTest (NF M) where
  natTest x := if ratTest M x then HasNatTest.natTest (x.1.getD 0 0) else none
  natTest_spec x n := by
    constructor
    · intro h
      split_ifs at h with hr
      have hq : x.1.getD 0 0 = (n : ℚ) := (HasNatTest.natTest_spec _ n).mp h
      rw [eq_ratCast_of_ratTest M hr, hq, Rat.cast_natCast]
    · intro h
      have hx : x = (((n : ℚ) : ℚ) : NF M) := by rw [h, Rat.cast_natCast]
      have hr : ratTest M x = true := by rw [hx]; exact ratTest_ratCast M _
      have hq : x.1.getD 0 0 = (n : ℚ) := by rw [hx]; exact getD_zero_ratCast M _
      rw [if_pos hr]
      exact (HasNatTest.natTest_spec _ n).mpr hq

/-- The `j`-th coordinate polynomial. -/
def coordPoly (j : ℕ) (P : CPoly (NF M)) : CPoly ℚ := P.map fun c ↦ c.1.getD j 0

lemma eval_coordPoly (j : ℕ) (q : ℚ) : ∀ P : CPoly (NF M),
    (toPoly (coordPoly M j P)).eval q = coordNF M j ((toPoly P).eval (q : NF M))
  | [] => by simp [coordPoly]
  | a :: P => by
    have ih := eval_coordPoly j q P
    have hsm : ((q : ℚ) : NF M) * (toPoly P).eval (q : NF M) = q • (toPoly P).eval (q : NF M) :=
      (Rat.smul_def q _).symm
    simp only [coordPoly, List.map_cons, toPoly_cons, eval_add, eval_C, eval_mul, eval_X] at ih ⊢
    rw [ih, hsm, map_add, map_smul, smul_eq_mul]
    rfl

lemma getD_map_zero {α β : Type*} [Zero α] [Zero β] (g : α → β) (hg : g 0 = 0) :
    ∀ (l : List α) (k : ℕ), (l.map g).getD k 0 = g (l.getD k 0)
  | [], k => by simp [hg]
  | a :: l, 0 => by simp
  | a :: l, k + 1 => by simpa using getD_map_zero g hg l k

lemma coordPoly_ne_zero (P : CPoly (NF M)) (hP : toPoly P ≠ 0) :
    ∃ j, j < Kron.degC M ∧ toPoly (coordPoly M j P) ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k, (toPoly P).coeff k ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hP (Polynomial.ext fun k ↦ by rw [hall k, coeff_zero])
  set c := (toPoly P).coeff k with hc
  have hc1 : toPoly c.1 ≠ 0 := fun h0 ↦ hk (toAR_injective M (by
    rw [toAR_zero]
    change AdjoinRoot.mk (toPoly M) (toPoly c.1) = 0
    rw [h0, map_zero]))
  obtain ⟨j, hj⟩ : ∃ j, (toPoly c.1).coeff j ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hc1 (Polynomial.ext fun j ↦ by rw [hall j, coeff_zero])
  refine ⟨j, ?_, fun h0 ↦ hj ?_⟩
  · rw [degC_eq_f]
    exact lt_of_le_of_lt (le_natDegree_of_ne_zero hj) (natDegree_val_lt M c)
  · have h1 := congrArg (fun Q : ℚ[X] ↦ Q.coeff k) h0
    simp only [coeff_zero, coeff_toPoly, coordPoly] at h1
    have h2 : (P.map fun c : NF M ↦ c.1.getD j 0).getD k 0 = (P.getD k 0).1.getD j 0 :=
      getD_map_zero (fun c : NF M ↦ c.1.getD j 0) (map_zero (coordNF M j)) P k
    rw [h2, ← coeff_toPoly P k, ← hc] at h1
    rw [← getD_eq_coeff, h1]

instance : HasRatRoots (NF M) where
  ratRoots P := (List.range (Kron.degC M)).flatMap fun j ↦ HasRatRoots.ratRoots (coordPoly M j P)
  ratRoots_spec P q hP hq := by
    obtain ⟨j, hj, hne⟩ := coordPoly_ne_zero M P hP
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_range.mpr hj, HasRatRoots.ratRoots_spec _ q hne ?_⟩
    rw [Rat.cast_id, eval_coordPoly, hq, map_zero]

end NFC
