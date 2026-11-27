import RischTragerBronstein.Mixed.KumPoles
import RischTragerBronstein.Algebraic.Genus0Front

/-!
# Conics, from the expression

`kumData_val`: the canonical data of an expression on `yⁿ = p(x)` give its value,
`⟦e⟧ = ∑ⱼ Aⱼ/D · yʲ`, in every realization.

`kumConic q e`: the genus-zero decider `conicDecide` on the data of `e` (`y² = q(x)`, `q` of
degree `1` or `2` with a rational parametrisation). `kumConic_spec`: every answer is correct in
every realization of the conic generating its field — the statement of `kumFast_spec`, from the
expression tree, the rationalising substitution being inside the theorem.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup Tower Tower.PrimN Tower.Genus0Auto

universe u

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- **The value of an expression from its canonical data.** -/
theorem kumData_val (n : ℕ) (p : CPoly ℚ) (e : EE) (A : List (CPoly ℚ)) (D : CPoly ℚ)
    (hd : kumData n p e = some (A, D)) (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) :
    0 < n ∧ evE (kumC n p) T e.nodesOf e = ∑ j ∈ Finset.range n,
      aeval T.S.x ((toPoly (A.getD j [])).map (algebraMap ℚ Cc)) /
        aeval T.S.x ((toPoly D).map (algebraMap ℚ Cc)) * T.S.y ^ j := by
  unfold kumData at hd
  obtain ⟨AD0, hraw, hred⟩ := Option.map_eq_some_iff.mp hd
  unfold kumRaw at hraw
  split_ifs at hraw with hn0
  obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.mp hraw
  split_ifs at h1 with hlen
  obtain rfl := Option.some.inj h1
  refine ⟨hn0, ?_⟩
  rw [← comp_spec (kumC n p) T e.nodesOf 0 T.mixHyp_zero.tr e c hc, kum_val n p T c hlen]
  have hQv := aeval_codeQ_ne_zero T.S (cvNorm (kumC n p) c)
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have := reduceAD_val T.S n (codeW (cvNorm (kumC n p) c), codeQ (cvNorm (kumC n p) c)) hQv j
    (Finset.mem_range.mp hj)
  rw [hred] at this
  rw [this]

/-- **The conic decider on the data of the expression.** -/
def kumConic (q : CPoly ℚ) (e : EE) : Option Bool :=
  (kumData 2 q e).bind fun AD ↦
    conicDecide q ((AD.1.getD 0 [], AD.2), (AD.1.getD 1 [], AD.2))

/-- **Every answer of `kumConic` is correct**, in every realization of the conic generating its
field. -/
theorem kumConic_spec (q : CPoly ℚ) (e : EE) (b : Bool) (h : kumConic q e = some b)
    (T : MTower (kumC 2 q) (ksOf (kumC 2 q) e) Cc L) (hgen : ∀ z : L, z ∈ T.F 0) :
    HasElementaryIntegral (evE (kumC 2 q) T e.nodesOf e) ↔ b = true := by
  obtain ⟨⟨A, D⟩, hd, hf⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hn0, hval⟩ := kumData_val 2 q e A D hd T
  have hy : T.S.y ^ 2 = aeval T.S.x (toPoly q) := by
    rw [kumC_hy 2 hn0 q T, aeval_map_algebraMap]
  have hgen' : ∀ z : L, z ∈ IntermediateField.adjoin Cc ({T.S.x, T.S.y} : Set L) := fun z ↦ by
    have hz : z ∈ (Cc⟮T.S.x⟯⟮T.S.y⟯).restrictScalars Cc := hgen z
    rwa [IntermediateField.adjoin_simple_adjoin_simple] at hz
  have hspec := conicDecide_spec T.hC T.hconst T.S.x T.S.y T.hx q hy hgen' _ b hf
  rw [hval, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  exact hspec

end Curves.MT.Front
