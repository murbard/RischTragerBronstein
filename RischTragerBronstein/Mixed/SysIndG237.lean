import RischTragerBronstein.Mixed.SysIndM2
import RischTragerBronstein.Computable.IndFast237

/-!
# (a237) The bound on the indicial roots, the values of the norm by elimination

`indBound237`: the bound `indBound2` with the coefficients of the indicial norm computed by
`indCoeffsG237` (`Computable/IndFast237.lean`: the multiplication matrix by successive shifts,
its determinant by Gaussian elimination). **Same specification**: its answers bound every natural
indicial root (`indBound237_spec`, the statement of `indBound2_spec`), and it always answers when
no irreducible factor of the monic `q` divides `dq` (`indBound237_isSome`, the statement of
`indBound2_isSome`).

`indBound2` (a218, a237: `detF` with the minors computed once) spends `d 2ᵈ⁻¹` products per
value at `d = deg q`, and `d` divisions of `P Xʲ`; this one `d³/3` and one division, then
`d − 1` reductions of `X r`. Not the same function (the codes of the coefficients differ, their
values do not).
-/

open Polynomial CPoly

set_option linter.unusedSectionVars false

namespace Curves.MT

open Sup Curves.LT Tower.Sys

/-- **The bound on the natural indicial roots**, the norm by elimination. -/
def indBound237 (Fc : BPoly ℚ) (ks : (m : ℕ) → KindC m) (m d n : ℕ) (q dq : GPoly (LC m))
    (A0 : Fin n → Fin n → GPoly (LC m)) : Option ℕ :=
  intRootBound2 Fc ks m (indCoeffsG237 (MO Fc ks m) (mcst Fc ks m) d n q dq A0)

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]

namespace MTower

variable (T : MTower Fc ks Cc L)

/-- **Every natural indicial root at a factor of `q` is bounded by `indBound237`.** -/
theorem indBound237_spec (m : ℕ) (h : T.Tr m) (d n : ℕ) (q dq : GPoly (LC m))
    (A0 : Fin n → Fin n → GPoly (LC m)) (hq : (GPoly.toPoly (T.MP m h) q).Monic)
    (hd : (GPoly.toPoly (T.MP m h) q).natDegree = d) (B : ℕ)
    (hB : indBound237 Fc ks m d n q dq A0 = some B) (e : ℕ) (p : (T.F m)[X]) (hp : Irreducible p)
    (hpq : p ∣ GPoly.toPoly (T.MP m h) q)
    (hdet : p ∣ (Matrix.of fun i j ↦ semMat (T.MP m h) A0 i j -
      if i = j then C (e : T.F m) * GPoly.toPoly (T.MP m h) dq else 0).det) :
    e ≤ B := by
  unfold indBound237 at hB
  set cs := indCoeffsG237 (MO Fc ks m) (mcst Fc ks m) d n q dq A0 with hcs
  have hρ := indNorm'_eval_eq_zero _ _ hq _ _ p hp hpq hdet
  have hr := indCoeffsG237_root (T.MP m h) (mcst Fc ks m) (T.sem_mcst m h) d q dq A0 hq hd _ hρ
  refine T.intRootBound2_spec m h cs B hB e ?_
  rw [Tower.NestP.zipWith_sum_getD (fun (c : Cc) (v : LC m) ↦ algebraMap Cc (T.F m) c *
    (T.MP m h).sem v) 0 (MO Fc ks m).zero (fun _ ↦ by simp), ← hr]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Tower.NestP.NestTower.getD_range_map _ _ (Finset.mem_range.mp hj), T.algebraMap_ratCast]
  push_cast
  rfl

/-- **`indBound237` answers** when no irreducible factor of the monic `q` divides `dq`. -/
theorem indBound237_isSome (m : ℕ) (h : T.Tr m) (d n : ℕ) (q dq : GPoly (LC m))
    (A0 : Fin n → Fin n → GPoly (LC m)) (hq : (GPoly.toPoly (T.MP m h) q).Monic)
    (hd : (GPoly.toPoly (T.MP m h) q).natDegree = d)
    (hpd : ∀ p : (T.F m)[X], Irreducible p → p ∣ GPoly.toPoly (T.MP m h) q →
      ¬ p ∣ GPoly.toPoly (T.MP m h) dq) :
    (indBound237 Fc ks m d n q dq A0).isSome := by
  unfold indBound237
  have hne := indNorm'_ne_zero (GPoly.toPoly (T.MP m h) q) (GPoly.toPoly (T.MP m h) dq) hq
    (semMat (T.MP m h) A0) hpd
  obtain ⟨j, hj⟩ : ∃ j, (indNorm' (GPoly.toPoly (T.MP m h) q) (GPoly.toPoly (T.MP m h) dq)
      (semMat (T.MP m h) A0)).coeff j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (Polynomial.ext fun j ↦ by rw [hc j, coeff_zero])
  have hdeg := natDegree_indNorm' (GPoly.toPoly (T.MP m h) q) (GPoly.toPoly (T.MP m h) dq)
    (semMat (T.MP m h) A0)
  rw [hd] at hdeg
  have hjle : j ≤ d * n := by
    by_contra hlt
    exact hj (coeff_eq_zero_of_natDegree_lt (by omega))
  have hsem := sem_indCoeffsG237 (T.MP m h) (mcst Fc ks m) (T.sem_mcst m h) d q dq A0 hq hd j
  refine T.intRootBound2_isSome m h _ j (by rw [length_indCoeffsG237]; omega) ?_
  rw [hsem]; exact hj

end MTower

end Curves.MT
