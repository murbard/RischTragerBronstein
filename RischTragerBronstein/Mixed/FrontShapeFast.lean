import RischTragerBronstein.Mixed.FrontTotalCurve

/-!
# The shape test of a curve without interpolating its discriminant

`CurveProb.shapeOK` asks that `R0 = disc · D` be non-zero, where `disc = discRC Fc n k` is the
discriminant `Res_Y(F, F_Y)`, computed by Lagrange interpolation at the `n (n − 1) k + 1` points
`0, 1, …`. For `y⁸ = x⁸ + 1` these are 449 points: the interpolation (cubic in the number of
points, in exact rationals) takes minutes, while the test only needs to know that the interpolant
is not zero, and the interpolant is zero exactly when every interpolated value is zero.

* `discNZ Fc n k`: some value `discAt Fc c`, `c = 0, 1, …, n (n − 1) k`, is non-zero (in practice
  the first one: one resultant);
* **`discNZ_iff`**: `discNZ Fc n k = true ↔ toPoly (discRC Fc n k) ≠ 0`;
* **`shapeOK_eq_shapeOKF`**: `shapeOK` with the test on `R0` replaced by `discNZ` and `D ≠ 0`;
* `@[csimp]` **`curveShape_eq_curveShapeF`** and **`frontOKc_eq_frontOKcF`**: the compiled side
  condition of the total decision on curves (`frontOKc`, `totalRN`) uses it. The functions are
  equal: nothing changes but the time.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace Curves

open CPoly Sup

/-- Some interpolated value of the discriminant is non-zero. -/
def discNZ (Fc : BPoly ℚ) (n k : ℕ) : Bool :=
  (natPts (n * (n - 1) * k) : List ℚ).any fun c ↦ discAt Fc c != 0

/-- **The interpolated discriminant is non-zero iff one of its values is.** -/
theorem discNZ_iff (Fc : BPoly ℚ) (n k : ℕ) :
    discNZ Fc n k = true ↔ toPoly (discRC Fc n k) ≠ 0 := by
  set d := n * (n - 1) * k
  constructor
  · intro h
    obtain ⟨c, hc, hne⟩ := List.any_eq_true.mp h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    intro h0
    have hl : i < (natPts d : List ℚ).length := hi
    have := eval_interpC (natPts d) ((natPts d).map (discAt Fc)) (natPts_nodup d) i hl
    rw [show discRC Fc n k = interpC (natPts d) ((natPts d).map (discAt Fc)) from rfl] at h0
    rw [h0, eval_zero, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map] at this
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne this.symm
  · intro h
    by_contra hn
    apply h
    have hz : ∀ c ∈ (natPts d : List ℚ), discAt Fc c = 0 := by
      intro c hc
      by_contra hne
      exact hn (List.any_eq_true.mpr ⟨c, hc, by simpa using hne⟩)
    rw [show discRC Fc n k = interpC (natPts d) ((natPts d).map (discAt Fc)) from rfl,
      toPoly_interpC]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i < (natPts d : List ℚ).length := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map,
      hz _ (List.getElem_mem hi'), zero_div, Polynomial.C_0, zero_mul]

/-- `0 < (trim R0).length` without interpolation. -/
theorem trim_R0_pos_iff (P : CurveProb ℚ) :
    decide (0 < (trim P.R0).length) = (discNZ P.Fc P.n P.k && !isZero P.D) := by
  have h1 : 0 < (trim P.R0).length ↔ toPoly (discRC P.Fc P.n P.k) ≠ 0 ∧ toPoly P.D ≠ 0 := by
    rw [List.length_pos_iff, ne_eq, trim_eq_nil_iff, CurveProb.R0, toPoly_trim, toPoly_mul,
      mul_eq_zero, not_or]
  have h2 : (!isZero P.D) = true ↔ toPoly P.D ≠ 0 := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, isZero_iff]
  by_cases h : 0 < (trim P.R0).length
  · rw [decide_eq_true h]
    obtain ⟨ha, hb⟩ := h1.mp h
    rw [(discNZ_iff _ _ _).mpr ha, h2.mpr hb]; rfl
  · rw [decide_eq_false h]
    symm
    rw [Bool.and_eq_false_iff]
    by_contra hc
    push Not at hc
    simp only [ne_eq, Bool.not_eq_false] at hc
    exact h (h1.mpr ⟨(discNZ_iff _ _ _).mp hc.1, h2.mp hc.2⟩)

/-- `shapeOK` with the test on `R0` by `discNZ`. -/
def CurveProb.shapeOKF (P : CurveProb ℚ) : Bool :=
  decide (0 < P.n) && decide (P.Fc.length = P.n + 1) && decide (P.Fc.getD P.n [] = [1]) &&
  decide ((invB P.Fc P.k (P.k * P.n)).length = P.n + 1) &&
  decide ((invB P.Fc P.k (P.k * P.n)).getD P.n [] = [1]) &&
  (List.range P.Fc.length).all
    (fun j ↦ decide ((P.Fc.getD j []).length + P.k * j ≤ P.k * P.n + 1)) &&
  (List.range P.Fc.length).all (fun j ↦ decide ((P.Fc.getD j []).length ≤ P.k + 1)) &&
  !isZero P.D && (discNZ P.Fc P.n P.k && !isZero P.D) && decide (0 < (trim P.D).length) &&
  (List.range P.A.length).all (fun j ↦ decide ((P.A.getD j []).length + P.k * j ≤ P.DA + 1))

theorem shapeOK_eq_shapeOKF (P : CurveProb ℚ) : P.shapeOK = P.shapeOKF := by
  unfold CurveProb.shapeOK CurveProb.shapeOKF
  rw [trim_R0_pos_iff]

/-- `curveShape` by `shapeOKF`. -/
def curveShapeF (Fc : BPoly ℚ) : Bool := (curveProbQ Fc [] [1]).shapeOKF

/-- **The compiled shape test does not interpolate the discriminant** (the same function). -/
@[csimp] theorem curveShape_eq_curveShapeF : @curveShape = @curveShapeF := by
  funext Fc
  exact shapeOK_eq_shapeOKF _

namespace MT.Front

/-- `frontOKc` with `curveShapeF`. -/
def frontOKcF (Fc : BPoly ℚ) (e : EE) : Bool :=
  curveShapeF Fc && certC Fc (ksOf Fc e) (lvOf Fc e) e.nodesOf.length &&
    (comp Fc e.nodesOf (ksOf Fc e) e.nodesOf.length e).isSome

/-- **The compiled side condition of the total decision on curves** uses `curveShapeF` (the same
function). -/
@[csimp] theorem frontOKc_eq_frontOKcF : @frontOKc = @frontOKcF := by
  funext Fc e
  unfold frontOKc frontOKcF
  rw [curveShape_eq_curveShapeF]

end MT.Front

end Curves
