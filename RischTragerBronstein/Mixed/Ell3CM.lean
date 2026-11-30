import RischTragerBronstein.Mixed.Abel3Sum
import RischTragerBronstein.Mixed.EllTwist

/-!
# Complex multiplication by `ζ₃` on `Y² = X³ + B`, and points with rational coordinates

On `W : Y² = X³ + B` over a field `K` of characteristic zero with `ζ² + ζ + 1 = 0`:

* `mulZ ζ : W(K) →+ W(K)`, `(X, Y) ↦ (ζX, Y)`, is a group homomorphism (`mulZf_add`);
* `P + [ζ]P + [ζ²]P = 0` (`sum3`), so `[ζ]² = −1 − [ζ]`; the points `(0, Y)` have order `3`
  (`flex_three`);
* **`cm_key`**: for points `U, V` with rational coordinates (`B ∈ ℚ`), `U + [ζ]V = 0` in `W(K)`
  forces `3U = 3V = 0` in `W(ℚ)` (`ζ ∉ ℚ`, so `[ζ]V` has a rational abscissa only when `X(V) = 0`).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace Ell3

/-- `Y² = X³ + B`. -/
abbrev WS {K : Type*} [Field K] (B : K) : Affine K := (FFHeight.shortF 0 B).toAffine

section Gen

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] {B : K}

lemma ws_eq {x y : K} : (WS B).Equation x y ↔ y ^ 2 = x ^ 3 + B := by
  rw [equation_iff]; simp [FFHeight.shortF]

lemma ws_negY (x y : K) : (WS B).negY x y = -y := by simp [negY, FFHeight.shortF]

lemma ws_ns (hB : B ≠ 0) {x y : K} (h : y ^ 2 = x ^ 3 + B) : (WS B).Nonsingular x y := by
  rw [nonsingular_iff]
  refine ⟨ws_eq.mpr h, ?_⟩
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [FFHeight.shortF, zero_mul, mul_zero, add_zero, sub_zero] at h1 h2
  have hx : x = 0 := by
    have : (3 : K) * x ^ 2 = 0 := h1.symm
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by norm_num)
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  have hy : y = 0 := by
    have : (2 : K) * y = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by norm_num)
    · exact h
  apply hB
  rw [hx, hy] at h
  linear_combination -h

lemma ws_eq_of_ns {x y : K} (h : (WS B).Nonsingular x y) : y ^ 2 = x ^ 3 + B := ws_eq.mp h.1

variable {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
include hζ

lemma zeta_cube : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ

lemma zeta_ne : ζ ≠ 0 := by
  intro h; rw [h] at hζ; norm_num at hζ

lemma ns_mulZ {x y : K} (h : (WS B).Nonsingular x y) : (WS B).Nonsingular (ζ * x) y := by
  have hc := zeta_cube hζ
  rw [nonsingular_iff] at h ⊢
  obtain ⟨he, h2⟩ := h
  refine ⟨ws_eq.mpr (by rw [ws_eq.mp he]; linear_combination (-(x ^ 3)) * hc), ?_⟩
  simp only [FFHeight.shortF, zero_mul, mul_zero, add_zero, sub_zero] at h2 ⊢
  rcases h2 with h2 | h2
  · left
    intro h0
    apply h2
    have hz := zeta_ne hζ
    have : ζ ^ 2 * (3 * x ^ 2) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hz
    · rw [h]
  · right; exact h2

/-- `(X, Y) ↦ (ζX, Y)` on points. -/
noncomputable def mulZf : (WS B).Point → (WS B).Point
  | .zero => .zero
  | .some x y h => .some (ζ * x) y (ns_mulZ hζ h)

lemma mulZf_some {x y : K} (h : (WS B).Nonsingular x y) :
    mulZf hζ (.some x y h) = .some (ζ * x) y (ns_mulZ hζ h) := rfl

lemma slope_mulZ (x1 x2 y1 y2 : K) (hxy : ¬(x1 = x2 ∧ y1 = (WS B).negY x2 y2)) :
    (WS B).slope (ζ * x1) (ζ * x2) y1 y2 = ζ ^ 2 * (WS B).slope x1 x2 y1 y2 := by
  have hz := zeta_ne hζ
  have hc := zeta_cube hζ
  by_cases hx : x1 = x2
  · have hy : y1 ≠ (WS B).negY x2 y2 := fun h ↦ hxy ⟨hx, h⟩
    have hy' : y1 ≠ (WS B).negY (ζ * x2) y2 := by rw [ws_negY] at hy ⊢; exact hy
    rw [slope_of_Y_ne (by rw [hx]) hy', slope_of_Y_ne hx hy]
    simp only [FFHeight.shortF, negY, zero_mul, mul_zero, add_zero, sub_zero]
    ring
  · have hx' : ζ * x1 ≠ ζ * x2 := fun h ↦ hx (mul_left_cancel₀ hz h)
    rw [slope_of_X_ne hx', slope_of_X_ne hx]
    have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
    have hinv : ζ⁻¹ = ζ ^ 2 := by
      rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right]
      linear_combination hc
    calc (y1 - y2) / (ζ * x1 - ζ * x2) = ζ⁻¹ * ((y1 - y2) / (x1 - x2)) := by
          rw [← mul_sub]; field_simp
      _ = ζ ^ 2 * ((y1 - y2) / (x1 - x2)) := by rw [hinv]

lemma mulZf_add (P Q : (WS B).Point) : mulZf hζ (P + Q) = mulZf hζ P + mulZf hζ Q := by
  have hz := zeta_ne hζ
  have hc := zeta_cube hζ
  rcases P with _ | ⟨x1, y1, h1⟩
  · rfl
  rcases Q with _ | ⟨x2, y2, h2⟩
  · rfl
  by_cases hxy : x1 = x2 ∧ y1 = (WS B).negY x2 y2
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, mulZf_some, mulZf_some,
      Point.add_of_Y_eq (by rw [hxy.1]) (by rw [ws_negY] at hxy ⊢; exact hxy.2)]
    rfl
  · have hxy' : ¬(ζ * x1 = ζ * x2 ∧ y1 = (WS B).negY (ζ * x2) y2) := by
      rintro ⟨h1', h2'⟩
      exact hxy ⟨mul_left_cancel₀ hz h1', by rw [ws_negY] at h2' ⊢; exact h2'⟩
    rw [Point.add_some hxy, mulZf_some, mulZf_some, mulZf_some, Point.add_some hxy']
    simp only [Point.some.injEq]
    rw [slope_mulZ hζ x1 x2 y1 y2 hxy]
    set ℓ := (WS B).slope x1 x2 y1 y2
    constructor
    · simp only [addX, FFHeight.shortF, zero_mul, add_zero, sub_zero]
      linear_combination (-(ℓ ^ 2 * ζ)) * hc
    · simp only [addY, negAddY, addX, negY, FFHeight.shortF, zero_mul, add_zero, sub_zero]
      linear_combination (ℓ ^ 3 * (ζ ^ 3 + 1) - ℓ * (2 * x1 + x2)) * hc

/-- **`[ζ]` as a group homomorphism.** -/
noncomputable def mulZ : (WS B).Point →+ (WS B).Point where
  toFun := mulZf hζ
  map_zero' := rfl
  map_add' := mulZf_add hζ

lemma mulZ_some {x y : K} (h : (WS B).Nonsingular x y) :
    mulZ hζ (.some x y h) = .some (ζ * x) y (ns_mulZ hζ h) := rfl

omit hζ in
/-- **The points `(0, Y)` have order `3`.** -/
lemma flex_three (hB : B ≠ 0) {y : K} (h : (WS B).Nonsingular 0 y) :
    (3 : ℤ) • (Point.some 0 y h : (WS B).Point) = 0 := by
  have hy : y ≠ 0 := by
    intro h0; apply hB
    have := ws_eq_of_ns h; rw [h0] at this; linear_combination -this
  have hne : y ≠ (WS B).negY 0 y := by
    rw [ws_negY]; intro h'; apply hy; linear_combination h' / 2
  have h2 : (Point.some 0 y h : (WS B).Point) + Point.some 0 y h = -Point.some 0 y h := by
    rw [Point.add_self_of_Y_ne hne, Point.neg_some]
    simp only [Point.some.injEq]
    rw [slope_of_Y_ne rfl hne]
    simp only [addX, addY, negAddY, negY, FFHeight.shortF]
    constructor <;> ring
  have : (3 : ℤ) • (Point.some 0 y h : (WS B).Point) =
      (Point.some 0 y h + Point.some 0 y h) + Point.some 0 y h := by
    rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_zsmul, add_zsmul, one_zsmul]
  rw [this, h2, neg_add_cancel]

/-- **`P + [ζ]P + [ζ²]P = 0`.** -/
lemma sum3 (hB : B ≠ 0) (P : (WS B).Point) : P + mulZ hζ P + mulZ hζ (mulZ hζ P) = 0 := by
  have hz := zeta_ne hζ
  have hc := zeta_cube hζ
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  rw [mulZ_some, mulZ_some]
  by_cases hx : x = 0
  · subst hx
    have e : ∀ (h' : (WS B).Nonsingular (ζ * 0) y), (Point.some (ζ * 0) y h' : (WS B).Point) =
        Point.some 0 y h := fun h' ↦ by simp [Point.some.injEq]
    have e2 : ∀ (h' : (WS B).Nonsingular (ζ * (ζ * 0)) y),
        (Point.some (ζ * (ζ * 0)) y h' : (WS B).Point) = Point.some 0 y h := fun h' ↦ by
      simp [Point.some.injEq]
    rw [e, e2]
    have := flex_three hB h
    rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_zsmul, add_zsmul, one_zsmul] at this
    exact this
  · have hne : x ≠ ζ * x := by
      intro h'
      have : (ζ - 1) * x = 0 := by linear_combination -h'
      rcases mul_eq_zero.mp this with h1 | h1
      · have : ζ = 1 := by linear_combination h1
        rw [this] at hζ; norm_num at hζ
      · exact hx h1
    rw [Point.add_of_X_ne hne]
    have hl : (WS B).slope x (ζ * x) y y = 0 := by
      rw [slope_of_X_ne hne, sub_self, zero_div]
    have e : ∀ h', (Point.some ((WS B).addX x (ζ * x) ((WS B).slope x (ζ * x) y y))
        ((WS B).addY x (ζ * x) y ((WS B).slope x (ζ * x) y y)) h' : (WS B).Point) =
        -Point.some (ζ * (ζ * x)) y (ns_mulZ hζ (ns_mulZ hζ h)) := fun h' ↦ by
      rw [Point.neg_some]
      simp only [Point.some.injEq, hl, ws_negY]
      simp only [addX, addY, negAddY, negY, FFHeight.shortF]
      constructor
      · linear_combination (-x) * hζ
      · ring
    rw [e, neg_add_cancel]

lemma mulZ_mulZ (hB : B ≠ 0) (P : (WS B).Point) : mulZ hζ (mulZ hζ P) = -P - mulZ hζ P := by
  have := sum3 hζ hB P
  calc mulZ hζ (mulZ hζ P) = (P + mulZ hζ P + mulZ hζ (mulZ hζ P)) - P - mulZ hζ P := by abel
    _ = -P - mulZ hζ P := by rw [this]; abel

end Gen

/-! ### Points with rational coordinates -/

section Rat

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

lemma ws_baseChange (B : ℚ) : ((WS B)⁄K) = WS (algebraMap ℚ K B) := by
  simp [WS, FFHeight.shortF, Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma ws_self (B : ℚ) : WS B = ((WS B)⁄ℚ) := by
  simp [WS, FFHeight.shortF, Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

variable (K) in
/-- **Rational points in `W(K)`.** -/
noncomputable def iotaQ (B : ℚ) : (WS B).Point →+ (WS (algebraMap ℚ K B)).Point :=
  (FFHeight.castHom (ws_baseChange (K := K) B)).comp
    ((Point.map (W' := WS B) (Algebra.ofId ℚ K)).comp (FFHeight.castHom (ws_self B)))

lemma iotaQ_injective (B : ℚ) : Function.Injective (iotaQ K B) :=
  (FFHeight.castHom_injective _).comp ((Point.map_injective _).comp (FFHeight.castHom_injective _))

lemma iotaQ_some (B : ℚ) {x y : ℚ} (h : (WS B).Nonsingular x y) :
    ∃ h', iotaQ K B (.some x y h) = .some (algebraMap ℚ K x) (algebraMap ℚ K y) h' := by
  refine ⟨?_, ?_⟩
  · have hB := ws_eq_of_ns h
    rw [nonsingular_iff]
    have hh := h
    rw [nonsingular_iff] at hh
    refine ⟨ws_eq.mpr (by rw [← map_pow, hB]; simp), ?_⟩
    simp only [FFHeight.shortF, zero_mul, mul_zero, add_zero, sub_zero] at hh ⊢
    rcases hh.2 with h2 | h2
    · left; intro h0; apply h2
      have h3 : (algebraMap ℚ K) (3 * x ^ 2) = 0 := by
        rw [map_mul, map_pow, map_ofNat]; exact h0.symm
      exact ((map_eq_zero_iff _ (algebraMap ℚ K).injective).mp h3).symm
    · right; intro h0; apply h2
      have : algebraMap ℚ K y = algebraMap ℚ K (-y) := by rw [map_neg]; exact h0
      exact (algebraMap ℚ K).injective this
  · simp only [iotaQ, AddMonoidHom.comp_apply, FFHeight.castHom_some, Point.map_some]
    simp [Algebra.ofId_apply]

lemma iotaQ_zero (B : ℚ) : iotaQ K B 0 = 0 := map_zero _

/-- A primitive cube root of unity is not rational. -/
lemma zeta_not_rat {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) (q : ℚ) : algebraMap ℚ K q ≠ ζ := by
  intro h
  have : algebraMap ℚ K (q ^ 2 + q + 1) = 0 := by rw [map_add, map_add, map_pow, h, map_one, hζ]
  have h0 : q ^ 2 + q + 1 = 0 := (map_eq_zero_iff _ (algebraMap ℚ K).injective).mp this
  nlinarith [sq_nonneg (q + 1 / 2)]

/-- **The key lemma**: `U + [ζ]V = 0` for rational `U, V` forces `3U = 3V = 0`. -/
theorem cm_key {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) {B : ℚ} (hB : B ≠ 0) (U V : (WS B).Point)
    (h : iotaQ K B U + mulZ hζ (iotaQ K B V) = 0) : (3 : ℤ) • U = 0 ∧ (3 : ℤ) • V = 0 := by
  rcases V with _ | ⟨x, y, hV⟩
  · change (3 : ℤ) • U = 0 ∧ (3 : ℤ) • (0 : (WS B).Point) = 0
    change iotaQ K B U + mulZ hζ (iotaQ K B 0) = 0 at h
    rw [iotaQ_zero, map_zero, add_zero] at h
    have hU : U = 0 := iotaQ_injective B (by rw [h, iotaQ_zero])
    rw [hU]; exact ⟨smul_zero _, smul_zero _⟩
  obtain ⟨hV', eV⟩ := iotaQ_some (K := K) B hV
  rw [eV, mulZ_some] at h
  rcases U with _ | ⟨xu, yu, hU⟩
  · change iotaQ K B 0 + _ = 0 at h
    rw [iotaQ_zero, zero_add] at h; exact absurd h (by simp)
  obtain ⟨hU', eU⟩ := iotaQ_some (K := K) B hU
  rw [eU, ← eq_neg_iff_add_eq_zero, Point.neg_some] at h
  simp only [Point.some.injEq] at h
  obtain ⟨hx, -⟩ := h
  have hx0 : x = 0 := by
    by_contra hx0
    apply zeta_not_rat hζ (xu / x)
    rw [map_div₀, hx]
    have : algebraMap ℚ K x ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hx0
    field_simp
  have hxu0 : xu = 0 := by
    rw [hx0, map_zero, mul_zero] at hx
    exact (map_eq_zero_iff _ (algebraMap ℚ K).injective).mp hx
  subst hx0; subst hxu0
  exact ⟨flex_three hB hU, flex_three hB hV⟩

end Rat

end Ell3
