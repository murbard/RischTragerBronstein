import RischTragerBronstein.Mixed.Ell3CM

/-!
# The complex-multiplication key lemma over a subfield without `ζ₃`

`Ell3CM.cm_key` is stated for points of `W : Y² = X³ + B` with coordinates in `ℚ`. Its proof
uses of `ℚ` only that it does not contain a primitive cube root of unity. Here the same
statement for a subfield `k` of `K` (an `Algebra k K` of fields of characteristic zero) such
that no element of `k` maps to `ζ`:

* `iotaK K B : W_B(k) →+ W_B(K)`, injective (`iotaK_injective`), `iotaK_some`;
* `zeta_not_sub`: if `X² + X + 1` has no root in `k`, no element of `k` maps to `ζ`;
* **`cm_key_sub`**: for `U, V ∈ W_B(k)`, `U + [ζ]V = 0` in `W_B(K)` forces `3U = 3V = 0` in
  `W_B(k)`.

This is the step of `kyIndep3` (`KYIndep3.lean`, cube roots of a quadratic over an exponential)
that is needed to take the data of the curve and of the points in the tower field `Kₘ` (a
non-constant `B`: the isotrivial Jacobian `Y² = X³ + B` over a function field) in place of `ℚ`;
the heights (`cert3`, over `ℚ`) and the divisor bookkeeping (`Ell3PM`, `Ell3Rel`, rational
casts) are not generalised here.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace Ell3

section Sub

variable {k K : Type*} [Field k] [DecidableEq k] [CharZero k] [Field K] [DecidableEq K]
  [CharZero K] [Algebra k K]

lemma ws_baseChangeK (B : k) : ((WS B)⁄K) = WS (algebraMap k K B) := by
  simp [WS, FFHeight.shortF, Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma ws_selfK (B : k) : WS B = ((WS B)⁄k) := by
  simp [WS, FFHeight.shortF, Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

variable (K) in
/-- **The points with coordinates in `k`, in `W(K)`.** -/
noncomputable def iotaK (B : k) : (WS B).Point →+ (WS (algebraMap k K B)).Point :=
  (FFHeight.castHom (ws_baseChangeK (K := K) B)).comp
    ((Point.map (W' := WS B) (Algebra.ofId k K)).comp (FFHeight.castHom (ws_selfK B)))

lemma iotaK_injective (B : k) : Function.Injective (iotaK K B) :=
  (FFHeight.castHom_injective _).comp ((Point.map_injective _).comp (FFHeight.castHom_injective _))

lemma iotaK_some (B : k) {x y : k} (h : (WS B).Nonsingular x y) :
    ∃ h', iotaK K B (.some x y h) = .some (algebraMap k K x) (algebraMap k K y) h' := by
  refine ⟨?_, ?_⟩
  · have hB := ws_eq_of_ns h
    rw [nonsingular_iff]
    have hh := h
    rw [nonsingular_iff] at hh
    refine ⟨ws_eq.mpr (by rw [← map_pow, hB]; simp), ?_⟩
    simp only [FFHeight.shortF, zero_mul, mul_zero, add_zero, sub_zero] at hh ⊢
    rcases hh.2 with h2 | h2
    · left; intro h0; apply h2
      have h3 : (algebraMap k K) (3 * x ^ 2) = 0 := by
        rw [map_mul, map_pow, map_ofNat]; exact h0.symm
      exact ((map_eq_zero_iff _ (algebraMap k K).injective).mp h3).symm
    · right; intro h0; apply h2
      have : algebraMap k K y = algebraMap k K (-y) := by rw [map_neg]; exact h0
      exact (algebraMap k K).injective this
  · simp only [iotaK, AddMonoidHom.comp_apply, FFHeight.castHom_some, Point.map_some]
    simp [Algebra.ofId_apply]

lemma iotaK_zero (B : k) : iotaK K B 0 = 0 := map_zero _

/-- If `X² + X + 1` has no root in `k`, no element of `k` maps to a primitive cube root of
unity of `K`. -/
lemma zeta_not_sub {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) (hk : ∀ q : k, q ^ 2 + q + 1 ≠ 0) (q : k) :
    algebraMap k K q ≠ ζ := by
  intro h
  have : algebraMap k K (q ^ 2 + q + 1) = 0 := by rw [map_add, map_add, map_pow, h, map_one, hζ]
  exact hk q ((map_eq_zero_iff _ (algebraMap k K).injective).mp this)

/-- **The key lemma over a subfield**: `U + [ζ]V = 0` for `U, V` with coordinates in a subfield
`k` that does not contain `ζ` forces `3U = 3V = 0`. -/
theorem cm_key_sub {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) (hk : ∀ q : k, algebraMap k K q ≠ ζ) {B : k}
    (hB : B ≠ 0) (U V : (WS B).Point)
    (h : iotaK K B U + mulZ hζ (iotaK K B V) = 0) : (3 : ℤ) • U = 0 ∧ (3 : ℤ) • V = 0 := by
  rcases V with _ | ⟨x, y, hV⟩
  · change (3 : ℤ) • U = 0 ∧ (3 : ℤ) • (0 : (WS B).Point) = 0
    change iotaK K B U + mulZ hζ (iotaK K B 0) = 0 at h
    rw [iotaK_zero, map_zero, add_zero] at h
    have hU : U = 0 := iotaK_injective B (by rw [h, iotaK_zero])
    rw [hU]; exact ⟨smul_zero _, smul_zero _⟩
  obtain ⟨hV', eV⟩ := iotaK_some (K := K) B hV
  rw [eV, mulZ_some] at h
  rcases U with _ | ⟨xu, yu, hU⟩
  · change iotaK K B 0 + _ = 0 at h
    rw [iotaK_zero, zero_add] at h; exact absurd h (by simp)
  obtain ⟨hU', eU⟩ := iotaK_some (K := K) B hU
  rw [eU, ← eq_neg_iff_add_eq_zero, Point.neg_some] at h
  simp only [Point.some.injEq] at h
  obtain ⟨hx, -⟩ := h
  have hx0 : x = 0 := by
    by_contra hx0
    apply hk (xu / x)
    rw [map_div₀, hx]
    have : algebraMap k K x ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hx0
    field_simp
  have hxu0 : xu = 0 := by
    rw [hx0, map_zero, mul_zero] at hx
    exact (map_eq_zero_iff _ (algebraMap k K).injective).mp hx
  subst hx0; subst hxu0
  exact ⟨flex_three hB hU, flex_three hB hV⟩

end Sub

end Ell3
