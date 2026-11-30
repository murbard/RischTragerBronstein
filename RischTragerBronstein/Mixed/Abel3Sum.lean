import RischTragerBronstein.Mixed.Abel3Ord

/-!
# Abel's theorem for `y³ = a₂x² + a₁x + a₀` (Abel bridge for cube roots, step 2)

The curve `y³ = p(x)`, `p = a₂x² + a₁x + a₀` (`a₂ ≠ 0`, squarefree), is the elliptic curve
`W₃ : Y² = X³ + B`, `B = a₂²(a₁² − 4a₂a₀)/4`, through `(X, Y) = (a₂ y, a₂² x + a₂a₁/2)`:
`(a₂²x + h)² − (a₂y)³ − B = a₂³(p(x) − y³)` (`key3`, `h = a₂a₁/2`). A point `(X, Y)` of `W₃` sits
at `((Y − h)/a₂², X/a₂)` on the curve (`δ3`). The line `Y = ℓX + ν` of `W₃` is the function
`x − κ − μy` (`μ = ℓ/a₂`, `κ = (ν − h)/a₂²`), the vertical `X = X₀` is `y − X₀/a₂`.

* `divIs_line3`, `divIs_vert3`: their divisors are `δ P₁ + δ P₂ + δ (−(P₁ + P₂))` and
  `δ P + δ (−P)`;
* **`abel3_sum`**: a function with affine divisor `∑ nᵢ δ Pᵢ` forces `∑ nᵢ Pᵢ = 0` in `W₃(C)`;
* **`exists_h3`** (the converse construction): a function with divisor
  `∑ nᵢ δ Pᵢ − δ (∑ nᵢ Pᵢ)`.
-/

open Polynomial IntermediateField WeierstrassCurve WeierstrassCurve.Affine

namespace Differential

namespace SuperData

open scoped Classical

section Gen3

variable {C : Type*} [Field C] [CharZero C]

/-- `B = a₂²(a₁² − 4a₂a₀)/4`. -/
def B3 (a2 a1 a0 : C) : C := a2 ^ 2 * (a1 ^ 2 - 4 * a2 * a0) / 4

/-- `h = a₂a₁/2`. -/
def hC3 (a2 a1 : C) : C := a2 * a1 / 2

lemma key3 (a2 a1 a0 t y : C) :
    (a2 ^ 2 * t + hC3 a2 a1) ^ 2 - (a2 * y) ^ 3 - B3 a2 a1 a0 =
      a2 ^ 3 * (a2 * t ^ 2 + a1 * t + a0 - y ^ 3) := by
  simp only [B3, hC3]; ring


end Gen3

variable {C L : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field L] [Algebra C L]
variable {S : SuperData C L} {a2 a1 a0 : C}

/-- Mathlib's model `Y² = X³ + B`. -/
abbrev W3 (a2 a1 a0 : C) : Affine C := WA 0 (B3 a2 a1 a0)

variable (a2 a1 a0) in
/-- The indicator of the point `((Y − h)/a₂², X/a₂)` (`0` for the origin). -/
noncomputable def δ3 : (W3 a2 a1 a0).Point → C × C → ℤ
  | .zero => 0
  | .some x y _ => fun Q ↦ if Q = ((y - hC3 a2 a1) / a2 ^ 2, x / a2) then 1 else 0

lemma eq3 {x y : C} (h : (W3 a2 a1 a0).Nonsingular x y) : y ^ 2 = x ^ 3 + B3 a2 a1 a0 := by
  have := (equation_iff x y).mp h.1
  simp [FFHeight.shortF] at this; linear_combination this

lemma negY3 (x y : C) : (W3 a2 a1 a0).negY x y = -y := by simp [negY, FFHeight.shortF]

/-- **The cubic of a line** of `W₃`. -/
theorem line_poly3 (x1 y1 x2 y2 : C) (h1 : (W3 a2 a1 a0).Equation x1 y1)
    (h2 : (W3 a2 a1 a0).Equation x2 y2)
    (hxy : ¬(x1 = x2 ∧ y1 = (W3 a2 a1 a0).negY x2 y2)) :
    X ^ 3 + Polynomial.C (B3 a2 a1 a0) -
        (Polynomial.C ((W3 a2 a1 a0).slope x1 x2 y1 y2) * X +
          Polynomial.C (y1 - (W3 a2 a1 a0).slope x1 x2 y1 y2 * x1)) ^ 2 =
      (X - Polynomial.C x1) * (X - Polynomial.C x2) *
        (X - Polynomial.C ((W3 a2 a1 a0).addX x1 x2 ((W3 a2 a1 a0).slope x1 x2 y1 y2))) := by
  have key := addPolynomial_slope h1 h2 hxy
  generalize (W3 a2 a1 a0).slope x1 x2 y1 y2 = ℓ at key ⊢
  generalize hx3 : (W3 a2 a1 a0).addX x1 x2 ℓ = x3 at key ⊢
  simp only [addPolynomial, linePolynomial, Affine.polynomial, FFHeight.shortF] at key
  apply Polynomial.funext
  intro t
  have := congrArg (Polynomial.eval t) key
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_neg, map_zero, zero_mul,
    add_zero, sub_zero, map_sub, map_mul, map_add, map_pow] at this ⊢
  linear_combination -this

variable (hn3 : S.n = 3) (ha2 : a2 ≠ 0)
  (hpE : S.p = Polynomial.C a2 * X ^ 2 + Polynomial.C a1 * X + Polynomial.C a0)
include hn3 ha2 hpE

lemma curve_eq3 {α β : C} (hv : β ^ S.n = (S.p.map (algebraMap C C)).eval α) :
    β ^ 3 = a2 * α ^ 2 + a1 * α + a0 := by
  have h := hv; rw [hn3] at h; rw [h, hpE]; simp

lemma point_on3 (x y : C) (h : (W3 a2 a1 a0).Nonsingular x y) :
    (x / a2) ^ S.n = (S.p.map (algebraMap C C)).eval ((y - hC3 a2 a1) / a2 ^ 2) := by
  have he := eq3 h
  have hk := key3 a2 a1 a0 ((y - hC3 a2 a1) / a2 ^ 2) (x / a2)
  have e1 : a2 ^ 2 * ((y - hC3 a2 a1) / a2 ^ 2) + hC3 a2 a1 = y := by field_simp; ring
  have e2 : a2 * (x / a2) = x := by field_simp
  rw [e1, e2, he] at hk
  rw [hn3, hpE]
  simp only [Algebra.algebraMap_self, Polynomial.map_id, eval_add, eval_mul, eval_C, eval_pow,
    eval_X]
  have h3 : a2 ^ 3 ≠ 0 := pow_ne_zero _ ha2
  have : a2 ^ 3 * (a2 * ((y - hC3 a2 a1) / a2 ^ 2) ^ 2 + a1 * ((y - hC3 a2 a1) / a2 ^ 2) + a0 -
      (x / a2) ^ 3) = 0 := by rw [← hk]; ring
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 h3
  · linear_combination -h0

omit hn3 ha2 hpE in
lemma δ3_nonneg (P : (W3 a2 a1 a0).Point) (z : C × C) : 0 ≤ δ3 a2 a1 a0 P z := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [δ3]
  · simp only [δ3]; split_ifs <;> norm_num

omit hn3 ha2 hpE in
lemma δ3_self (x y : C) (h : (W3 a2 a1 a0).Nonsingular x y) :
    δ3 a2 a1 a0 (Point.some x y h) ((y - hC3 a2 a1) / a2 ^ 2, x / a2) = 1 := by
  simp [δ3]

/-- **Verticals**: `y − X_R/a₂` has divisor `δ R + δ (−R)`. -/
lemma divIs_vert3 (x y : C) (h : (W3 a2 a1 a0).Nonsingular x y) :
    S.DivIs (S.vertT (x / a2))
      (δ3 a2 a1 a0 (Point.some x y h) + δ3 a2 a1 a0 (-Point.some x y h)) := by
  intro α β hv
  rw [S.ordAt_vertT hn3 (x / a2) α β hv]
  have he := eq3 h
  set tp := (y - hC3 a2 a1) / a2 ^ 2 with htp
  set tm := (-y - hC3 a2 a1) / a2 ^ 2 with htm
  have hfac : S.p - Polynomial.C ((x / a2) ^ 3) =
      Polynomial.C a2 * ((X - Polynomial.C tp) * (X - Polynomial.C tm)) := by
    rw [hpE]
    apply Polynomial.funext
    intro t
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    have hk := key3 a2 a1 a0 t (x / a2)
    have e2 : a2 * (x / a2) = x := by field_simp
    rw [e2] at hk
    have h3 : a2 ^ 3 ≠ 0 := pow_ne_zero _ ha2
    rw [htp, htm]
    field_simp
    have : a2 ^ 3 * (a2 * t ^ 2 + a1 * t + a0 - (x / a2) ^ 3) =
        (a2 ^ 2 * t + hC3 a2 a1 - y) * (a2 ^ 2 * t + hC3 a2 a1 + y) := by
      rw [← hk]; linear_combination he
    field_simp at this
    linear_combination this
  have hprod : ((X - Polynomial.C tp) * (X - Polynomial.C tm) : C[X]) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  rw [hfac, rootMultiplicity_mul (mul_ne_zero (by simpa using ha2) hprod), rootMultiplicity_C,
    zero_add, rootMultiplicity_mul hprod, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
  simp only [Point.neg_some, δ3, Pi.add_apply, Prod.mk.injEq, negY3]
  have hneg : (-y - hC3 a2 a1) / a2 ^ 2 = tm := rfl
  rw [hneg]
  by_cases hb : β = x / a2
  · simp only [hb, and_true, if_true]
    push_cast
    split_ifs <;> simp
  · simp [hb]

open Classical in
/-- **The divisor of a line** (as orders): `x − κ − μy` with `μ = ℓ/a₂`, `κ = (ν − h)/a₂²`. -/
theorem ordAt_line3 (hB : B3 a2 a1 a0 ≠ 0) (x1 y1 x2 y2 : C) (h1 : (W3 a2 a1 a0).Equation x1 y1)
    (h2 : (W3 a2 a1 a0).Equation x2 y2)
    (hxy : ¬(x1 = x2 ∧ y1 = (W3 a2 a1 a0).negY x2 y2)) (α β : C)
    (hv : β ^ S.n = (S.p.map (algebraMap C C)).eval α) :
    let ℓ := (W3 a2 a1 a0).slope x1 x2 y1 y2
    let ν := y1 - ℓ * x1
    let x3 := (W3 a2 a1 a0).addX x1 x2 ℓ
    S.ordAt C (S.lineT (ℓ / a2) ((ν - hC3 a2 a1) / a2 ^ 2)) α β =
      if α = (ν - hC3 a2 a1) / a2 ^ 2 + ℓ / a2 * β then
        (((X - Polynomial.C x1) * (X - Polynomial.C x2) * (X - Polynomial.C x3)).rootMultiplicity
          (a2 * β) : ℤ)
      else 0 := by
  intro ℓ ν x3
  set mu := ℓ / a2 with hmu_def
  set ka := (ν - hC3 a2 a1) / a2 ^ 2 with hka_def
  have hQ : X ^ 3 + Polynomial.C (B3 a2 a1 a0) - (Polynomial.C ℓ * X + Polynomial.C ν) ^ 2 =
      (X - Polynomial.C x1) * (X - Polynomial.C x2) * (X - Polynomial.C x3) :=
    line_poly3 x1 y1 x2 y2 h1 h2 hxy
  have hprod : ((X - Polynomial.C x1) * (X - Polynomial.C x2) * (X - Polynomial.C x3) : C[X]) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
  have hcv := curve_eq3 hn3 ha2 hpE hv
  have hκ : a2 ^ 2 * ka + hC3 a2 a1 = ν := by rw [hka_def]; field_simp; ring
  split_ifs with hon
  swap
  · exact S.ordAt_lineT_off hn3 mu ka α β hv hon
  -- `a₂³ β³ = ν'² − B` on the line, with `ν' = a₂²α + h`
  have hk0 := key3 a2 a1 a0 α β
  rw [← hcv, sub_self, mul_zero] at hk0
  by_cases hℓ : ℓ = 0
  · -- horizontal line: `x − κ`
    have hmu0 : mu = 0 := by rw [hmu_def, hℓ, zero_div]
    have hακ : α = ka := by rw [hon, hmu0, zero_mul, add_zero]
    rw [hmu0, lineT_zero, S.ordAt_polyX _ (X_sub_C_ne_zero ka) α β hv]
    simp only [Algebra.algebraMap_self, Polynomial.map_id, rootMultiplicity_X_sub_C, hακ,
      if_true]
    rw [← hQ, hℓ]
    simp only [map_zero, zero_mul, zero_add]
    have hν2 : (a2 * β) ^ 3 = ν ^ 2 - B3 a2 a1 a0 := by
      rw [← hκ, ← hακ]; linear_combination -hk0
    by_cases hβ : β = 0
    · -- branch point: triple root
      rw [if_pos hβ, hβ, mul_zero]
      have hB' : B3 a2 a1 a0 = ν ^ 2 := by
        have := hν2; rw [hβ, mul_zero] at this; linear_combination this
      have e : (X ^ 3 + Polynomial.C (B3 a2 a1 a0) - Polynomial.C ν ^ 2 : C[X]) =
          (X - Polynomial.C 0) ^ 3 := by rw [hB']; simp
      rw [e, rootMultiplicity_X_sub_C_pow, hn3]; norm_num
    · rw [if_neg hβ]
      set q : C[X] := X ^ 3 + Polynomial.C (B3 a2 a1 a0) - Polynomial.C ν ^ 2 with hq
      have hq0 : q.eval (a2 * β) = 0 := by
        rw [hq]; simp only [eval_sub, eval_add, eval_pow, eval_X, eval_C]; rw [hν2]; ring
      have hqd' : (Polynomial.derivative q).eval (a2 * β) = 3 * (a2 * β) ^ 2 := by
        rw [hq]; simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_C, derivative_pow,
          derivative_mul, derivative_X, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          eval_natCast, eval_one, eval_zero]
        norm_num
        first | done | ring
      have hqd : (Polynomial.derivative q).eval (a2 * β) ≠ 0 := by
        rw [hqd']
        exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero ha2 hβ))
      have hqne : q ≠ 0 := by intro h0; apply hqd; rw [h0]; simp
      have hpos : 0 < q.rootMultiplicity (a2 * β) := (rootMultiplicity_pos hqne).mpr hq0
      have hle : ¬ 1 < q.rootMultiplicity (a2 * β) := by
        rw [one_lt_rootMultiplicity_iff_isRoot hqne]; exact fun h ↦ hqd h.2
      have : q.rootMultiplicity (a2 * β) = 1 := by omega
      rw [this]; norm_num
  have hmu : mu ≠ 0 := div_ne_zero hℓ ha2
  by_cases hβ : β = 0
  · -- branch point on a non-horizontal line
    have hακ : α = ka := by rw [hon, hβ, mul_zero, add_zero]
    have he : (S.p.map (algebraMap C C)).eval ka = 0 := by
      rw [← hακ, ← hv, hβ, zero_pow S.hn.ne']
    rw [hβ, mul_zero, hακ, S.ordAt_lineT_br hn3 mu ka hmu he]
    rw [← hQ]
    set q : C[X] := X ^ 3 + Polynomial.C (B3 a2 a1 a0) - (Polynomial.C ℓ * X + Polynomial.C ν) ^ 2
      with hq
    have hν2 : ν ^ 2 = B3 a2 a1 a0 := by
      rw [← hκ, ← hακ]; have := hk0; rw [hβ] at this; linear_combination this
    have hν0 : ν ≠ 0 := by intro h0; apply hB; rw [← hν2, h0]; ring
    have hq0 : q.eval 0 = 0 := by
      rw [hq]; simp only [eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_mul]; rw [← hν2]; ring
    have hqd' : (Polynomial.derivative q).eval 0 = -(2 * ν * ℓ) := by
      rw [hq]; simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_C, derivative_pow,
        derivative_mul, derivative_X, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        eval_natCast, eval_one, eval_zero]
      norm_num
      first | done | ring
    have hqd : (Polynomial.derivative q).eval 0 ≠ 0 := by
      rw [hqd']
      intro h0
      have : (2 : C) * ν * ℓ = 0 := by linear_combination -h0
      rcases mul_eq_zero.mp this with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact two_ne_zero h4
        · exact hν0 h4
      · exact hℓ h3
    have hqne : q ≠ 0 := by intro h0; apply hqd; rw [h0]; simp
    have hpos : 0 < q.rootMultiplicity 0 := (rootMultiplicity_pos hqne).mpr hq0
    have hle : ¬ 1 < q.rootMultiplicity 0 := by
      rw [one_lt_rootMultiplicity_iff_isRoot hqne]; exact fun h ↦ hqd h.2
    have : q.rootMultiplicity 0 = 1 := by omega
    rw [this]; norm_num
  · -- non-branch point on a non-horizontal line
    rw [S.ordAt_lineT_nb hn3 mu ka hmu a2 a1 a0 hpE α β hβ hv hon]
    set t1 := ka + mu * (x1 / a2)
    set t2 := ka + mu * (x2 / a2)
    set t3 := ka + mu * (x3 / a2)
    have hN : (X - Polynomial.C ka) ^ 3 - Polynomial.C (mu ^ 3) * S.p =
        (X - Polynomial.C t1) * (X - Polynomial.C t2) * (X - Polynomial.C t3) := by
      rw [hpE]
      apply Polynomial.funext
      intro t
      obtain ⟨A, rfl⟩ : ∃ A, t = ka + mu * A / a2 := ⟨a2 * (t - ka) / mu, by field_simp; ring⟩
      have hQA := congrArg (Polynomial.eval A) hQ
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hQA ⊢
      have hℓ' : ℓ = mu * a2 := by rw [hmu_def]; field_simp
      rw [hℓ'] at hQA
      have hY : a2 ^ 2 * (ka + mu * A / a2) + hC3 a2 a1 = mu * a2 * A + ν := by
        rw [← hκ]; field_simp; ring
      have hk0 := key3 a2 a1 a0 (ka + mu * A / a2) 0
      rw [hY] at hk0
      have hk : ((mu * a2 * A + ν) ^ 2 - B3 a2 a1 a0) / a2 ^ 3 =
          a2 * (ka + mu * A / a2) ^ 2 + a1 * (ka + mu * A / a2) + a0 := by
        rw [div_eq_iff (pow_ne_zero 3 ha2)]; linear_combination hk0
      simp only [t1, t2, t3]
      linear_combination (mu / a2) ^ 3 * hQA + mu ^ 3 * hk
    have hprodN : ((X - Polynomial.C t1) * (X - Polynomial.C t2) * (X - Polynomial.C t3) : C[X]) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
    rw [hN, rootMultiplicity_mul hprodN,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C,
      rootMultiplicity_mul hprod,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    have hiff : ∀ xi : C, (α = ka + mu * (xi / a2)) ↔ (a2 * β = xi) := by
      intro xi
      rw [hon]
      constructor
      · intro h
        have : mu * β = mu * (xi / a2) := by linear_combination h
        have := mul_left_cancel₀ hmu this
        rw [this]; field_simp
      · intro h; rw [← h]; field_simp
    simp only [t1, t2, t3, hiff]

/-- **Lines**: the divisor of `x − κ − μy` is `δ P₁ + δ P₂ + δ (−(P₁ + P₂))`. -/
lemma divIs_line3 (hB : B3 a2 a1 a0 ≠ 0) (x1 y1 x2 y2 : C) (h1 : (W3 a2 a1 a0).Nonsingular x1 y1)
    (h2 : (W3 a2 a1 a0).Nonsingular x2 y2)
    (hxy : ¬(x1 = x2 ∧ y1 = (W3 a2 a1 a0).negY x2 y2)) :
    S.DivIs (S.lineT ((W3 a2 a1 a0).slope x1 x2 y1 y2 / a2)
        ((y1 - (W3 a2 a1 a0).slope x1 x2 y1 y2 * x1 - hC3 a2 a1) / a2 ^ 2))
      (δ3 a2 a1 a0 (Point.some x1 y1 h1) + δ3 a2 a1 a0 (Point.some x2 y2 h2) +
        δ3 a2 a1 a0 (-(Point.some x1 y1 h1 + Point.some x2 y2 h2))) := by
  intro α β hv
  have := ordAt_line3 hn3 ha2 hpE hB x1 y1 x2 y2 h1.1 h2.1 hxy α β hv
  dsimp only at this
  rw [this, Point.add_some hxy, Point.neg_some]
  simp only [δ3, Pi.add_apply, Prod.mk.injEq]
  set ℓ := (W3 a2 a1 a0).slope x1 x2 y1 y2
  set x3 := (W3 a2 a1 a0).addX x1 x2 ℓ
  have e : (W3 a2 a1 a0).negY x3 ((W3 a2 a1 a0).addY x1 x2 y1 ℓ) = ℓ * x3 + (y1 - ℓ * x1) := by
    rw [addY, negY_negY, negAddY]
    show ℓ * ((W3 a2 a1 a0).addX x1 x2 ℓ - x1) + y1 = ℓ * (W3 a2 a1 a0).addX x1 x2 ℓ + (y1 - ℓ * x1)
    ring
  rw [e]
  have hprod : ((X - Polynomial.C x1) * (X - Polynomial.C x2) * (X - Polynomial.C x3) : C[X]) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
  rw [rootMultiplicity_mul hprod,
    rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
  have hy2 : y2 = ℓ * x2 + (y1 - ℓ * x1) := by
    by_cases hx : x1 = x2
    · have hy : y1 ≠ (W3 a2 a1 a0).negY x2 y2 := fun h ↦ hxy ⟨hx, h⟩
      have := Y_eq_of_Y_ne h1.1 h2.1 hx hy
      rw [← hx, ← this]; ring
    · have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
      have hl : ℓ = (y1 - y2) / (x1 - x2) := slope_of_X_ne hx
      rw [hl]; field_simp; ring
  set ν := y1 - ℓ * x1
  have hpt : ∀ xi yi : C, yi = ℓ * xi + ν →
      ((α = (yi - hC3 a2 a1) / a2 ^ 2 ∧ β = xi / a2) ↔
        (α = (ν - hC3 a2 a1) / a2 ^ 2 + ℓ / a2 * β ∧ a2 * β = xi)) := by
    intro xi yi hyi
    constructor
    · rintro ⟨hα, hβ⟩
      refine ⟨?_, by rw [hβ]; field_simp⟩
      rw [hα, hβ, hyi]; field_simp; ring
    · rintro ⟨hα, hβ⟩
      have hβ' : β = xi / a2 := by rw [← hβ]; field_simp
      refine ⟨?_, hβ'⟩
      rw [hα, hβ', hyi]; field_simp; ring
  simp only [hpt x1 y1 (by ring), hpt x2 y2 hy2, hpt x3 (ℓ * x3 + ν) rfl]
  by_cases hon : α = (ν - hC3 a2 a1) / a2 ^ 2 + ℓ / a2 * β
  · simp only [hon, true_and, if_true]
    push_cast
    split_ifs <;> simp
  · simp [hon]

lemma point_on3' (x y : C) (h : (W3 a2 a1 a0).Nonsingular x y) :
    (x / a2) ^ S.n = (S.p.map (algebraMap C C)).eval ((y - hC3 a2 a1) / a2 ^ 2) :=
  point_on3 hn3 ha2 hpE x y h

/-- **For all `P, Q`: a function with divisor `δ P + δ Q − δ (P + Q)`.** -/
lemma exists_g3 (hB : B3 a2 a1 a0 ≠ 0) (P Q : (W3 a2 a1 a0).Point) :
    ∃ g : C⟮S.x⟯⟮S.y⟯, g ≠ 0 ∧
      S.DivIs g (δ3 a2 a1 a0 P + δ3 a2 a1 a0 Q - δ3 a2 a1 a0 (P + Q)) := by
  rcases P with _ | ⟨x1, y1, h1⟩
  · refine ⟨1, one_ne_zero, divIs_congr divIs_one ?_⟩
    have e : (Point.zero : (W3 a2 a1 a0).Point) + Q = Q := zero_add Q
    rw [e]; funext z; simp [δ3]
  rcases Q with _ | ⟨x2, y2, h2⟩
  · refine ⟨1, one_ne_zero, divIs_congr divIs_one ?_⟩
    have e : Point.some x1 y1 h1 + (Point.zero : (W3 a2 a1 a0).Point) = Point.some x1 y1 h1 :=
      add_zero _
    rw [e]; funext z; simp [δ3]
  by_cases hxy : x1 = x2 ∧ y1 = (W3 a2 a1 a0).negY x2 y2
  · have hv := divIs_vert3 (S := S) hn3 ha2 hpE x1 y1 h1
    have hne := ne_zero_of_divIs hv _ _ (point_on3 hn3 ha2 hpE x1 y1 h1) (by
      have e1 := δ3_self x1 y1 h1
      have e2 := δ3_nonneg (-Point.some x1 y1 h1) ((y1 - hC3 a2 a1) / a2 ^ 2, x1 / a2)
      simp only [Pi.add_apply]; omega)
    refine ⟨S.vertT (x1 / a2), hne, divIs_congr hv ?_⟩
    rw [Point.add_of_Y_eq hxy.1 hxy.2]
    have hQ : -Point.some x1 y1 h1 = Point.some x2 y2 h2 := by
      rw [Point.neg_some]; simp only [Point.some.injEq]
      refine ⟨hxy.1, ?_⟩
      rw [hxy.2, ← hxy.1, negY_negY]
    rw [hQ]; funext z; simp [δ3]
  · have hl := divIs_line3 (S := S) hn3 ha2 hpE hB x1 y1 x2 y2 h1 h2 hxy
    set R := Point.some x1 y1 h1 + Point.some x2 y2 h2 with hR
    have hRe : R = Point.some _ _ (nonsingular_add h1 h2 hxy) := Point.add_some hxy
    set x3 := (W3 a2 a1 a0).addX x1 x2 ((W3 a2 a1 a0).slope x1 x2 y1 y2)
    set y3 := (W3 a2 a1 a0).addY x1 x2 y1 ((W3 a2 a1 a0).slope x1 x2 y1 y2)
    have h3 : (W3 a2 a1 a0).Nonsingular x3 y3 := nonsingular_add h1 h2 hxy
    have hvt := divIs_vert3 (S := S) hn3 ha2 hpE x3 y3 h3
    have hlne := ne_zero_of_divIs hl _ _ (point_on3 hn3 ha2 hpE x1 y1 h1) (by
        have e1 := δ3_self x1 y1 h1
        have e2 := δ3_nonneg (Point.some x2 y2 h2) ((y1 - hC3 a2 a1) / a2 ^ 2, x1 / a2)
        have e3 := δ3_nonneg (-R) ((y1 - hC3 a2 a1) / a2 ^ 2, x1 / a2)
        simp only [Pi.add_apply]; omega)
    have hvne := ne_zero_of_divIs hvt _ _ (point_on3 hn3 ha2 hpE x3 y3 h3) (by
      have e1 := δ3_self x3 y3 h3
      have e2 := δ3_nonneg (-Point.some x3 y3 h3) ((y3 - hC3 a2 a1) / a2 ^ 2, x3 / a2)
      simp only [Pi.add_apply]; omega)
    refine ⟨_ * (S.vertT (x3 / a2))⁻¹, mul_ne_zero hlne (inv_ne_zero hvne),
      divIs_congr (divIs_mul hlne (inv_ne_zero hvne) hl (divIs_inv hvt)) ?_⟩
    rw [hRe]
    funext z; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring

omit hn3 ha2 hpE in
variable (a2 a1 a0) in
/-- The divisor `∑ nᵢ δ Pᵢ` of a list. -/
noncomputable def divL3 : List (ℤ × (W3 a2 a1 a0).Point) → C × C → ℤ
  | [] => 0
  | e :: l => e.1 • δ3 a2 a1 a0 e.2 + divL3 l

omit hn3 ha2 hpE in
variable (a2 a1 a0) in
/-- The group sum `∑ nᵢ Pᵢ`. -/
noncomputable def sumL3 : List (ℤ × (W3 a2 a1 a0).Point) → (W3 a2 a1 a0).Point
  | [] => 0
  | e :: l => e.1 • e.2 + sumL3 l

/-- **Adding `n` copies of `P`.** -/
lemma step_n3 (hB : B3 a2 a1 a0 ≠ 0) (E : C × C → ℤ) (s P : (W3 a2 a1 a0).Point)
    (h : C⟮S.x⟯⟮S.y⟯) (hh : h ≠ 0) (hd : S.DivIs h (E - δ3 a2 a1 a0 s)) (n : ℤ) :
    ∃ h' : C⟮S.x⟯⟮S.y⟯, h' ≠ 0 ∧
      S.DivIs h' (E + n • δ3 a2 a1 a0 P - δ3 a2 a1 a0 (s + n • P)) := by
  induction n using Int.induction_on with
  | zero => exact ⟨h, hh, divIs_congr hd (by simp)⟩
  | succ k ih =>
    obtain ⟨h', hh', hd'⟩ := ih
    obtain ⟨g, hg, hdg⟩ := exists_g3 (S := S) hn3 ha2 hpE hB (s + (k : ℤ) • P) P
    refine ⟨h' * g, mul_ne_zero hh' hg, divIs_mul' hh' hg hd' hdg ?_⟩
    have e : s + ((k : ℤ) + 1) • P = s + (k : ℤ) • P + P := by rw [add_smul, one_smul, add_assoc]
    push_cast
    rw [e]
    funext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  | pred k ih =>
    obtain ⟨h', hh', hd'⟩ := ih
    obtain ⟨g, hg, hdg⟩ := exists_g3 (S := S) hn3 ha2 hpE hB (s + (-(k : ℤ) - 1) • P) P
    refine ⟨h' * g⁻¹, mul_ne_zero hh' (inv_ne_zero hg), divIs_mul' hh' (inv_ne_zero hg) hd'
      (divIs_inv hdg) ?_⟩
    have e : s + (-(k : ℤ) - 1) • P + P = s + -(k : ℤ) • P := by
      rw [sub_smul, one_smul]; abel
    rw [e]
    funext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring

/-- **A function with divisor `∑ nᵢ δ Pᵢ − δ (∑ nᵢ Pᵢ)`.** -/
theorem exists_h3 (hB : B3 a2 a1 a0 ≠ 0) (l : List (ℤ × (W3 a2 a1 a0).Point)) :
    ∃ h : C⟮S.x⟯⟮S.y⟯, h ≠ 0 ∧ S.DivIs h (divL3 a2 a1 a0 l - δ3 a2 a1 a0 (sumL3 a2 a1 a0 l)) := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, divIs_congr divIs_one (by funext z; simp [divL3, sumL3, δ3])⟩
  | cons e l ih =>
    obtain ⟨h, hh, hd⟩ := ih
    obtain ⟨h', hh', hd'⟩ := step_n3 (S := S) hn3 ha2 hpE hB (divL3 a2 a1 a0 l)
      (sumL3 a2 a1 a0 l) e.2 h hh hd e.1
    refine ⟨h', hh', divIs_congr hd' ?_⟩
    simp only [divL3, sumL3]
    rw [add_comm (sumL3 a2 a1 a0 l)]
    funext z; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- **Abel's theorem on `y³ = p(x)`**: a function with affine divisor `∑ nᵢ δ Pᵢ` forces
`∑ nᵢ Pᵢ = 0` in `W₃(C)`. -/
theorem abel3_sum (hB : B3 a2 a1 a0 ≠ 0) (l : List (ℤ × (W3 a2 a1 a0).Point))
    (w : C⟮S.x⟯⟮S.y⟯) (hw : w ≠ 0) (hdiv : S.DivIs w (divL3 a2 a1 a0 l)) :
    sumL3 a2 a1 a0 l = 0 := by
  obtain ⟨h, hh, hd⟩ := exists_h3 (S := S) hn3 ha2 hpE hB l
  have hq := divIs_mul' hw (inv_ne_zero hh) hdiv (divIs_inv hd) (F := δ3 a2 a1 a0 (sumL3 a2 a1 a0 l))
    (by funext z; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring)
  by_contra hs
  rcases hR : sumL3 a2 a1 a0 l with _ | ⟨α₀, β₀, h₀⟩
  · exact hs hR
  rw [hR] at hq
  have hd2 : S.p.natDegree = 2 := by rw [hpE]; compute_degree!
  refine S.no_simple_pole_gen (K := C) (by omega) (by omega) (by rw [hn3, hd2]; norm_num) _
    (mul_ne_zero hw (inv_ne_zero hh)) ((β₀ - hC3 a2 a1) / a2 ^ 2) (α₀ / a2)
    (point_on3 hn3 ha2 hpE α₀ β₀ h₀) (fun α β hv ↦ ?_)
  rw [hq α β hv]
  simp only [δ3, Prod.mk.injEq]

end SuperData

end Differential
