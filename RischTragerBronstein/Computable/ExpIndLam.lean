import RischTragerBronstein.Computable.ExpIndZ
import RischTragerBronstein.Computable.RatFuncC

/-!
# Exponents `λ b₁(x)` and `ι b₂(x)` over `K(λ)` have no integer relation

Over the constant field `K(λ)` (`RFC.RatFuncC K`, `λ` the variable) the exponents `λ b₁(x)` and
`ι b₂(x)` (`ι ∈ K` nonzero, `b₁, b₂ ∈ ℚ[x]`, `b₂` not constant) satisfy `ExpIndZ`: a relation
`k ι b₂′ + z λ b₁′ = 0` with `k ≠ 0` would give, at a coefficient where `b₂′` does not vanish,
`k ι β + z α λ = 0` with `β ≠ 0`, and `1, λ` are linearly independent over `K`.

With `K = ℚ(i)`, `ι = i`: the tower `ℚ(i)(λ)(x)(exp(λ b₁))(exp(i b₂))` of `cˣ`, `sin x`, `cos x`
(`λ = log c`) is decided by `Tower.decideExpExp`.
-/

open Polynomial

namespace Tower

open CPoly

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- `toPoly` of a list of rational coefficients multiplied by a constant. -/
lemma toPoly_map_ratCast_mul {R : Type*} [Field R] [CharZero R] (c : R) : ∀ b : CPoly ℚ,
    toPoly (b.map fun q ↦ ((q : ℚ) : R) * c) = C c * (toPoly b).map (algebraMap ℚ R)
  | [] => by simp
  | a :: l => by
    have ih := toPoly_map_ratCast_mul c l
    simp only [List.map_cons, toPoly_cons, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
      eq_ratCast] at ih ⊢
    rw [ih, C_mul]
    ring

/-- **No integer relation between `λ b₁′` and `ι b₂′`.** -/
theorem expIndZ_lam (ι₀ : K) (hι : ι₀ ≠ 0) (b₁ b₂ : CPoly ℚ)
    (hb₂ : derivative (toPoly b₂) ≠ 0) :
    ExpIndZ (b₁.map fun q ↦ ((q : ℚ) : RFC.RatFuncC K) * RFC.tvar)
      (b₂.map fun q ↦ ((q : ℚ) : RFC.RatFuncC K) * algebraMap K (RFC.RatFuncC K) ι₀) := by
  intro k hk z h0
  rw [toPoly_add, toPoly_smul, toPoly_smul, toPoly_deriv, toPoly_deriv, toPoly_map_ratCast_mul,
    toPoly_map_ratCast_mul, derivative_C_mul, derivative_C_mul, derivative_map, derivative_map]
    at h0
  set j := (derivative (toPoly b₂)).natDegree with hj
  have hβ : (derivative (toPoly b₂)).coeff j ≠ 0 := by
    rw [hj]; exact leadingCoeff_ne_zero.mpr hb₂
  set β := (derivative (toPoly b₂)).coeff j with hβdef
  set α := (derivative (toPoly b₁)).coeff j with hαdef
  have hc := congrArg (fun P : (RFC.RatFuncC K)[X] ↦ P.coeff j) h0
  simp only [coeff_add, coeff_C_mul, coeff_map, eq_ratCast, coeff_zero, ← hβdef, ← hαdef] at hc
  -- in `K(λ)`: `k ι β + z λ α = 0`
  have hc' := congrArg (RFC.toRFHom (K := K)) hc
  simp only [map_add, map_mul, map_zero, map_intCast, map_ratCast] at hc'
  have h1 : RFC.toRFHom (algebraMap K (RFC.RatFuncC K) ι₀) = algebraMap K (RatFunc K) ι₀ :=
    RFC.toRF_algebraMap ι₀
  have h2 : RFC.toRFHom (RFC.tvar : RFC.RatFuncC K) = RatFunc.X := RFC.toRF_tvar
  rw [h1, h2] at hc'
  have hpoly : algebraMap K[X] (RatFunc K)
      (C ((k : K) * (ι₀ * (β : K))) + C ((z : K) * (α : K)) * X) = 0 := by
    rw [RatFunc.algebraMap_eq_C] at hc'
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_intCast,
      map_ratCast]
    linear_combination hc'
  have hP := (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp hpoly
  have h00 := congrArg (fun P : K[X] ↦ P.coeff 0) hP
  simp only [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
    coeff_zero] at h00
  have hkK : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hβK : (β : K) ≠ 0 := Rat.cast_ne_zero.mpr hβ
  exact mul_ne_zero hkK (mul_ne_zero hι hβK) h00

end Tower
