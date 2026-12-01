import RischTragerBronstein.Mixed.PellLinear

/-!
# The linear identity for two points

`pell_linear` for `E = (X − c₁)^{2n₁} (X − c₂)^{2n₂}`, `T = (X − c₁)(X − c₂)`, `c₁ ≠ c₂` constants
of the derivation: **`pell_two`** gives `S₂`, `Q₁` with the linear identity (L) and the values
`S₂(c₁) = 2n₁β₁(c₁ − c₂)`, `S₂(c₂) = 2n₂β₂(c₂ − c₁)` from `p(cⱼ) + q(cⱼ)βⱼ = 0`, `q(cⱼ) ≠ 0`.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace PellManin

variable {K : Type*} [Field K] [CharZero K] [Differential K]

lemma derivative_pow_mul (c : K) (e : ℕ) :
    derivative ((X - C c) ^ e) * (X - C c) = C (e : K) * (X - C c) ^ e := by
  cases e with
  | zero => simp
  | succ e =>
    rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
      Nat.add_sub_cancel, pow_succ]
    simp only [map_natCast]
    ring

lemma dC_X_sub_C (c : K) (hc : c′ = 0) : dC (X - C c) = 0 := by
  rw [map_sub, dC_X, dC_C, hc, C_0, sub_zero]

lemma isCoprime_X_sub_C_of_eval {q : K[X]} {c : K} (h : q.eval c ≠ 0) :
    IsCoprime (X - C c) q :=
  (irreducible_X_sub_C c).coprime_iff_not_dvd.mpr fun hd ↦ h (dvd_iff_isRoot.mp hd)

/-- **The linear identity for two points** (`n₂ = 0` allowed: then nothing is asked at the second
point). -/
theorem pell_two (A p q : K[X]) (κ c₁ c₂ β₁ β₂ : K) (n₁ n₂ : ℕ) (hκ : κ ≠ 0)
    (hc₁ : c₁′ = 0) (hc₂ : c₂′ = 0)
    (hK : p * p - A * (q * q) = C κ * ((X - C c₁) ^ (2 * n₁) * (X - C c₂) ^ (2 * n₂)))
    (hq₁ : q.eval c₁ ≠ 0) (hq₂ : 0 < n₂ → q.eval c₂ ≠ 0)
    (hp₁ : p.eval c₁ + q.eval c₁ * β₁ = 0)
    (hp₂ : 0 < n₂ → p.eval c₂ + q.eval c₂ * β₂ = 0) :
    ∃ S₂ Q₁ : K[X],
      Wd dX p q A * ((X - C c₁) * (X - C c₂)) = (p * p - A * (q * q)) * S₂ ∧
      Wd dC p q A = (p * p - A * (q * q)) * Q₁ ∧
      2 * A * dC S₂ - S₂ * dC A =
        (X - C c₁) * (X - C c₂) * (2 * A * derivative Q₁ - Q₁ * derivative A) ∧
      S₂.eval c₁ = 2 * n₁ * β₁ * (c₁ - c₂) ∧
      (0 < n₂ → S₂.eval c₂ = 2 * n₂ * β₂ * (c₂ - c₁)) := by
  set f₁ : K[X] := X - C c₁ with hf₁
  set f₂ : K[X] := X - C c₂ with hf₂
  set u : K[X] := C ((2 * n₁ : ℕ) : K) * f₂ + C ((2 * n₂ : ℕ) : K) * f₁ with hu
  have hE0 : f₁ ^ (2 * n₁) * f₂ ^ (2 * n₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero c₁)) (pow_ne_zero _ (X_sub_C_ne_zero c₂))
  have hδ₁ : dC f₁ = 0 := dC_X_sub_C c₁ hc₁
  have hδ₂ : dC f₂ = 0 := dC_X_sub_C c₂ hc₂
  have hδE : dC (f₁ ^ (2 * n₁) * f₂ ^ (2 * n₂)) = 0 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, hδ₁, hδ₂]
    simp
  have hδT : dC (f₁ * f₂) = 0 := by
    rw [Derivation.leibniz, hδ₁, hδ₂]
    simp
  have hE' : derivative (f₁ ^ (2 * n₁) * f₂ ^ (2 * n₂)) * (f₁ * f₂) =
      f₁ ^ (2 * n₁) * f₂ ^ (2 * n₂) * u := by
    have h1 := derivative_pow_mul c₁ (2 * n₁)
    have h2 := derivative_pow_mul c₂ (2 * n₂)
    rw [← hf₁] at h1
    rw [← hf₂] at h2
    rw [derivative_mul, hu]
    linear_combination f₂ ^ (2 * n₂) * f₂ * h1 + f₁ ^ (2 * n₁) * f₁ * h2
  have hcop : IsCoprime (f₁ ^ (2 * n₁) * f₂ ^ (2 * n₂)) q :=
    IsCoprime.mul_left ((isCoprime_X_sub_C_of_eval hq₁).pow_left) (by
      rcases Nat.eq_zero_or_pos n₂ with h | h
      · rw [h, mul_zero, pow_zero]
        exact isCoprime_one_left
      · exact (isCoprime_X_sub_C_of_eval (hq₂ h)).pow_left)
  obtain ⟨S₂, Q₁, hW1, hW2, hL, hV⟩ :=
    pell_linear A p q _ (f₁ * f₂) u κ hκ hK hE0 hδE hδT hE' hcop
  refine ⟨S₂, Q₁, hW1, hW2, hL, ?_, ?_⟩
  · have h := congrArg (eval c₁) hV
    simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, hf₁, hf₂, hu, sub_self, mul_zero,
      zero_mul, add_zero, eval_ofNat] at h
    have hp : p.eval c₁ = -(q.eval c₁ * β₁) := by linear_combination hp₁
    rw [hp] at h
    apply mul_left_cancel₀ hq₁
    rw [h]
    push_cast
    ring
  · intro hn₂
    have hq₂ := hq₂ hn₂
    have hp₂ := hp₂ hn₂
    have h := congrArg (eval c₂) hV
    simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, hf₁, hf₂, hu, sub_self, mul_zero,
      zero_add, eval_ofNat] at h
    have hp : p.eval c₂ = -(q.eval c₂ * β₂) := by linear_combination hp₂
    rw [hp] at h
    apply mul_left_cancel₀ hq₂
    rw [h]
    push_cast
    ring

end PellManin
