import RischTragerBronstein.Mixed.PellDegree

/-!
# The algebraic step of the Manin certificate

A linear functional `φ` on `K[X]` that kills the `δS₂`-terms and the `Q₁`-terms of the identity

  (L)  `2A·δS₂ − S₂·δA = T·(2A·Q₁′ − Q₁·A′)`

and reads the `S₂`-terms as `ν₁ S₂(c₁) + ν₂ S₂(c₂)` gives `ν₁ S₂(c₁) + ν₂ S₂(c₂) = 0`
(**`alg_cert_sound`**; the conditions on `φ` are finitely many equalities, on the monomials of
degree `≤ g + 1` and `≤ g`). With the values of `S₂` (**`pell_two_alg`**): for Pell data at two
points, `ν₁ n₁ β₁ (c₁ − c₂) + ν₂ n₂ β₂ (c₂ − c₁) = 0`. With `ν₂ = 0 ≠ ν₁` this is `n₁ = 0`: no
relation with both multiplicities positive (**`pell_two_none`**). This is the step `alg` of the
certificate of `agents/a53/PLAN.md`; the step `diff` is not formalised.
-/

open Polynomial Differential

set_option linter.unusedSectionVars false

namespace PellManin

variable {K : Type*} [Field K] [CharZero K] [Differential K]

lemma lin_sum (ψ : K[X] →ₗ[K] K) (P : K[X]) (n : ℕ) (h : P.natDegree < n) :
    ψ P = ∑ k ∈ Finset.range n, P.coeff k * ψ (X ^ k) := by
  conv_lhs => rw [P.as_sum_range' n h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_X_eq_monomial, map_smul, smul_eq_mul]

/-- **Soundness of the algebraic step.** -/
theorem alg_cert_sound (A T : K[X]) (g : ℕ) (c₁ c₂ ν₁ ν₂ : K) (φ : K[X] →ₗ[K] K)
    (h0 : ∀ k < g + 2, φ (2 * A * X ^ k) = 0)
    (hQ : ∀ k < g + 1, φ (T * (2 * A * derivative (X ^ k) - X ^ k * derivative A)) = 0)
    (hS : ∀ k < g + 2, φ (X ^ k * dC A) = ν₁ * c₁ ^ k + ν₂ * c₂ ^ k)
    (S Q : K[X]) (hSd : S.natDegree ≤ g + 1) (hQd : Q.natDegree ≤ g)
    (hL : 2 * A * dC S - S * dC A = T * (2 * A * derivative Q - Q * derivative A)) :
    ν₁ * S.eval c₁ + ν₂ * S.eval c₂ = 0 := by
  have e1 : φ (2 * A * dC S) = 0 := by
    have := lin_sum (φ ∘ₗ LinearMap.mulLeft K (2 * A)) (dC S) (g + 2)
      (lt_of_le_of_lt (natDegree_dC_le S) (by omega))
    change φ (2 * A * dC S) = _ at this
    rw [this]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    change (dC S).coeff k * φ (2 * A * X ^ k) = 0
    rw [h0 k (Finset.mem_range.mp hk), mul_zero]
  have e2 : φ (S * dC A) = ν₁ * S.eval c₁ + ν₂ * S.eval c₂ := by
    have := lin_sum (φ ∘ₗ LinearMap.mulRight K (dC A)) S (g + 2) (by omega)
    change φ (S * dC A) = _ at this
    rw [this, eval_eq_sum_range' (show S.natDegree < g + 2 by omega),
      eval_eq_sum_range' (show S.natDegree < g + 2 by omega), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    change S.coeff k * φ (X ^ k * dC A) = _
    rw [hS k (Finset.mem_range.mp hk)]
    ring
  have e3 : φ (T * (2 * A * derivative Q - Q * derivative A)) = 0 := by
    have := lin_sum (φ ∘ₗ LinearMap.mulLeft K T ∘ₗ
      (LinearMap.mulLeft K (2 * A) ∘ₗ derivative - LinearMap.mulRight K (derivative A))) Q
      (g + 1) (by omega)
    change φ (T * (2 * A * derivative Q - Q * derivative A)) = _ at this
    rw [this]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    change Q.coeff k * φ (T * (2 * A * derivative (X ^ k) - X ^ k * derivative A)) = 0
    rw [hQ k (Finset.mem_range.mp hk), mul_zero]
  have h := congrArg φ hL
  rw [map_sub, e1, e2, e3] at h
  linear_combination -h

/-- **The algebraic step for Pell data at two points.** -/
theorem pell_two_alg (A p q : K[X]) (g : ℕ) (κ c₁ c₂ β₁ β₂ ν₁ ν₂ : K) (n₁ n₂ : ℕ)
    (φ : K[X] →ₗ[K] K) (hκ : κ ≠ 0) (hn₂ : 0 < n₂)
    (hA : A.natDegree = 2 * g + 1) (hpd : p.natDegree ≤ n₁ + n₂)
    (hqd : q.natDegree + g + 1 ≤ n₁ + n₂) (hc₁ : c₁′ = 0) (hc₂ : c₂′ = 0)
    (hK : p * p - A * (q * q) = C κ * ((X - C c₁) ^ (2 * n₁) * (X - C c₂) ^ (2 * n₂)))
    (hq₁ : q.eval c₁ ≠ 0) (hq₂ : q.eval c₂ ≠ 0)
    (hp₁ : p.eval c₁ + q.eval c₁ * β₁ = 0) (hp₂ : p.eval c₂ + q.eval c₂ * β₂ = 0)
    (h0 : ∀ k < g + 2, φ (2 * A * X ^ k) = 0)
    (hQ : ∀ k < g + 1, φ ((X - C c₁) * (X - C c₂) *
      (2 * A * derivative (X ^ k) - X ^ k * derivative A)) = 0)
    (hS : ∀ k < g + 2, φ (X ^ k * dC A) = ν₁ * c₁ ^ k + ν₂ * c₂ ^ k) :
    ν₁ * (2 * n₁ * β₁ * (c₁ - c₂)) + ν₂ * (2 * n₂ * β₂ * (c₂ - c₁)) = 0 := by
  obtain ⟨S₂, Q₁, hSd, hQd, hL, hv₁, hv₂⟩ := pell_two_deg A p q g κ c₁ c₂ β₁ β₂ n₁ n₂ hκ hA hpd
    hqd hc₁ hc₂ hK hq₁ (fun _ ↦ hq₂) hp₁ (fun _ ↦ hp₂)
  have := alg_cert_sound A _ g c₁ c₂ ν₁ ν₂ φ h0 hQ hS S₂ Q₁ hSd hQd hL
  rw [hv₁, hv₂ hn₂] at this
  exact this

/-- **No Pell data with a positive multiplicity at the first point** (`n₂ = 0` allowed), when the
algebraic step reads only the first point (`ν₂ = 0`, `ν₁ ≠ 0`). -/
theorem pell_two_none (A p q : K[X]) (g : ℕ) (κ c₁ c₂ β₁ β₂ ν₁ : K) (n₁ n₂ : ℕ)
    (φ : K[X] →ₗ[K] K) (hκ : κ ≠ 0) (hν : ν₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hc : c₁ ≠ c₂)
    (hA : A.natDegree = 2 * g + 1) (hpd : p.natDegree ≤ n₁ + n₂)
    (hqd : q.natDegree + g + 1 ≤ n₁ + n₂) (hc₁ : c₁′ = 0) (hc₂ : c₂′ = 0)
    (hK : p * p - A * (q * q) = C κ * ((X - C c₁) ^ (2 * n₁) * (X - C c₂) ^ (2 * n₂)))
    (hq₁ : q.eval c₁ ≠ 0) (hq₂ : 0 < n₂ → q.eval c₂ ≠ 0)
    (hp₁ : p.eval c₁ + q.eval c₁ * β₁ = 0)
    (hp₂ : 0 < n₂ → p.eval c₂ + q.eval c₂ * β₂ = 0)
    (h0 : ∀ k < g + 2, φ (2 * A * X ^ k) = 0)
    (hQ : ∀ k < g + 1, φ ((X - C c₁) * (X - C c₂) *
      (2 * A * derivative (X ^ k) - X ^ k * derivative A)) = 0)
    (hS : ∀ k < g + 2, φ (X ^ k * dC A) = ν₁ * c₁ ^ k) : n₁ = 0 := by
  obtain ⟨S₂, Q₁, hSd, hQd, hL, hv₁, -⟩ := pell_two_deg A p q g κ c₁ c₂ β₁ β₂ n₁ n₂ hκ hA hpd
    hqd hc₁ hc₂ hK hq₁ hq₂ hp₁ hp₂
  have h := alg_cert_sound A _ g c₁ c₂ ν₁ 0 φ h0 hQ
    (fun k hk ↦ by rw [hS k hk, zero_mul, add_zero]) S₂ Q₁ hSd hQd hL
  rw [hv₁, zero_mul, add_zero] at h
  have h2 : (n₁ : K) = 0 := by
    have h3 : ν₁ * (2 * β₁ * (c₁ - c₂)) ≠ 0 :=
      mul_ne_zero hν (mul_ne_zero (mul_ne_zero two_ne_zero hβ₁) (sub_ne_zero.mpr hc))
    exact (mul_eq_zero.mp (by linear_combination h : ν₁ * (2 * β₁ * (c₁ - c₂)) * (n₁ : K) = 0)
      ).resolve_left h3
  exact_mod_cast h2

end PellManin
