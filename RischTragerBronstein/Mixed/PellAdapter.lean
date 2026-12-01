import RischTragerBronstein.Mixed.PellLink
import RischTragerBronstein.Mixed.KXNoRel

/-!
# The algebraic Manin certificate as the hypothesis of `kxe_norel`

`PellManin.Cert P g c₁`: the certificate of `no_div_two` for the curve `y² = P(x)`, the points above
`x = c₁` and `x = 0`: `c₁′ = 0`, a weight list `w` and `ν₁ ≠ 0` passing the three families of
equalities.

**`Differential.SuperData.hnorel_pell`**: for a class `k₀` with one pole `q₀`, a certificate at
`c_{q₀}` gives the hypothesis `hnorel` of `kxe_norel` in its literal form: no `f ≠ 0` has the
orders `N · Δ_{k₀} + μ · δ₀` (`N > 0`, `μ ∈ ℤ`). For `μ ≥ 0` the second point is `(0, β₀)` with
multiplicity `μ`, for `μ < 0` it is `(0, −β₀)` (`no_div_two`, whose conditions do not see the
ordinates and which allows the multiplicity `0` at the second point). In particular the class is
not torsion (`μ = 0`): no torsion oracle is needed.
-/

open Polynomial IntermediateField Classical Differential

set_option linter.unusedSectionVars false

namespace PellManin

/-- The algebraic Manin certificate for `y² = P`, the points above `c₁` and `0`. -/
def Cert {C : Type*} [Field C] [CharZero C] [Differential C] (P : C[X]) (g : ℕ) (c₁ : C) : Prop :=
  c₁′ = 0 ∧ ∃ (ν₁ : C) (w : List C), ν₁ ≠ 0 ∧
    (∀ k < g + 2, phiW w (2 * P * X ^ k) = 0) ∧
    (∀ k < g + 1, phiW w ((X - Polynomial.C c₁) * (X - Polynomial.C 0) *
      (2 * P * derivative (X ^ k) - X ^ k * derivative P)) = 0) ∧
    (∀ k < g + 2, phiW w (X ^ k * dC P) = ν₁ * c₁ ^ k)

end PellManin

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

theorem hnorel_pell (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree = 2 * g + 1)
    (hcop : Nat.Coprime S.n S.p.natDegree)
    {r nk : ℕ} (c β : Fin r → C) (hc0 : ∀ q, c q ≠ 0)
    (hβ : ∀ q, β q ≠ 0 ∧ β q ^ S.n = S.p.eval (c q)) (m : Fin r → ℕ) (cl : Fin r → Fin nk)
    (β₀ : K) (hβ₀ : β₀ ≠ 0) (hv0 : β₀ ^ S.n = (S.p.map (algebraMap C K)).eval 0)
    (k0 : Fin nk) (q0 : Fin r) (hq0 : cl q0 = k0) (hm0 : m q0 ≠ 0)
    (huniq : ∀ q, cl q = k0 → q = q0) (hcert : PellManin.Cert S.p g (c q0)) :
    ∀ f : C⟮S.x⟯⟮S.y⟯, f ≠ 0 → ∀ N : ℕ, 0 < N → ∀ μ : ℤ,
      ¬ ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
        (S.ordAt K f α β' : ℚ) = N * dK c β m cl k0 (α, β') + μ * dZ β₀ (α, β') := by
  intro f hf N hN μ hord
  obtain ⟨hc', ν₁, w, hν, h0, hQ, hS⟩ := hcert
  have hdK : ∀ Q : K × K, dK c β m cl k0 Q = (m q0 : ℚ) *
      (if Q = (algebraMap C K (c q0), algebraMap C K (β q0)) then 1
        else if Q = (algebraMap C K (c q0), -algebraMap C K (β q0)) then -1 else 0) := by
    intro Q
    rw [dK, Finset.sum_eq_single q0]
    · simp [mK, hq0]
    · intro q _ hq
      have : cl q ≠ k0 := fun h ↦ hq (huniq q h)
      simp [mK, this]
    · simp
  have hne : β₀ ≠ -β₀ := fun h ↦ hβ₀ (by
    have h2 : (2 : K) * β₀ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hβ₁ : algebraMap C K (β q0) ≠ 0 ∧ algebraMap C K (β q0) ^ 2 =
      (S.p.map (algebraMap C K)).eval (algebraMap C K (c q0)) :=
    ⟨(_root_.map_ne_zero _).mpr (hβ q0).1, by
      rw [eval_map, eval₂_at_apply, ← (hβ q0).2, map_pow, hn2]⟩
  have hm0' : 0 < N * m q0 := Nat.mul_pos hN (Nat.pos_of_ne_zero hm0)
  have hz0 : ((0 : C))′ = 0 := by simp
  rcases lt_or_ge μ 0 with hμ | hμ
  · -- `μ < 0`: the second point is `(0, −β₀)`
    obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, μ = -(n₂ : ℤ) := ⟨(-μ).toNat, by omega⟩
    have e : ∀ Q : K × K, (if Q = ((0 : K), -β₀) then (1 : ℚ) else if Q = (0, β₀) then -1 else 0) =
        -dZ β₀ Q := by
      intro Q
      unfold dZ
      by_cases hC : Q = (0, β₀)
      · subst hC; simp [Prod.ext_iff, hne]
      · by_cases hD : Q = (0, -β₀)
        · subst hD; simp [Prod.ext_iff, hne.symm]
        · simp [hC, hD]
    refine S.no_div_two (K := K) hK hn2 g hg hcop (c q0) 0 ν₁ (algebraMap C K (β q0)) (-β₀)
      (hc0 q0) hc' hz0 hβ₁ ⟨neg_ne_zero.mpr hβ₀, by rw [map_zero, neg_sq, ← hv0, hn2]⟩
      (N * m q0) n₂ hm0' hν w h0 hQ hS f hf (fun α β' hv ↦ ?_)
    apply Int.cast_injective (α := ℚ)
    rw [hord α β' hv, hdK, hn₂]
    push_cast
    rw [neg_neg, e]
    ring
  · -- `μ ≥ 0`: the second point is `(0, β₀)`, with multiplicity `μ` (possibly `0`)
    obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, μ = (n₂ : ℤ) := ⟨μ.toNat, by omega⟩
    refine S.no_div_two (K := K) hK hn2 g hg hcop (c q0) 0 ν₁ (algebraMap C K (β q0)) β₀
      (hc0 q0) hc' hz0 hβ₁ ⟨hβ₀, by rw [map_zero, ← hv0, hn2]⟩
      (N * m q0) n₂ hm0' hν w h0 hQ hS f hf (fun α β' hv ↦ ?_)
    apply Int.cast_injective (α := ℚ)
    rw [hord α β' hv, hdK, hn₂]
    push_cast
    unfold dZ
    ring

end SuperData

end Differential
