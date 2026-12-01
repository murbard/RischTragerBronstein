import RischTragerBronstein.Mixed.PellGlueC
import RischTragerBronstein.Algebraic.SuperAbelCore

/-!
# No function with divisor `n₁ (P₁ − ιP₁) + n₂ (P₂ − ιP₂)`, from the algebraic Manin certificate

**`Differential.SuperData.no_div_two`**: under the hypotheses of `no_principal_two_code`, no
`f ≠ 0` on `y² = A(x)` has order `n₁` at `P₁ = (c₁, β₁)`, `−n₁` at `ιP₁ = (c₁, −β₁)`, `n₂` at
`P₂`, `−n₂` at `ιP₂` and `0` at the other finite points, for `n₁ > 0`, `n₂ ≥ 0`: the function
`f · (x − c₁)^{n₁} (x − c₂)^{n₂}` would have divisor `2n₁(P₁) + 2n₂(P₂) − 2(n₁ + n₂)∞`
(`ordAt_X_sub`, `ordAt_mul`, `ordAt_pow`). This is the form of the hypothesis of `kxe_norel`
for one pole in the class and `μ ≥ 0`, with `n₁ = N m_q`, `P₂ = (0, β₀)`, `n₂ = μ`; for `μ < 0`
take `P₂ = (0, −β₀)`. The case `n₂ = 0` is the non-torsion of the class of `P₁ − ιP₁`.
-/

open Polynomial

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [PerfectField C] [CharZero C] [Differential C] [Field L]
  [Algebra C L]
variable [Field K] [CharZero K] [Differential K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

open Classical in
theorem no_div_two (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree = 2 * g + 1)
    (hcop : Nat.Coprime S.n S.p.natDegree) (c₁ c₂ ν₁ : C) (β₁ β₂ : K) (hc : c₁ ≠ c₂)
    (hc₁ : c₁′ = 0) (hc₂ : c₂′ = 0)
    (hβ₁ : β₁ ≠ 0 ∧ β₁ ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K c₁))
    (hβ₂ : β₂ ≠ 0 ∧ β₂ ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K c₂))
    (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hν : ν₁ ≠ 0) (w : List C)
    (h0 : ∀ k < g + 2, PellManin.phiW w (2 * S.p * X ^ k) = 0)
    (hQ : ∀ k < g + 1, PellManin.phiW w ((X - Polynomial.C c₁) * (X - Polynomial.C c₂) *
      (2 * S.p * derivative (X ^ k) - X ^ k * derivative S.p)) = 0)
    (hS : ∀ k < g + 2, PellManin.phiW w (X ^ k * PellManin.dC S.p) = ν₁ * c₁ ^ k)
    (f : IntermediateField.adjoin (IntermediateField.adjoin C {S.x}) {S.y}) (hf : f ≠ 0)
    (hdiv : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K f α β' =
        (n₁ : ℤ) * (if (α, β') = (algebraMap C K c₁, β₁) then 1
          else if (α, β') = (algebraMap C K c₁, -β₁) then -1 else 0) +
        (n₂ : ℤ) * (if (α, β') = (algebraMap C K c₂, β₂) then 1
          else if (α, β') = (algebraMap C K c₂, -β₂) then -1 else 0)) : False := by
  have hcK : algebraMap C K c₁ ≠ algebraMap C K c₂ := fun h ↦ hc ((algebraMap C K).injective h)
  have hneg : ∀ b : K, b ≠ 0 → b ≠ -b := fun b hb h ↦ hb (by
    have h2 : (2 : K) * b = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
  set mult : K × K → ℕ := fun Q ↦ if Q = (algebraMap C K c₁, β₁) then 2 * n₁
    else if Q = (algebraMap C K c₂, β₂) then 2 * n₂ else 0 with hmult
  have hm₁ : mult (algebraMap C K c₁, β₁) = 2 * n₁ := by simp [hmult]
  have hm₂ : mult (algebraMap C K c₂, β₂) = 2 * n₂ := by
    have : (algebraMap C K c₂, β₂) ≠ (algebraMap C K c₁, β₁) := fun h ↦ hcK (congrArg Prod.fst h).symm
    simp [hmult, this]
  refine S.no_principal_two_code (K := K) hK hn2 g hg hcop c₁ c₂ ν₁ β₁ β₂ hc hc₁ hc₂ hβ₁ hβ₂ n₁ n₂
    hn₁ hν w h0 hQ hS mult hm₁ hm₂ ?_
  have hmem : ∀ Q : K × K, Q ∈ Finset.univ.image (fun j : Fin 2 ↦
      ((![algebraMap C K c₁, algebraMap C K c₂] : Fin 2 → K) j, (![β₁, β₂] : Fin 2 → K) j)) ↔
      Q = (algebraMap C K c₁, β₁) ∨ Q = (algebraMap C K c₂, β₂) := by
    intro Q
    constructor
    · intro hQ'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ'
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  have hX₁ : S.polyX (X - Polynomial.C c₁) ≠ 0 := S.polyX_ne_zero (X_sub_C_ne_zero c₁)
  have hX₂ : S.polyX (X - Polynomial.C c₂) ≠ 0 := S.polyX_ne_zero (X_sub_C_ne_zero c₂)
  set U := f * S.polyX (X - Polynomial.C c₁) ^ n₁ * S.polyX (X - Polynomial.C c₂) ^ n₂ with hU
  have hU0 : U ≠ 0 := mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hX₁)) (pow_ne_zero _ hX₂)
  have hord : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K U α β' = ((if (α, β') ∈ Finset.univ.image (fun j : Fin 2 ↦
        ((![algebraMap C K c₁, algebraMap C K c₂] : Fin 2 → K) j, (![β₁, β₂] : Fin 2 → K) j)) then mult (α, β')
        else 0 : ℕ) : ℤ) := by
    intro α β' hv
    rw [hU, S.ordAt_mul hv (mul_ne_zero hf (pow_ne_zero _ hX₁)) (pow_ne_zero _ hX₂),
      S.ordAt_mul hv hf (pow_ne_zero _ hX₁), S.ordAt_pow hv, S.ordAt_pow hv,
      S.ordAt_X_sub c₁ α β' hv, S.ordAt_X_sub c₂ α β' hv, hdiv α β' hv]
    simp only [hmem, hmult, hn2]
    by_cases h1 : α = algebraMap C K c₁
    · subst h1
      have hsq : β' ^ 2 = β₁ ^ 2 := by rw [hβ₁.2, ← hn2]; exact hv
      have hb0 : β' ≠ 0 := fun h0 ↦ hβ₁.1 (by
        rw [h0, zero_pow two_ne_zero] at hsq
        exact pow_eq_zero_iff two_ne_zero |>.mp hsq.symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · simp [hcK, hb0]
        ring
      · have h3 : -β₁ ≠ β₁ := fun h ↦ hneg β₁ hβ₁.1 h.symm
        simp [hcK, h3, hβ₁.1]
    · by_cases h2 : α = algebraMap C K c₂
      · subst h2
        have hsq : β' ^ 2 = β₂ ^ 2 := by rw [hβ₂.2, ← hn2]; exact hv
        have hb0 : β' ≠ 0 := fun h0 ↦ hβ₂.1 (by
          rw [h0, zero_pow two_ne_zero] at hsq
          exact pow_eq_zero_iff two_ne_zero |>.mp hsq.symm)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · simp [h1, hb0]
          ring
        · have h3 : -β₂ ≠ β₂ := fun h ↦ hneg β₂ hβ₂.1 h.symm
          simp [h1, h3, hβ₂.1]
      · simp [h1, h2]
  refine ⟨U, hU0, fun α β' hv ↦ ?_, fun Q hv ↦ ?_⟩
  · rw [hord α β' hv]
    exact Int.natCast_nonneg _
  · rw [hord Q.1 Q.2 hv]
    simp

end SuperData

end Differential
