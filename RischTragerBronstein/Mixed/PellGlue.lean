import RischTragerBronstein.Mixed.PellPrincipal
import RischTragerBronstein.Mixed.PellCert

/-!
# No principal divisor at two points, from an algebraic Manin certificate

**`Differential.SuperData.no_principal_two`**: on `y² = A(x)` over `C`, `deg A = 2g + 1`, let
`P₁ = (c₁, β₁)`, `P₂ = (c₂, β₂)` be points over an algebraically closed differential field
`K ⊇ C` with `c₁ ≠ c₂` constants of the derivation and `β₁, β₂ ≠ 0`. If a linear functional `φ`
on `K[X]` satisfies the conditions of `PellManin.alg_cert_sound` with `ν₂ = 0 ≠ ν₁`, then
`2n₁(P₁) + 2n₂(P₂) − 2(n₁ + n₂)∞` is not principal for `n₁ > 0`, `n₂ ≥ 0`.

The chain: `pell_of_principal` (a Pell equation from the principal divisor), `pell_two_deg`
(the linear identity with its degree bounds), `pell_two_none` (the algebraic step).
`PellManin.phiW`: the functional of a weight list, for which the conditions are finitely many
equalities between elements of `K`.
-/

open Polynomial

namespace PellManin

variable {K : Type*} [Field K]

/-- The functional `P ↦ ∑ᵢ wᵢ Pᵢ` of a weight list. -/
noncomputable def phiW (w : List K) : K[X] →ₗ[K] K :=
  ∑ i ∈ Finset.range w.length, w.getD i 0 • lcoeff K i

lemma phiW_apply (w : List K) (P : K[X]) :
    phiW w P = ∑ i ∈ Finset.range w.length, w.getD i 0 * P.coeff i := by
  simp [phiW, lcoeff_apply]

end PellManin

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [PerfectField C] [Field L] [Algebra C L]
variable [Field K] [CharZero K] [Differential K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

open Classical in
/-- **No principal divisor `2n₁(P₁) + 2n₂(P₂) − 2(n₁+n₂)∞`, `n₁ > 0`, `n₂ ≥ 0`**, from an algebraic
certificate reading only the first point. -/
theorem no_principal_two (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree = 2 * g + 1)
    (hcop : Nat.Coprime S.n S.p.natDegree) (c₁ c₂ β₁ β₂ ν₁ : K) (hc : c₁ ≠ c₂)
    (hc₁ : c₁′ = 0) (hc₂ : c₂′ = 0)
    (hβ₁ : β₁ ≠ 0 ∧ β₁ ^ 2 = (S.p.map (algebraMap C K)).eval c₁)
    (hβ₂ : β₂ ≠ 0 ∧ β₂ ^ 2 = (S.p.map (algebraMap C K)).eval c₂)
    (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hν : ν₁ ≠ 0) (φ : K[X] →ₗ[K] K)
    (h0 : ∀ k < g + 2, φ (2 * S.p.map (algebraMap C K) * X ^ k) = 0)
    (hQ : ∀ k < g + 1, φ ((X - Polynomial.C c₁) * (X - Polynomial.C c₂) *
      (2 * S.p.map (algebraMap C K) * derivative (X ^ k) -
        X ^ k * derivative (S.p.map (algebraMap C K)))) = 0)
    (hS : ∀ k < g + 2, φ (X ^ k * PellManin.dC (S.p.map (algebraMap C K))) = ν₁ * c₁ ^ k)
    (mult : K × K → ℕ) (hm₁ : mult (c₁, β₁) = 2 * n₁) (hm₂ : mult (c₂, β₂) = 2 * n₂) :
    ¬S.IsPrincipalS K (fun Q ↦ if Q ∈ Finset.univ.image (fun j : Fin 2 ↦
      ((![c₁, c₂] : Fin 2 → K) j, (![β₁, β₂] : Fin 2 → K) j)) then mult Q else 0) 1 := by
  intro h
  have hinj : Function.Injective (![c₁, c₂] : Fin 2 → K) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hc
    · exact absurd hij.symm hc
    · rfl
  obtain ⟨p, q, κ, hκ, hpd, hqd, hpell, hpts⟩ := S.pell_of_principal (K := K) hn2 g hg hcop
    ![c₁, c₂] ![β₁, β₂] hinj
    (fun j ↦ by fin_cases j <;> [exact hβ₁; exact hβ₂]) ![n₁, n₂] mult
    (fun j ↦ by fin_cases j <;> [exact hm₁; exact hm₂]) h
  rw [Fin.sum_univ_two] at hpd hqd
  rw [Fin.prod_univ_two] at hpell
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hpd hqd hpell
  obtain ⟨hq₁, hp₁⟩ := hpts 0 hn₁
  have h₂ := hpts 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq₁ hp₁ h₂
  set φ₀ := algebraMap C K
  have hq0 : q ≠ 0 := fun h0 ↦ hq₁ (by rw [h0, Polynomial.map_zero, eval_zero])
  have hqd' : (q.map φ₀).natDegree + g + 1 ≤ n₁ + n₂ := by
    rw [natDegree_map]
    exact hqd.resolve_left hq0
  have hK : p.map φ₀ * p.map φ₀ - S.p.map φ₀ * (q.map φ₀ * q.map φ₀) =
      Polynomial.C κ * ((X - Polynomial.C c₁) ^ (2 * n₁) * (X - Polynomial.C c₂) ^ (2 * n₂)) := by
    rw [← hpell]
    ring
  have := PellManin.pell_two_none (S.p.map φ₀) (p.map φ₀) (q.map φ₀) g κ c₁ c₂ β₁ β₂ ν₁ n₁ n₂ φ hκ
    hν hβ₁.1 hc (by rw [natDegree_map]; exact hg) (by rw [natDegree_map]; exact hpd) hqd' hc₁ hc₂
    hK hq₁ (fun h ↦ (h₂ h).1) hp₁ (fun h ↦ (h₂ h).2) h0 hQ hS
  omega

end SuperData

end Differential
