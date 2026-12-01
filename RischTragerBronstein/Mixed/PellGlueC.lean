import RischTragerBronstein.Mixed.PellGlue

/-!
# The algebraic Manin certificate, checked over the base field

**`Differential.SuperData.no_principal_two_code`**: `no_principal_two` with the functional of a
weight list `w` over `C` and the abscissae `c₁, c₂ ∈ C`: the conditions are finitely many
equalities between elements of `C` (`g + 2`, `g + 1` and `g + 2` of them), a Boolean check when
`C` is a computable field.
-/

open Polynomial Differential

namespace PellManin

variable {C K : Type*} [Field C] [Field K] [Algebra C K]

lemma phiW_map (w : List C) (P : C[X]) :
    phiW (w.map (algebraMap C K)) (P.map (algebraMap C K)) = algebraMap C K (phiW w P) := by
  rw [phiW_apply, phiW_apply, map_sum, List.length_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_map, map_mul]
  congr 1
  conv_lhs => rw [← map_zero (algebraMap C K)]
  exact List.getD_map w 0 (algebraMap C K)

lemma dC_map [CharZero C] [CharZero K] [Differential C] [Differential K]
    (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′) (P : C[X]) :
    dC (P.map (algebraMap C K)) = (dC P).map (algebraMap C K) := by
  ext k
  rw [coeff_dC, coeff_map, coeff_map, coeff_dC, hK]

end PellManin

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [PerfectField C] [CharZero C] [Differential C] [Field L]
  [Algebra C L]
variable [Field K] [CharZero K] [Differential K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

open Classical in
/-- **No principal divisor `2n₁(P₁) + 2n₂(P₂) − 2(n₁+n₂)∞`, `n₁, n₂ > 0`**, from a weight list
over `C` passing finitely many equalities in `C`. -/
theorem no_principal_two_code (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree = 2 * g + 1)
    (hcop : Nat.Coprime S.n S.p.natDegree) (c₁ c₂ ν₁ : C) (β₁ β₂ : K) (hc : c₁ ≠ c₂)
    (hc₁ : c₁′ = 0) (hc₂ : c₂′ = 0)
    (hβ₁ : β₁ ≠ 0 ∧ β₁ ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K c₁))
    (hβ₂ : β₂ ≠ 0 ∧ β₂ ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K c₂))
    (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν : ν₁ ≠ 0) (w : List C)
    (h0 : ∀ k < g + 2, PellManin.phiW w (2 * S.p * X ^ k) = 0)
    (hQ : ∀ k < g + 1, PellManin.phiW w ((X - Polynomial.C c₁) * (X - Polynomial.C c₂) *
      (2 * S.p * derivative (X ^ k) - X ^ k * derivative S.p)) = 0)
    (hS : ∀ k < g + 2, PellManin.phiW w (X ^ k * PellManin.dC S.p) = ν₁ * c₁ ^ k)
    (mult : K × K → ℕ) (hm₁ : mult (algebraMap C K c₁, β₁) = 2 * n₁)
    (hm₂ : mult (algebraMap C K c₂, β₂) = 2 * n₂) :
    ¬S.IsPrincipalS K (fun Q ↦ if Q ∈ Finset.univ.image (fun j : Fin 2 ↦
      ((![algebraMap C K c₁, algebraMap C K c₂] : Fin 2 → K) j,
        (![β₁, β₂] : Fin 2 → K) j)) then mult Q else 0) 1 := by
  set φ₀ := algebraMap C K with hφ₀
  have hd : ∀ a : C, a′ = 0 → (φ₀ a)′ = 0 := fun a ha ↦ by rw [hK, ha, map_zero]
  refine S.no_principal_two (K := K) hn2 g hg hcop (φ₀ c₁) (φ₀ c₂) β₁ β₂ (φ₀ ν₁)
    (fun h ↦ hc (φ₀.injective h)) (hd c₁ hc₁) (hd c₂ hc₂) hβ₁ hβ₂ n₁ n₂ hn₁ hn₂
    ((map_ne_zero φ₀).mpr hν) (PellManin.phiW (w.map φ₀)) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    (fun k hk ↦ ?_) mult hm₁ hm₂
  · have e : 2 * S.p.map φ₀ * X ^ k = (2 * S.p * X ^ k).map φ₀ := by
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    rw [e, PellManin.phiW_map, h0 k hk, map_zero]
  · have e : (X - Polynomial.C (φ₀ c₁)) * (X - Polynomial.C (φ₀ c₂)) *
        (2 * S.p.map φ₀ * derivative (X ^ k) - X ^ k * derivative (S.p.map φ₀)) =
        ((X - Polynomial.C c₁) * (X - Polynomial.C c₂) *
          (2 * S.p * derivative (X ^ k) - X ^ k * derivative S.p)).map φ₀ := by
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_ofNat, derivative_map, derivative_X_pow, map_natCast,
        Polynomial.map_natCast]
    rw [e, PellManin.phiW_map, hQ k hk, map_zero]
  · have e : X ^ k * PellManin.dC (S.p.map φ₀) = (X ^ k * PellManin.dC S.p).map φ₀ := by
      rw [PellManin.dC_map hK, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    rw [e, PellManin.phiW_map, hS k hk, map_mul, map_pow]

end SuperData

end Differential
