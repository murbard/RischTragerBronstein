import RischTragerBronstein.Algebraic.SuperPrincipalSem
import RischTragerBronstein.Mixed.PellBridge

/-!
# A principal divisor on `y² = A(x)` gives a Pell equation

**`Differential.SuperData.pell_of_principal`**: on a curve `y² = A(x)` over `C`, `deg A = 2g + 1`,
if the divisor `∑ 2 nⱼ (Pⱼ) − (2 ∑ nⱼ) ∞` (`Pⱼ = (cⱼ, βⱼ)` over an algebraically closed `K ⊇ C`,
`βⱼ ≠ 0`, distinct abscissae) is principal (`IsPrincipalS`), there are `p, q ∈ C[x]` with
`deg p ≤ ∑ nⱼ`, `q = 0` or `deg q + g + 1 ≤ ∑ nⱼ`,
`p² − A q² = κ ∏ (x − cⱼ)^{2 nⱼ}` over `K`, `κ ≠ 0`, and `q(cⱼ) ≠ 0`, `p(cⱼ) + q(cⱼ) βⱼ = 0`
wherever `nⱼ > 0`. (`principal_cert`, then `PellManin.pell_of_vanish`.)
-/

open Polynomial

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [PerfectField C] [Field L] [Algebra C L]
variable [Field K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

open Classical in
theorem pell_of_principal (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree = 2 * g + 1)
    (hcop : Nat.Coprime S.n S.p.natDegree) {r : ℕ} (c β : Fin r → K)
    (hc : Function.Injective c)
    (hβ : ∀ j, β j ≠ 0 ∧ β j ^ 2 = (S.p.map (algebraMap C K)).eval (c j)) (n : Fin r → ℕ)
    (mult : K × K → ℕ) (hmult : ∀ j, mult (c j, β j) = 2 * n j)
    (h : S.IsPrincipalS K (fun Q ↦ if Q ∈ Finset.univ.image (fun j ↦ (c j, β j)) then mult Q
      else 0) 1) :
    ∃ (p q : C[X]) (κ : K), κ ≠ 0 ∧ p.natDegree ≤ ∑ j, n j ∧
      (q = 0 ∨ q.natDegree + g + 1 ≤ ∑ j, n j) ∧
      (p.map (algebraMap C K)) ^ 2 - S.p.map (algebraMap C K) * (q.map (algebraMap C K)) ^ 2 =
        Polynomial.C κ * ∏ j, (X - Polynomial.C (c j)) ^ (2 * n j) ∧
      ∀ j, 0 < n j → (q.map (algebraMap C K)).eval (c j) ≠ 0 ∧
        (p.map (algebraMap C K)).eval (c j) + (q.map (algebraMap C K)).eval (c j) * β j = 0 := by
  set φ := algebraMap C K with hφ
  set T : Finset (K × K) := Finset.univ.image (fun j ↦ (c j, β j)) with hTdef
  have hinj : Function.Injective (fun j : Fin r ↦ (c j, β j)) := fun i j hij ↦
    hc (congrArg Prod.fst hij)
  have hT : ∀ Q ∈ T, Q.2 ≠ 0 ∧ Q.2 ^ S.n = (S.p.map φ).eval Q.1 := by
    intro Q hQ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨(hβ j).1, by rw [hn2]; exact (hβ j).2⟩
  obtain ⟨W, hW0, hwt, hvan⟩ := S.principal_cert (K := K) hcop T mult hT h
  have hsum : ∑ Q ∈ T, mult Q = 2 * ∑ j, n j := by
    rw [hTdef, Finset.sum_image fun i _ j _ hij ↦ hinj hij, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hmult j
  have hW2 : ∀ i, 2 ≤ i → W.coeff i = 0 := by
    intro i hi
    by_contra h0
    have := (hwt i _ (leadingCoeff_ne_zero.mpr h0)).1
    omega
  set p := W.coeff 0 with hp
  set q := W.coeff 1 with hq
  have hWmap : W.map (mapRingHom φ) = PellManin.wOf (p.map φ) (q.map φ) := by
    ext1 i
    rw [coeff_map, PellManin.wOf, coeff_add, coeff_C, coeff_C_mul, coeff_X]
    rcases i with _ | _ | i
    · simp [hp]
    · simp [hq]
    · rw [hW2 (i + 2) (by omega)]
      simp
  have hpdeg : p.natDegree ≤ ∑ j, n j := by
    by_contra hlt
    have h0 : p ≠ 0 := fun h0 ↦ hlt (by rw [h0, natDegree_zero]; exact Nat.zero_le _)
    have := (hwt 0 _ (leadingCoeff_ne_zero.mpr h0)).2
    rw [hsum, hn2] at this
    change 2 * p.natDegree + _ ≤ _ at this
    omega
  have hqdeg : q = 0 ∨ q.natDegree + g + 1 ≤ ∑ j, n j := by
    by_cases h0 : q = 0
    · exact Or.inl h0
    · right
      have := (hwt 1 _ (leadingCoeff_ne_zero.mpr h0)).2
      rw [hsum, hn2, hg] at this
      change 2 * q.natDegree + _ ≤ _ at this
      omega
  have hWne : p.map φ ≠ 0 ∨ q.map φ ≠ 0 := by
    by_contra hboth
    push_neg at hboth
    apply hW0
    have h1 : p = 0 := (Polynomial.map_eq_zero φ).mp hboth.1
    have h2 : q = 0 := (Polynomial.map_eq_zero φ).mp hboth.2
    ext1 i
    rcases i with _ | _ | i
    · rw [coeff_zero]; exact h1
    · rw [coeff_zero]; exact h2
    · rw [hW2 (i + 2) (by omega), coeff_zero]
  obtain ⟨κ, hκ, hpell, hpts⟩ := PellManin.pell_of_vanish (S.p.map φ) (p.map φ) (q.map φ) g
    (by rw [natDegree_map]; exact hg) c β hc n (by rw [natDegree_map]; exact hpdeg)
    (by
      rcases hqdeg with h0 | h1
      · exact Or.inl (by rw [h0, Polynomial.map_zero])
      · exact Or.inr (by rw [natDegree_map]; exact h1)) hWne
    (fun j ↦ by
      have := hvan (c j, β j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      rw [hn2, hWmap, hmult j] at this
      exact this)
  exact ⟨p, q, κ, hκ, hpdeg, hqdeg, hpell, hpts⟩

end SuperData

end Differential
