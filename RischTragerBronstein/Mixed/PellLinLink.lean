import RischTragerBronstein.Mixed.PellLin
import RischTragerBronstein.Mixed.PellEvenLink

/-!
# No function with a finite divisor violating the linear relation of a certificate

**`Differential.SuperData.no_div_multi_lin`**: on `y² = A(x)`, `deg A ≤ 2g + 1`, with a
certificate `PellManin.CertL A g (cⱼ)ⱼ a` for the row `a_k = ∑ⱼ νⱼ cⱼᵏ`, no `f ≠ 0` has order
`nⱼ` at `Pⱼ = (cⱼ, βⱼ)`, `−nⱼ` at `ιPⱼ` and `0` at the other finite points when

  `∑ⱼ νⱼ nⱼ βⱼ ∏_{i≠j} (cⱼ − cᵢ) ≠ 0`,

whatever its orders at infinity (`pell_of_div`, `pell_multi_lin`). `no_div_multi_gen` is the
case of `ν` supported at one point `j₀` with `n_{j₀} > 0`.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

open Sup PellManin

variable {C L K : Type*} [Field C] [PerfectField C] [CharZero C] [Differential C] [Field L]
  [Algebra C L]
variable [Field K] [CharZero K] [Differential K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

open Classical in
/-- **No function with finite divisor `∑ⱼ nⱼ (Pⱼ − ιPⱼ)` when the multiplicities violate the
linear relation of a certificate**, whatever its orders at infinity. -/
theorem no_div_multi_lin (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree ≤ 2 * g + 1) {r : ℕ} (c : Fin r → C)
    (β : Fin r → K) (hc : Function.Injective c)
    (hβ : ∀ j, β j ≠ 0 ∧ β j ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K (c j)))
    (n : Fin r → ℕ) (a : ℕ → C) (ν : Fin r → C)
    (hcert : PellManin.CertL S.p g (List.ofFn c) a)
    (ha : ∀ k < g + r, a k = ∑ j, ν j * c j ^ k)
    (hW : ∑ j, algebraMap C K (ν j) * ((n j : K) * β j *
      ∏ i ∈ Finset.univ.erase j, (algebraMap C K (c j) - algebraMap C K (c i))) ≠ 0)
    (f : IntermediateField.adjoin (IntermediateField.adjoin C {S.x}) {S.y}) (hf : f ≠ 0)
    (hdiv : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K f α β' = ∑ j, (n j : ℤ) * (if (α, β') = (algebraMap C K (c j), β j) then 1
          else if (α, β') = (algebraMap C K (c j), -β j) then -1 else 0)) : False := by
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp at hW
    · exact h
  have hneg : ∀ b : K, b ≠ 0 → b ≠ -b := fun b hb h ↦ hb (by
    have h2 : (2 : K) * b = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hX : ∀ j, S.polyX (X - Polynomial.C (c j)) ≠ 0 := fun j ↦
    S.polyX_ne_zero (X_sub_C_ne_zero (c j))
  set U := f * ∏ j, S.polyX (X - Polynomial.C (c j)) ^ n j with hU
  have hP0 : ∏ j, S.polyX (X - Polynomial.C (c j)) ^ n j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hX j)
  have hU0 : U ≠ 0 := mul_ne_zero hf hP0
  have hord : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K U α β' =
        ((∑ j, if (α, β') = (algebraMap C K (c j), β j) then 2 * n j else 0 : ℕ) : ℤ) := by
    intro α β' hv
    rw [hU, S.ordAt_mul hv hf hP0, S.ordAt_prod hv _ _ (fun j _ ↦ pow_ne_zero _ (hX j)),
      hdiv α β' hv, ← Finset.sum_add_distrib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [S.ordAt_pow hv, S.ordAt_X_sub (c j) α β' hv, hn2]
    by_cases h1 : α = algebraMap C K (c j)
    · subst h1
      have hsq : β' ^ 2 = β j ^ 2 := by rw [(hβ j).2, ← hn2]; exact hv
      have hb0 : β' ≠ 0 := fun h0 ↦ (hβ j).1 (by
        rw [h0, zero_pow two_ne_zero] at hsq
        exact pow_eq_zero_iff two_ne_zero |>.mp hsq.symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · simp [hb0]
        ring
      · have h3 : -β j ≠ β j := fun h ↦ hneg (β j) (hβ j).1 h.symm
        simp [h3, (hβ j).1]
    · have h2 : ∀ b : K, (α, β') ≠ (algebraMap C K (c j), b) := fun b h ↦ h1 (congrArg Prod.fst h)
      simp [h1, h2]
  obtain ⟨p, q, κ, hκ, hpell, hpts⟩ := S.pell_of_div (K := K) hn2
    (fun j ↦ algebraMap C K (c j)) β (fun i j hij ↦ hc ((algebraMap C K).injective hij)) hβ n
    U hU0 hord
  exact hW (PellManin.pell_multi_lin hK S.p (p.map (algebraMap C K)) (q.map (algebraMap C K))
    g κ hr c β n hκ hg hc hpell (fun j hj ↦ (hpts j hj).1) (fun j hj ↦ (hpts j hj).2) a ν hcert ha)

end SuperData

end Differential
