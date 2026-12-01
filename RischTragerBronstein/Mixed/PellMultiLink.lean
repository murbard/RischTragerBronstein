import RischTragerBronstein.Mixed.PellDiff
import RischTragerBronstein.Algebraic.SuperAbelCore

/-!
# No function with divisor `∑ⱼ nⱼ (Pⱼ − ιPⱼ)`, from the Manin certificate with `diff` steps

On `y² = A(x)` over `C`, `deg A = 2g + 1`, with points `Pⱼ = (cⱼ, βⱼ)` (`j : Fin r`, distinct
abscissae in `C`, ordinates `βⱼ ≠ 0` in an algebraically closed differential field `K ⊇ C`) and a
certificate `PellManin.CertD A g (cⱼ)ⱼ c_{j₀}`:

* **`no_principal_multi`**: `∑ 2nⱼ(Pⱼ) − 2(∑ nⱼ)∞` is not principal when `n_{j₀} > 0`
  (`pell_of_principal`, `pell_multi_none`);
* **`no_div_multi`**: no `f ≠ 0` has order `nⱼ` at `Pⱼ`, `−nⱼ` at `ιPⱼ` and `0` at the other
  finite points, when `n_{j₀} > 0`.

These generalize `no_principal_two_code`, `no_div_two` to `r` points and to certificates with
`diff` steps.
-/

open Polynomial

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [PerfectField C] [CharZero C] [Differential C] [Field L]
  [Algebra C L]
variable [Field K] [CharZero K] [Differential K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

open Classical in
theorem no_principal_multi (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree = 2 * g + 1)
    (hcop : Nat.Coprime S.n S.p.natDegree) {r : ℕ} (c : Fin r → C) (β : Fin r → K)
    (hc : Function.Injective c)
    (hβ : ∀ j, β j ≠ 0 ∧ β j ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K (c j)))
    (n : Fin r → ℕ) (j₀ : Fin r) (hn : 0 < n j₀)
    (hcert : PellManin.CertD S.p g (List.ofFn c) (c j₀))
    (mult : K × K → ℕ) (hm : ∀ j, mult (algebraMap C K (c j), β j) = 2 * n j) :
    ¬S.IsPrincipalS K (fun Q ↦ if Q ∈ Finset.univ.image (fun j : Fin r ↦
      (algebraMap C K (c j), β j)) then mult Q else 0) 1 := by
  intro h
  set φ₀ := algebraMap C K
  obtain ⟨p, q, κ, hκ, hpd, hqd, hpell, hpts⟩ := S.pell_of_principal (K := K) hn2 g hg hcop
    (fun j ↦ φ₀ (c j)) β (fun i j hij ↦ hc (φ₀.injective hij)) hβ n mult hm h
  have hq0 : q ≠ 0 := fun h0 ↦ (hpts j₀ hn).1 (by rw [h0, Polynomial.map_zero, eval_zero])
  have := PellManin.pell_multi_none hK S.p (p.map φ₀) (q.map φ₀) g κ c β n hκ hg
    (by rw [natDegree_map]; exact hpd) (by rw [natDegree_map]; exact hqd.resolve_left hq0) hc
    (by rw [← hpell]; ring) (fun j hj ↦ (hpts j hj).1) (fun j hj ↦ (hpts j hj).2) j₀ (hβ j₀).1
    hcert
  omega

open Classical in
theorem no_div_multi (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree = 2 * g + 1)
    (hcop : Nat.Coprime S.n S.p.natDegree) {r : ℕ} (c : Fin r → C) (β : Fin r → K)
    (hc : Function.Injective c)
    (hβ : ∀ j, β j ≠ 0 ∧ β j ^ 2 = (S.p.map (algebraMap C K)).eval (algebraMap C K (c j)))
    (n : Fin r → ℕ) (j₀ : Fin r) (hn : 0 < n j₀)
    (hcert : PellManin.CertD S.p g (List.ofFn c) (c j₀))
    (f : IntermediateField.adjoin (IntermediateField.adjoin C {S.x}) {S.y}) (hf : f ≠ 0)
    (hdiv : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K f α β' = ∑ j, (n j : ℤ) * (if (α, β') = (algebraMap C K (c j), β j) then 1
          else if (α, β') = (algebraMap C K (c j), -β j) then -1 else 0)) : False := by
  have hneg : ∀ b : K, b ≠ 0 → b ≠ -b := fun b hb h ↦ hb (by
    have h2 : (2 : K) * b = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
  set mult : K × K → ℕ := fun Q ↦
    ∑ j, if Q = (algebraMap C K (c j), β j) then 2 * n j else 0 with hmult
  have hm : ∀ j, mult (algebraMap C K (c j), β j) = 2 * n j := fun j ↦ by
    rw [hmult]
    simp only
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have : (algebraMap C K (c j), β j) ≠ (algebraMap C K (c i), β i) := fun h ↦
        hij (hc ((algebraMap C K).injective (congrArg Prod.fst h))).symm
      simp [this]
    · simp
  refine S.no_principal_multi (K := K) hK hn2 g hg hcop c β hc hβ n j₀ hn hcert mult hm ?_
  have hmem : ∀ Q : K × K, (if Q ∈ Finset.univ.image (fun j : Fin r ↦
      (algebraMap C K (c j), β j)) then mult Q else 0) = mult Q := by
    intro Q
    split_ifs with hQ
    · rfl
    · rw [hmult]
      simp only
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      have : Q ≠ (algebraMap C K (c j), β j) := fun h ↦
        hQ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)
      simp [this]
  have hX : ∀ j, S.polyX (X - Polynomial.C (c j)) ≠ 0 := fun j ↦
    S.polyX_ne_zero (X_sub_C_ne_zero (c j))
  set U := f * ∏ j, S.polyX (X - Polynomial.C (c j)) ^ n j with hU
  have hP0 : ∏ j, S.polyX (X - Polynomial.C (c j)) ^ n j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hX j)
  have hU0 : U ≠ 0 := mul_ne_zero hf hP0
  have hord : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K U α β' = ((mult (α, β') : ℕ) : ℤ) := by
    intro α β' hv
    rw [hU, S.ordAt_mul hv hf hP0, S.ordAt_prod hv _ _ (fun j _ ↦ pow_ne_zero _ (hX j)),
      hdiv α β' hv, ← Finset.sum_add_distrib, hmult]
    simp only
    rw [Nat.cast_sum]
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
  refine ⟨U, hU0, fun α β' hv ↦ ?_, fun Q hv ↦ ?_⟩
  · rw [hord α β' hv]
    exact Int.natCast_nonneg _
  · rw [hord Q.1 Q.2 hv]
    simp only [hmem]
    simp

end SuperData

end Differential
