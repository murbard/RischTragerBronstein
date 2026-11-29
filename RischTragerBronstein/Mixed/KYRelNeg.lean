import RischTragerBronstein.Mixed.KYRelDecides

/-!
# Without a relation the integral is not elementary

`ky_nontors_free` (abstract): a Liouville form gives, for each component `D_e`, a function with
divisor `M D_e` at the places over `x ≠ 0` (no condition over `x = 0`). `ky_rel_neg`: hence when
some component has no relation with the fibre over `t = 0` (no principal `N D_f + E₀`, `E₀`
supported over `t = 0`), the integral is not elementary. With `kyDecideRL_decides`, the only part
of the Mordell–Weil exception left without an answer is the certification of this independence.
-/

open Polynomial IntermediateField Ramanujan

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

variable (η : C) (hx : S.x′ = aeval S.x (Polynomial.C η * X))
  (ζ : C) (hζ : IsPrimitiveRoot ζ S.n) (j : Fin S.n)

section Poles

variable (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)
  (hgood : ∀ α : K, α ≠ 0 → α′ ≠ algebraMap C K η * α)
  (hconstC : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
  {r : ℕ} (c : Fin r → C) (hc0 : ∀ q, c q ≠ 0)
  (P : C[X]) (l : ℕ) (b : L) (hb : b ∈ C⟮S.x⟯)
  (D : C[X]) (R : Fin r → C[X]) (hDR : ∀ q, D = (X - Polynomial.C (c q)) * R q)
  (hRne : ∀ q, (R q).eval (c q) ≠ 0)
  (hDoff : ∀ α : K, α ≠ 0 → (∀ q, α ≠ algebraMap C K (c q)) → (D.map (algebraMap C K)).eval α ≠ 0)
  (hbP : b * aeval S.x (D * S.p ^ l) = aeval S.x P)
  (βq : Fin r → C) (hβq : ∀ q, βq q ≠ 0 ∧ βq q ^ S.n = S.p.eval (c q))
  {E : Type*} [Fintype E] (ν : E → C) (rr : Fin r → ℕ → E → ℚ)
  (hres : ∀ q kk, P.eval (c q) * (ζ ^ kk * βq q) ^ (j : ℕ) =
    (∑ e, (rr q kk e : C) * ν e) * ((η * c q - (c q)′) * (R q * S.p ^ l).eval (c q)))

include hx hK hgood hconstC hb hDR hRne hDoff hbP hβq hres hc0 hζ in
/-- **A component and a Liouville form**: a function with divisor `M D_e` at the places over
`x ≠ 0` (its orders over `x = 0` are free) — the relation of `D_e` with the fibre over `x = 0`. -/
theorem ky_nontors_free (hj0 : 0 < (j : ℕ)) (hbm : b * S.y ^ (j : ℕ) ∈ C⟮S.x⟯⟮S.y⟯)
    (hν : ∀ t : E → ℚ, ∑ e, (t e : C) * ν e = 0 → ∀ e, t e = 0)
    {ι : Type*} (s : Finset ι) (cs u : ι → L) (hcs : ∀ i ∈ s, (cs i)′ = 0)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ C⟮S.x⟯⟮S.y⟯) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : b * S.y ^ (j : ℕ) = v′ + ∑ i ∈ s, cs i * logDeriv (u i)) (e : E) :
    ∃ V : C⟮S.x⟯⟮S.y⟯, V ≠ 0 ∧ ∃ M : ℕ, 0 < M ∧
      (∀ q (kk : Fin S.n), (S.ordAt K V (pq (K := K) ζ c βq q kk).1 (pq (K := K) ζ c βq q kk).2 : ℚ) =
        M * rr q kk e) ∧
      (∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α → α ≠ 0 →
        (∀ q, α ≠ algebraMap C K (c q)) → S.ordAt K V α β' = 0) := by
  classical
  obtain ⟨k, d, w, hw, hind, heq', hdc, hzero, hresid, -⟩ :=
    S.ky_orders (K := K) η hx ζ hζ j hK hgood hconstC c hc0 P l b hb D R hDR hRne hDoff hbP βq hβq ν
      rr hres hj0 hbm s cs u hcs hu v hv heq
  set o : Fin r × Fin S.n → Fin k → ℚ := fun qk i ↦
    (S.ordAt K ⟨w i, (hw i i.2).1⟩ (pq (K := K) ζ c βq qk.1 qk.2).1
      (pq (K := K) ζ c βq qk.1 qk.2).2 : ℚ) with ho
  obtain ⟨sv, hsv⟩ := exists_comb o (fun qk ↦ rr qk.1 qk.2 e) (fun lam hlam ↦ by
    have h0 : ∑ e', ((∑ qk : Fin r × Fin S.n, lam qk * rr qk.1 qk.2 e' : ℚ) : C) * ν e' = 0 := by
      have e1 : ∑ e', ((∑ qk : Fin r × Fin S.n, lam qk * rr qk.1 qk.2 e' : ℚ) : C) * ν e' =
          ∑ qk : Fin r × Fin S.n, (lam qk : C) * ∑ e', (rr qk.1 qk.2 e' : C) * ν e' := by
        simp only [Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [e1]
      simp_rw [← hresid]
      have e2 : ∀ qk : Fin r × Fin S.n, (lam qk : C) * ∑ i ∈ Finset.range k, d i *
          (if h : i < k then (S.ordAt K ⟨w i, (hw i h).1⟩ (pq (K := K) ζ c βq qk.1 qk.2).1
            (pq (K := K) ζ c βq qk.1 qk.2).2 : C) else 0) =
          ∑ i : Fin k, d i * ((lam qk * o qk i : ℚ) : C) := fun qk ↦ by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ (lam qk : C) * (d i *
          (if h : i < k then (S.ordAt K ⟨w i, (hw i h).1⟩ (pq (K := K) ζ c βq qk.1 qk.2).1
            (pq (K := K) ζ c βq qk.1 qk.2).2 : C) else 0)))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [dif_pos i.2, ho]
        push_cast
        ring
      simp_rw [e2]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.mul_sum, ← Rat.cast_sum, hlam i, Rat.cast_zero, mul_zero]
    exact hν _ h0 e)
  -- clear denominators
  set Lc : ℕ := ∏ i : Fin k, (sv i).den with hLc
  have hLc0 : 0 < Lc := Finset.prod_pos fun i _ ↦ (sv i).den_pos
  have hdvd : ∀ i, (sv i).den ∣ Lc := fun i ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  set y : Fin k → ℤ := fun i ↦ ((Lc / (sv i).den : ℕ) : ℤ) * (sv i).num with hy
  have hyq : ∀ i, (y i : ℚ) = Lc * sv i := fun i ↦ (rat_mul_den_int (sv i) Lc (hdvd i)).symm
  set Wf : Fin k → C⟮S.x⟯⟮S.y⟯ := fun i ↦ ⟨w i, (hw i i.2).1⟩ with hWf
  have hWf0 : ∀ i, Wf i ≠ 0 := fun i h ↦ (hw i i.2).2 (by
    have := congrArg Subtype.val h; simpa [hWf] using this)
  set V : C⟮S.x⟯⟮S.y⟯ := ∏ i, Wf i ^ y i with hV
  have hV0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hWf0 i)
  have hordV : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
      S.ordAt K V α β' = ∑ i, y i * S.ordAt K (Wf i) α β' := fun α β' hv' ↦ by
    rw [hV, S.ordAt_prod hv' _ _ (fun i _ ↦ zpow_ne_zero _ (hWf0 i))]
    simp only [S.ordAt_zpow hv']
  have hVz : ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α → α ≠ 0 →
      (∀ q, α ≠ algebraMap C K (c q)) → S.ordAt K V α β' = 0 := fun α β' hv' hα hq ↦ by
    rw [hordV α β' hv']
    exact Finset.sum_eq_zero fun i _ ↦ by rw [show S.ordAt K (Wf i) α β' = 0 from hzero i i.2 α β' hv' hα hq, mul_zero]
  refine ⟨V, hV0, Lc, hLc0, fun q kk ↦ ?_, hVz⟩
  have hv' := S.pq_v (K := K) ζ hζ c βq hβq q kk
  rw [hordV _ _ hv']
  push_cast
  have := hsv (q, kk)
  simp only [ho] at this
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hyq i]
  ring

end Poles

end SuperData

end Differential
