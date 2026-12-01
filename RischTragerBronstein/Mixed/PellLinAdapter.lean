import RischTragerBronstein.Mixed.PellLinLink
import RischTragerBronstein.Mixed.KXNoRel

/-!
# The certificate for a combination of points as the hypothesis of `kxe_norel`

**`Differential.SuperData.hnorel_multi_lin`**: `hnorel_multi_gen` for a certificate
`PellManin.CertL A g (0 :: poles) a` whose row is a combination of the poles,
`a_k = ∑_q ν_q c_qᵏ` (the point above `0` has the weight `0`): if

  `∑_q ν_q m_q β_q c_q ∏_{i≠q} (c_q − c_i) ≠ 0`     (sum over the poles of the class `k₀`)

then no `f ≠ 0` has the finite orders `N · Δ_{k₀} + μ · δ₀` (`N > 0`, `μ ∈ ℤ`), which is the
hypothesis `hnorel` of `kxe_norel`, literally. The factor `c_q` is the factor `c_q − 0` of the
product over the points of the certificate. Nothing is asked at infinity.
-/

open Polynomial IntermediateField Differential

set_option linter.unusedSectionVars false

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K] [IsAlgClosed K]
variable (S : SuperData C L)

open Classical in
theorem hnorel_multi_lin (hK : ∀ a : C, (algebraMap C K a)′ = algebraMap C K a′)
    (hn2 : S.n = 2) (g : ℕ) (hg : S.p.natDegree ≤ 2 * g + 1)
    {r nk : ℕ} (c β : Fin r → C) (hc : Function.Injective c) (hc0 : ∀ q, c q ≠ 0)
    (hβ : ∀ q, β q ≠ 0 ∧ β q ^ S.n = S.p.eval (c q)) (m : Fin r → ℕ) (cl : Fin r → Fin nk)
    (β₀ : K) (hβ₀ : β₀ ≠ 0) (hv0 : β₀ ^ S.n = (S.p.map (algebraMap C K)).eval 0)
    (k0 : Fin nk) (a : ℕ → C) (ν : Fin r → C)
    (hcert : PellManin.CertL S.p g (0 :: List.ofFn c) a)
    (ha : ∀ k < g + (r + 1), a k = ∑ q, ν q * c q ^ k)
    (hW : ∑ q, ν q * ((mK m cl k0 q : C) * β q *
      (c q * ∏ i ∈ Finset.univ.erase q, (c q - c i))) ≠ 0) :
    ∀ f : C⟮S.x⟯⟮S.y⟯, f ≠ 0 → ∀ N : ℕ, 0 < N → ∀ μ : ℤ,
      ¬ ∀ α β' : K, β' ^ S.n = (S.p.map (algebraMap C K)).eval α →
        (S.ordAt K f α β' : ℚ) = N * dK c β m cl k0 (α, β') + μ * dZ β₀ (α, β') := by
  intro f hf N hN μ hord
  have hne : β₀ ≠ -β₀ := fun h ↦ hβ₀ (by
    have h2 : (2 : K) * β₀ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hinj : Function.Injective (Fin.cons 0 c : Fin (r + 1) → C) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨q, hq⟩ ↦ hc0 q hq, hc⟩
  have hcert' : PellManin.CertL S.p g (List.ofFn (Fin.cons 0 c : Fin (r + 1) → C)) a := by
    rw [List.ofFn_succ]
    simpa using hcert
  have ha' : ∀ k < g + (r + 1), a k =
      ∑ j, (Fin.cons 0 ν : Fin (r + 1) → C) j * (Fin.cons 0 c : Fin (r + 1) → C) j ^ k := by
    intro k hk
    rw [Fin.sum_univ_succ, ha k hk]
    simp
  -- the common part: a sign `b₀ = ±β₀` and a multiplicity `n₂` with `μ δ₀ = n₂ (P(b₀) − P(−b₀))`
  have key : ∀ (b₀ : K) (n₂ : ℕ), b₀ ≠ 0 → b₀ ^ 2 = (S.p.map (algebraMap C K)).eval 0 →
      (∀ Q : K × K, (μ : ℚ) * dZ β₀ Q =
        (n₂ : ℚ) * (if Q = ((0 : K), b₀) then 1 else if Q = (0, -b₀) then -1 else 0)) → False := by
    intro b₀ n₂ hb₀ hb₀2 hμ
    refine S.no_div_multi_lin (K := K) hK hn2 g hg (Fin.cons 0 c : Fin (r + 1) → C)
      (Fin.cons b₀ fun q ↦ algebraMap C K (β q)) hinj (fun j ↦ ?_)
      (Fin.cons n₂ fun q ↦ N * mK m cl k0 q) a (Fin.cons 0 ν) hcert' ha' ?_ f hf
      (fun α β' hv ↦ ?_)
    · refine Fin.cases ?_ (fun q ↦ ?_) j
      · simp only [Fin.cons_zero, map_zero]
        exact ⟨hb₀, hb₀2⟩
      · simp only [Fin.cons_succ]
        exact ⟨(_root_.map_ne_zero _).mpr (hβ q).1, by
          rw [eval_map, eval₂_at_apply, ← (hβ q).2, map_pow, hn2]⟩
    · have e : ∑ j, algebraMap C K ((Fin.cons 0 ν : Fin (r + 1) → C) j) *
          ((((Fin.cons n₂ fun q ↦ N * mK m cl k0 q : Fin (r + 1) → ℕ) j : ℕ) : K) *
            (Fin.cons b₀ fun q ↦ algebraMap C K (β q) : Fin (r + 1) → K) j *
            ∏ i ∈ Finset.univ.erase j, (algebraMap C K ((Fin.cons 0 c : Fin (r + 1) → C) j) -
              algebraMap C K ((Fin.cons 0 c : Fin (r + 1) → C) i))) =
          (N : K) * algebraMap C K (∑ q, ν q * ((mK m cl k0 q : C) * β q *
            (c q * ∏ i ∈ Finset.univ.erase q, (c q - c i)))) := by
        rw [Fin.sum_univ_succ, map_sum, Finset.mul_sum]
        simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [PellManin.prod_erase_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, map_zero, sub_zero, map_mul, map_prod, map_sub,
          map_natCast, Nat.cast_mul]
        ring
      rw [e]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') ((_root_.map_ne_zero _).mpr hW)
    · apply Int.cast_injective (α := ℚ)
      rw [hord α β' hv, hμ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, map_zero]
      push_cast
      rw [dK, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
  rcases lt_or_ge μ 0 with hμ | hμ
  · obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, μ = -(n₂ : ℤ) := ⟨(-μ).toNat, by omega⟩
    refine key (-β₀) n₂ (neg_ne_zero.mpr hβ₀) (by rw [neg_sq, ← hv0, hn2]) fun Q ↦ ?_
    rw [hn₂, neg_neg]
    unfold dZ
    by_cases hC : Q = (0, β₀)
    · subst hC; simp [Prod.ext_iff, hne]
    · by_cases hD : Q = (0, -β₀)
      · subst hD; simp [Prod.ext_iff, hne.symm]
      · simp [hC, hD]
  · obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, μ = (n₂ : ℤ) := ⟨μ.toNat, by omega⟩
    refine key β₀ n₂ hβ₀ (by rw [← hv0, hn2]) fun Q ↦ ?_
    rw [hn₂]
    unfold dZ
    push_cast
    rfl

end SuperData

end Differential
