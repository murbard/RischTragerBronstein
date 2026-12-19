import RischTragerBronstein.Mixed.EigSum189
import RischTragerBronstein.Rational.IntegrableIn

/-!
# Sums of eigen-terms on `yⁿ = G(x)`: the decision (a189)

**`EigCurve.eig_sum_decides`**: on `yⁿ = G(x)` with the data `Hyp` over `ℚ`, in every differential
field `E = Kc⟮x⟯⟮y⟯`, for a set `J` of characters with `HJ` and reductions
`Bⱼ = P Sⱼ′ + (j Θ − (kⱼ − 1) P′) Sⱼ + Remⱼ`,

`A/D + ∑_{j ∈ J} Bⱼ yʲ/P^{kⱼ}` has an elementary integral `↔` `∀ j ∈ J, Remⱼ = 0`.

`eig_term_decides` is the case of one term, so that (`eig_sum_iff_terms`) the sum is elementary
iff each term is.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Polynomial Differential IntermediateField Curves

namespace EigCurve

universe u

/-- The conditions on one term `Bⱼ yʲ/P^{kⱼ}` and its reduction. -/
structure TermOK (n : ℕ) (G P Θ : ℚ[X]) (fs : List (ℚ[X] × ℕ)) (j k : ℕ) (B S Rem : ℚ[X]) :
    Prop where
  hj : HJ n G fs j
  hk : 1 ≤ k
  hΘk : (C (j : ℚ) * Θ - C ((k : ℚ) - 1) * derivative P).natDegree ≤ P.natDegree - 1
  hlead : ∀ s : ℕ, (s : ℚ) * P.leadingCoeff +
    (C (j : ℚ) * Θ - C ((k : ℚ) - 1) * derivative P).coeff (P.natDegree - 1) ≠ 0
  hred : B = P * derivative S + (C (j : ℚ) * Θ - C ((k : ℚ) - 1) * derivative P) * S + Rem
  hRem : Rem = 0 ∨ Rem.natDegree + 2 ≤ P.natDegree

set_option maxHeartbeats 1600000 in
-- the proof of `eig_decides`, for a sum
/-- **The eigenfunction theorem for a sum of eigen-terms and a rational part.** -/
theorem eig_sum_decides {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) {n : ℕ} {G P Θ : ℚ[X]}
    {fs : List (ℚ[X] × ℕ)} (h : Hyp n G P Θ fs) (hy : y ^ n = aeval x G)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (hd : 1 ≤ P.natDegree) (A D : ℚ[X]) (hD : D ≠ 0)
    (J : Finset ℕ) (B S Rem : ℕ → ℚ[X]) (k : ℕ → ℕ)
    (hJ : ∀ j ∈ J, TermOK n G P Θ fs j (k j) (B j) (S j) (Rem j)) :
    HasElementaryIntegral (aeval x A / aeval x D +
      ∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j) ↔ ∀ j ∈ J, Rem j = 0 := by
  classical
  have htr : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  set ψ₀ := algebraMap ℚ Kc with hψ₀
  have hae₀ : ∀ Q : ℚ[X], aeval x (Q.map ψ₀) = aeval x Q := by
    intro Q
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
    exact Subsingleton.elim _ _
  have hR0 : HasElementaryIntegral (aeval x A / aeval x D) := by
    have := hasElementaryIntegral_rational_in hC x hx (A.map ψ₀) (D.map ψ₀)
      ((Polynomial.map_ne_zero_iff ψ₀.injective).mpr hD) 0
    rwa [map_zero, zero_add, hae₀, hae₀] at this
  constructor
  · intro hel0
    have hel : HasElementaryIntegral (∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j) := by
      have := hel0.sub hR0
      rwa [add_sub_cancel_left] at this
    obtain ⟨L, _, _, _, _, hE, g, hg⟩ := hel
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
    obtain ⟨ιL, sL, cL, u, v, hdata, hv, heq⟩ := liouville_strong hE _ g hg
    let Cc := constants L
    let _ : Differential Cc := ⟨0⟩
    have hDAc : DifferentialAlgebra Cc L := ⟨fun c ↦ c.2⟩
    have hcharC : CharZero Cc := ⟨fun a b h ↦ by
      have := congrArg (fun z : Cc ↦ (z : L)) h
      simpa using this⟩
    set jE := algebraMap E L with hjdef
    have hj : ∀ z : E, (jE z)′ = jE z′ := fun z ↦ deriv_algebraMap z
    have hCc : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
    have hxL : (jE x)′ = 1 := by rw [hj, hx, map_one]
    have hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L) := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
    have hconstE : ∀ k : Kc, (jE (algebraMap Kc E k))′ = 0 := fun k ↦ by
      rw [hj, deriv_algebraMap, hC, map_zero, map_zero]
    let φ : Kc →+* Cc :=
      { toFun := fun k ↦ ⟨jE (algebraMap Kc E k), hconstE k⟩
        map_one' := by ext; simp
        map_mul' := fun u w ↦ by ext; simp
        map_zero' := by ext; simp
        map_add' := fun u w ↦ by ext; simp }
    have hφL : ∀ k : Kc, algebraMap Cc L (φ k) = jE (algebraMap Kc E k) := fun _ ↦ rfl
    -- `E` lands in `Cc⟮x⟯⟮y⟯`
    have hKx : ∀ w : E, w ∈ Kc⟮x⟯ → jE w ∈ Cc⟮jE x⟯ := by
      let T : IntermediateField Kc E :=
        { carrier := {w | jE w ∈ Cc⟮jE x⟯}
          mul_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; exact mul_mem ha hb
          one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _
          add_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact add_mem ha hb
          zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
          algebraMap_mem' := fun c ↦ by
            simp only [Set.mem_ofPred_eq]
            rw [← hφL]
            exact IntermediateField.algebraMap_mem _ _
          inv_mem' := fun a ha ↦ by
            simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; exact inv_mem ha }
      have hle : Kc⟮x⟯ ≤ T := by
        rw [adjoin_simple_le_iff]
        exact mem_adjoin_simple_self Cc (jE x)
      exact fun w hw ↦ hle hw
    have hEs : ∀ e : E, jE e ∈ Cc⟮jE x⟯⟮jE y⟯ := by
      let T : IntermediateField Kc⟮x⟯ E :=
        { carrier := {w | jE w ∈ Cc⟮jE x⟯⟮jE y⟯}
          mul_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; exact mul_mem ha hb
          one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _
          add_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact add_mem ha hb
          zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
          algebraMap_mem' := fun c ↦ by
            simp only [Set.mem_ofPred_eq]
            exact IntermediateField.algebraMap_mem (Cc⟮jE x⟯⟮jE y⟯)
              (⟨jE c, hKx c c.2⟩ : Cc⟮jE x⟯)
          inv_mem' := fun a ha ↦ by
            simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; exact inv_mem ha }
      have hle : Kc⟮x⟯⟮y⟯ ≤ T := by
        rw [adjoin_simple_le_iff]
        exact mem_adjoin_simple_self _ (jE y)
      exact fun e ↦ hle (hgen e)
    have hcf : ∀ w ∈ Differential.constField E L, w ∈ Cc⟮jE x⟯⟮jE y⟯ := by
      let N : IntermediateField E L :=
        { (Cc⟮jE x⟯⟮jE y⟯).toSubfield with algebraMap_mem' := hEs }
      have : Differential.constField E L ≤ N := adjoin_le_iff.mpr fun w hw ↦ by
        obtain ⟨c', rfl⟩ := hconst w hw
        exact IntermediateField.algebraMap_mem (Cc⟮jE x⟯⟮jE y⟯)
          (algebraMap Cc Cc⟮jE x⟯ c')
      exact fun w hw ↦ this hw
    -- the data over `Cc`
    set ψ := algebraMap ℚ Cc with hψ
    have hH := h.map ψ
    have hae : ∀ Q : ℚ[X], aeval (jE x) (Q.map ψ) = jE (aeval x Q) := by
      intro Q
      rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
      congr 1
      exact Subsingleton.elim _ _
    have hyL : jE y ^ n = aeval (jE x) (G.map ψ) := by rw [hae, ← hy, map_pow]
    have heq' : ∑ j ∈ J, aeval (jE x) ((B j).map ψ) * jE y ^ j /
        aeval (jE x) (P.map ψ) ^ k j = v′ + ∑ i ∈ sL, cL i * logDeriv (u i) := by
      rw [add_comm, ← heq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hae, hae, map_div₀, map_mul, map_pow, map_pow]
    have hex := eig_second_kind_sum hH hCc (jE x) (jE y) hxL hyL hconst J
      (fun j hj ↦ (hJ j hj).hj.map ψ) (fun j ↦ (B j).map ψ) k v (hcf v hv) sL
      cL u (fun i hi ↦ (hdata i hi).1) (fun i hi ↦ ⟨(hdata i hi).2.2, hcf _ (hdata i hi).2.1⟩)
      heq'
    have hQs := exists_Q_sum hH hCc (jE x) (jE y) hxL hyL J (fun j hj ↦ (hJ j hj).hj.lt)
      (fun j ↦ (B j).map ψ) k v (hcf v hv) hex
    intro j hjJ
    obtain ⟨hHJ, hk, hΘk, hlead, hred, hRem⟩ := hJ j hjJ
    obtain ⟨Q, hQm, hQ⟩ := hQs j hjJ
    set χ := algebraMap Cc (AlgebraicClosure Cc) with hχ
    set τ : ℚ →+* AlgebraicClosure Cc := χ.comp ψ with hτ
    have hmm : ∀ Q : ℚ[X], (Q.map ψ).map χ = Q.map τ := fun Q ↦ Polynomial.map_map ψ χ Q
    have hΘj : (C (j : Cc) * Θ.map ψ).map χ = (C (j : ℚ) * Θ).map τ := by
      rw [Polynomial.map_mul, Polynomial.map_mul, hmm]
      congr 1
      simp
    have hni : ∀ a : AlgebraicClosure Cc, ((P.map ψ).map χ).eval a = 0 → ∀ z : ℤ,
        ((C (j : Cc) * Θ.map ψ).map χ).eval a ≠ z * (derivative ((P.map ψ).map χ)).eval a := by
      intro a ha z
      have := nonint_pow (hH.map χ) ((hHJ.map ψ).map χ) ha z
      rwa [Polynomial.map_mul, Polynomial.map_C, map_natCast]
    have hQ' : Q′ + aeval (jE x) (C (j : Cc) * Θ.map ψ) / aeval (jE x) (P.map ψ) * Q =
        aeval (jE x) ((B j).map ψ) / aeval (jE x) (P.map ψ) ^ k j := by
      rw [map_mul, aeval_C, map_natCast, mul_div_assoc]
      exact hQ
    obtain ⟨S₁, hS₁⟩ := exists_poly_sol_gen (P.map ψ) (C (j : Cc) * Θ.map ψ) hH.hsq hni hCc
      (jE x) hxL ((B j).map ψ) (k j) hk Q hQm hQ'
    rw [hΘj, hmm, hmm] at hS₁
    have hΘkτ : (C (j : ℚ) * Θ - C ((k j : ℚ) - 1) * derivative P).map τ =
        (C (j : ℚ) * Θ).map τ - C ((k j : AlgebraicClosure Cc) - 1) * derivative (P.map τ) := by
      simp [Polynomial.map_sub, Polynomial.map_mul, derivative_map]
    have hr := EigPoly.rem_eq_zero (P.map τ)
      ((C (j : ℚ) * Θ).map τ - C ((k j : AlgebraicClosure Cc) - 1) * derivative (P.map τ))
      ((B j).map τ) ((S j).map τ)
      S₁ ((Rem j).map τ) (by rw [natDegree_map_eq_of_injective τ.injective]; exact hd)
      (by rw [← hΘkτ, natDegree_map_eq_of_injective τ.injective,
        natDegree_map_eq_of_injective τ.injective]; exact hΘk)
      (fun s ↦ by
        rw [← hΘkτ, natDegree_map_eq_of_injective τ.injective, coeff_map,
          leadingCoeff_map_of_injective τ.injective]
        have := (map_ne_zero_iff τ τ.injective).mpr (hlead s)
        simpa using this)
      hS₁ (by
        rw [← hΘkτ]
        have := congrArg (Polynomial.map τ) hred
        simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map] using this)
      (by
        rcases hRem with h0 | h0
        · left; rw [h0, Polynomial.map_zero]
        · right
          rw [natDegree_map_eq_of_injective τ.injective, natDegree_map_eq_of_injective τ.injective]
          exact h0)
    exact (Polynomial.map_eq_zero_iff τ.injective).mp hr
  · intro h0
    refine hR0.add ?_
    refine Finset.sum_induction _ HasElementaryIntegral (fun a b ha hb ↦ ha.add hb)
      (by have := hasElementaryIntegral_of_deriv (0 : E); rwa [map_zero] at this) fun j hjJ ↦ ?_
    obtain ⟨hHJ, hk, hΘk, hlead, hred, hRem⟩ := hJ j hjJ
    have hH := h.map ψ₀
    have hPx : aeval x P ≠ 0 := by
      rw [← hae₀]; exact aeval_ne_zero_of_tr x htr hH.hsq.ne_zero
    have hder : ∀ Q : ℚ[X], (aeval x Q)′ = aeval x (derivative Q) := fun Q ↦ by
      rw [← hae₀, deriv_aeval_x x hC hx, derivative_map, hae₀]
    set z : E := y ^ j with hz
    have hzK : z′ * aeval x P = (j : E) * aeval x Θ * z := by
      have := deriv_term hH hC hx (by rw [hae₀]; exact hy) 1 j
      rw [hae₀, hae₀, one_mul, Derivation.map_one_eq_zero, zero_add, mul_one] at this
      rw [hz, this]
      field_simp
    obtain ⟨k', hk'⟩ : ∃ k', k j = k' + 1 := ⟨k j - 1, by omega⟩
    rw [hk']
    rw [hk'] at hred
    set W : E := aeval x (S j) * z / aeval x P ^ k' with hWdef
    have hW : W * aeval x P ^ k' = aeval x (S j) * z := div_mul_cancel₀ _ (pow_ne_zero _ hPx)
    have hdW := congrArg (fun w : E ↦ w′) hW
    simp only [Derivation.leibniz, smul_eq_mul, hder] at hdW
    have hDd : aeval x P * (aeval x P ^ k')′ =
        (k' : E) * aeval x P ^ k' * aeval x (derivative P) := by
      rw [Derivation.leibniz_pow, hder]
      simp only [smul_eq_mul, nsmul_eq_mul]
      rcases k' with _ | k'
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]; ring
    have hB : aeval x (B j) = aeval x P * aeval x (derivative (S j)) +
        ((j : E) * aeval x Θ - (k' : E) * aeval x (derivative P)) * aeval x (S j) := by
      have := congrArg (aeval x) hred
      rw [h0 j hjJ, add_zero] at this
      simpa [map_add, map_mul, map_sub, aeval_C] using this
    have hfin : aeval x (B j) * z / aeval x P ^ (k' + 1) = W′ := by
      rw [div_eq_iff (pow_ne_zero _ hPx), pow_succ]
      linear_combination z * hB - aeval x (S j) * hzK +
        (k' : E) * aeval x (derivative P) * hW + W * hDd - aeval x P * hdW
    rw [hfin]
    exact hasElementaryIntegral_of_deriv W

/-- **One eigen-term `B yʲ/Pᵏ`** is elementary iff its remainder vanishes. -/
theorem eig_term_decides {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) {n : ℕ} {G P Θ : ℚ[X]}
    {fs : List (ℚ[X] × ℕ)} (h : Hyp n G P Θ fs) (hy : y ^ n = aeval x G)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (hd : 1 ≤ P.natDegree) (j k : ℕ) (B S Rem : ℚ[X])
    (hT : TermOK n G P Θ fs j k B S Rem) :
    HasElementaryIntegral (aeval x B * y ^ j / aeval x P ^ k) ↔ Rem = 0 := by
  have := eig_sum_decides hC x y hx h hy hgen hd 0 1 one_ne_zero {j} (fun _ ↦ B) (fun _ ↦ S)
    (fun _ ↦ Rem) (fun _ ↦ k) (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hT)
  simpa using this

/-- **A sum of eigen-terms and a rational function is elementary iff each term is.** -/
theorem eig_sum_iff_terms {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) {n : ℕ} {G P Θ : ℚ[X]}
    {fs : List (ℚ[X] × ℕ)} (h : Hyp n G P Θ fs) (hy : y ^ n = aeval x G)
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (hd : 1 ≤ P.natDegree) (A D : ℚ[X]) (hD : D ≠ 0)
    (J : Finset ℕ) (B S Rem : ℕ → ℚ[X]) (k : ℕ → ℕ)
    (hJ : ∀ j ∈ J, TermOK n G P Θ fs j (k j) (B j) (S j) (Rem j)) :
    HasElementaryIntegral (aeval x A / aeval x D +
      ∑ j ∈ J, aeval x (B j) * y ^ j / aeval x P ^ k j) ↔
    ∀ j ∈ J, HasElementaryIntegral (aeval x (B j) * y ^ j / aeval x P ^ k j) := by
  rw [eig_sum_decides hC x y hx h hy hgen hd A D hD J B S Rem k hJ]
  exact forall₂_congr fun j hj ↦
    (eig_term_decides hC x y hx h hy hgen hd j (k j) (B j) (S j) (Rem j) (hJ j hj)).symm

/-- **The antiderivative of an eigen-term whose reduction has no remainder**:
`(S yʲ/Pᵏ)′ = B yʲ/Pᵏ⁺¹` when `B = P S′ + (j Θ − k P′) S`. -/
theorem eig_term_anti {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) {n : ℕ} {G P Θ : ℚ[X]}
    {fs : List (ℚ[X] × ℕ)} (h : Hyp n G P Θ fs) (hy : y ^ n = aeval x G) (j k' : ℕ)
    (B S : ℚ[X])
    (hred : B = P * derivative S + (C (j : ℚ) * Θ - C (k' : ℚ) * derivative P) * S) :
    (aeval x S * y ^ j / aeval x P ^ k')′ = aeval x B * y ^ j / aeval x P ^ (k' + 1) := by
  have htr : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  set ψ₀ := algebraMap ℚ Kc with hψ₀
  have hae₀ : ∀ Q : ℚ[X], aeval x (Q.map ψ₀) = aeval x Q := by
    intro Q
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
    exact Subsingleton.elim _ _
  have hH := h.map ψ₀
  have hPx : aeval x P ≠ 0 := by
    rw [← hae₀]; exact aeval_ne_zero_of_tr x htr hH.hsq.ne_zero
  have hder : ∀ Q : ℚ[X], (aeval x Q)′ = aeval x (derivative Q) := fun Q ↦ by
    rw [← hae₀, deriv_aeval_x x hC hx, derivative_map, hae₀]
  set z : E := y ^ j with hz
  have hzK : z′ * aeval x P = (j : E) * aeval x Θ * z := by
    have := deriv_term hH hC hx (by rw [hae₀]; exact hy) 1 j
    rw [hae₀, hae₀, one_mul, Derivation.map_one_eq_zero, zero_add, mul_one] at this
    rw [hz, this]
    field_simp
  set W : E := aeval x S * z / aeval x P ^ k' with hWdef
  have hW : W * aeval x P ^ k' = aeval x S * z := div_mul_cancel₀ _ (pow_ne_zero _ hPx)
  have hdW := congrArg (fun w : E ↦ w′) hW
  simp only [Derivation.leibniz, smul_eq_mul, hder] at hdW
  have hDd : aeval x P * (aeval x P ^ k')′ =
      (k' : E) * aeval x P ^ k' * aeval x (derivative P) := by
    rw [Derivation.leibniz_pow, hder]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rcases k' with _ | k'
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; ring
  have hB : aeval x B = aeval x P * aeval x (derivative S) +
      ((j : E) * aeval x Θ - (k' : E) * aeval x (derivative P)) * aeval x S := by
    have := congrArg (aeval x) hred
    simpa [map_add, map_mul, map_sub, aeval_C] using this
  symm
  rw [div_eq_iff (pow_ne_zero _ hPx), pow_succ]
  linear_combination z * hB - aeval x S * hzK +
    (k' : E) * aeval x (derivative P) * hW + W * hDd - aeval x P * hdW

end EigCurve
