import RischTragerBronstein.Mixed.LatticeReg253

/-!
# (a253) The matrix of `t d/dt` in the basis normal at `t = 0` of a curve `F₀(t, θ) = 0`

`L` a field of characteristic zero, `t ∈ L` transcendental over `ℚ`, `δ` a derivation with
`δ t = t`, `F₀ ∈ ℚ[t][Y]` monic of degree `n` with `F₀(t, θ) = 0`, the powers `1, …, θⁿ⁻¹`
independent over `ℚ(t)`. Hypotheses:

* the Newton polygon of `F₀` at `t = 0` is one segment (`ord₀ a₀ = d₀`,
  `d₀ (n − i) < n ord₀ aᵢ`), and at `t = ∞` too (`deg a₀ = d`, `n deg aᵢ < d (n − i)`);
* `U F₀ + V ∂F₀/∂Y = tᵏ S₁` for some `U, V ∈ ℚ[t][Y]`, `S₁ ∈ ℚ[t]` (the curve has no
  singular point with `t ≠ 0` outside the zeros of `S₁`; with `S₁` squarefree: none at all).

**`global_matrix`**: in the basis `wⱼ = θʲ/t^{⌊j d₀/n⌋}` the derivation has the matrix
`Pm i j (t)/S₁(t)` with `Pm i j ∈ ℚ[t]`; its value at `t = 0` is `ρᵢ/n` on the diagonal
(`ρᵢ = i d₀ mod n`) and `0` at `(i, j)`, `j ≠ i`, `ρⱼ ≤ ρᵢ`; the matrix of the basis
`t^{−rⱼ} wⱼ = θʲ/t^{⌈j d/n⌉}` has entries `A(t)/B(t)` with `deg A ≤ deg B`, whose value at
infinity is `−ρ'ᵢ/n` on the diagonal (`ρ'ᵢ = −i d mod n`) and `0` at `(i, j)`, `j ≠ i`,
`ρ'ⱼ ≤ ρ'ᵢ`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

namespace RTB.Lat253

variable {L : Type*} [Field L] [CharZero L]

/-- The evaluation of a bivariate polynomial at `(t, θ)`. -/
noncomputable def ev (t θ : L) : ℚ[X][X] →+* L :=
  eval₂RingHom ((aeval t : ℚ[X] →ₐ[ℚ] L) : ℚ[X] →+* L) θ

lemma ev_monomial (t θ : L) (i : ℕ) (c : ℚ[X]) : ev t θ (monomial i c) = aeval t c * θ ^ i := by
  simp [ev, eval₂_monomial]

lemma ev_C (t θ : L) (c : ℚ[X]) : ev t θ (C c) = aeval t c := by
  simp [ev]

lemma ev_X_pow (t θ : L) (i : ℕ) : ev t θ (X ^ i) = θ ^ i := by
  simp [ev]

lemma ev_eq_sum (t θ : L) (P : ℚ[X][X]) {n : ℕ} (h : P.natDegree < n) :
    ev t θ P = ∑ j ∈ Finset.range n, aeval t (P.coeff j) * θ ^ j := by
  simp only [ev, coe_eval₂RingHom]
  rw [eval₂_eq_sum_range' _ h]
  rfl

/-- The derivation `t d/dt` on the coefficients. -/
noncomputable def dcoef (P : ℚ[X][X]) : ℚ[X][X] :=
  P.sum fun i c ↦ monomial i (X * derivative c)

lemma dcoef_add (P Q : ℚ[X][X]) : dcoef (P + Q) = dcoef P + dcoef Q := by
  unfold dcoef
  exact sum_add_index P Q _ (fun i ↦ by simp) (fun i a b ↦ by
    rw [derivative_add, mul_add, map_add])

lemma dcoef_monomial (i : ℕ) (c : ℚ[X]) : dcoef (monomial i c) = monomial i (X * derivative c) := by
  unfold dcoef
  exact sum_monomial_index c _ (by simp)

lemma deriv_ev (δ : Derivation ℤ L L) {t : L} (hδ : δ t = t) (θ : L) (P : ℚ[X][X]) :
    δ (ev t θ P) = ev t θ (dcoef P) + ev t θ (derivative P) * δ θ := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, dcoef_add, derivative_add, map_add, map_add]; ring
  | monomial i c =>
    rw [dcoef_monomial, derivative_monomial, ev_monomial, ev_monomial, ev_monomial,
      Derivation.leibniz, deriv_aeval, hδ, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, aeval_X, map_natCast]
    ring

lemma aeval_mem_adj (t : L) (A : ℚ[X]) : aeval t A ∈ ℚ⟮t⟯ := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ ↦ by
    rw [Algebra.smul_def]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self ℚ t) _)

lemma ratfun_mem_adj (t : L) (A B : ℚ[X]) : aeval t A / aeval t B ∈ ℚ⟮t⟯ :=
  div_mem (aeval_mem_adj t A) (aeval_mem_adj t B)

lemma zpow_mem_adj (t : L) (k : ℤ) : t ^ k ∈ ℚ⟮t⟯ := zpow_mem (mem_adjoin_simple_self ℚ t) k

/-- `A = X^{ord A} H`, `H(0) ≠ 0` for `A ≠ 0`. -/
lemma X_pow_trailing (A : ℚ[X]) :
    ∃ H : ℚ[X], A = X ^ A.natTrailingDegree * H ∧ (A ≠ 0 → H.coeff 0 ≠ 0) := by
  have hdvd : X ^ A.natTrailingDegree ∣ A :=
    X_pow_dvd_iff.mpr fun d hd ↦ coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨H, hH⟩ := hdvd
  refine ⟨H, hH, fun hA h0 ↦ ?_⟩
  have h1 : A.coeff (0 + A.natTrailingDegree) = H.coeff 0 := by
    nth_rewrite 1 [hH]; rw [mul_comm, coeff_mul_X_pow]
  rw [zero_add] at h1
  exact (trailingCoeff_nonzero_iff_nonzero.mpr hA) (by rw [trailingCoeff, h1, h0])

/-- Clearing a power of `X` against a denominator prime to `X`. -/
lemma clear_pow (A0 B0 S1 Nn : ℚ[X]) (E : ℕ) (hB : B0.coeff 0 ≠ 0)
    (h : A0 * S1 * X ^ E = B0 * Nn) : ∃ Pm : ℚ[X], A0 * S1 = B0 * Pm := by
  have hcop : IsCoprime (X ^ E : ℚ[X]) B0 := by
    apply IsCoprime.pow_left
    refine ⟨-(C (B0.coeff 0)⁻¹ * B0.divX), C (B0.coeff 0)⁻¹, ?_⟩
    have h1 := divX_mul_X_add B0
    have h2 : C (B0.coeff 0)⁻¹ * C (B0.coeff 0) = (1 : ℚ[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hB, C_1]
    calc -(C (B0.coeff 0)⁻¹ * B0.divX) * X + C (B0.coeff 0)⁻¹ * B0
        = -(C (B0.coeff 0)⁻¹ * B0.divX) * X + C (B0.coeff 0)⁻¹ * (B0.divX * X + C (B0.coeff 0)) := by
          rw [h1]
      _ = C (B0.coeff 0)⁻¹ * C (B0.coeff 0) := by ring
      _ = 1 := h2
  have hd : X ^ E ∣ B0 * Nn := ⟨A0 * S1, by rw [← h]; ring⟩
  obtain ⟨Pm, hPm⟩ := hcop.dvd_of_dvd_mul_left hd
  refine ⟨Pm, ?_⟩
  have hX : (X ^ E : ℚ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  apply mul_right_cancel₀ hX
  rw [h, hPm]; ring

/-- A quotient regular at `τ = 0` as a quotient of polynomials in `t = τ⁻¹` with
`deg A ≤ deg B`, and its value at infinity. -/
lemma reg_inf_to_poly {t : L} (ht0 : t ≠ 0) (A' B' : ℚ[X]) (hB' : B'.coeff 0 ≠ 0) :
    ∃ A B : ℚ[X], B ≠ 0 ∧ A.natDegree ≤ B.natDegree ∧
      aeval t⁻¹ A' / aeval t⁻¹ B' = aeval t A / aeval t B ∧
      A.coeff B.natDegree = A'.coeff 0 ∧ B.leadingCoeff = B'.coeff 0 := by
  set N := max A'.natDegree B'.natDegree with hN
  have hdeg : ∀ f : ℚ[X], f.natDegree ≤ N → (reflect N f).natDegree ≤ N := fun f _ ↦ by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_reflect, revAt_eq_self_of_lt hi]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcN : ∀ f : ℚ[X], (reflect N f).coeff N = f.coeff 0 := fun f ↦ by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
  have hBN : (reflect N B').natDegree = N :=
    le_antisymm (hdeg B' (le_max_right _ _))
      (le_natDegree_of_ne_zero (by rw [hcN]; exact hB'))
  have hval : ∀ f : ℚ[X], f.natDegree ≤ N →
      aeval t⁻¹ f = aeval t (reflect N f) * t⁻¹ ^ N := fun f hf ↦ by
    have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht0)
    have := eval₂_reflect_mul_pow (algebraMap ℚ L) t⁻¹ N f hf
    rw [invOf_eq_inv, inv_inv] at this
    exact this.symm
  refine ⟨reflect N A', reflect N B', fun h ↦ hB' (by rw [← hcN B', h, coeff_zero]), ?_, ?_, ?_, ?_⟩
  · rw [hBN]; exact hdeg A' (le_max_left _ _)
  · rw [hval A' (le_max_left _ _), hval B' (le_max_right _ _)]
    have : (t⁻¹ ^ N : L) ≠ 0 := pow_ne_zero _ (inv_ne_zero ht0)
    field_simp
  · rw [hBN, hcN]
  · rw [leadingCoeff, hBN, hcN]

lemma aeval_reverse {t : L} (ht0 : t ≠ 0) (f : ℚ[X]) :
    aeval t f = aeval t⁻¹ f.reverse * t⁻¹ ^ (-(f.natDegree : ℤ)) := by
  have : Invertible t := invertibleOfNonzero ht0
  have := eval₂_reverse_mul_pow (algebraMap ℚ L) t f
  rw [invOf_eq_inv] at this
  rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]
  exact this.symm

lemma transcendental_inv {t : L} (ht : Transcendental ℚ t) : Transcendental ℚ t⁻¹ := fun h ↦
  ht (by simpa using h.inv)

/-- The shift between the basis normal at `0` and the basis normal at infinity:
`⌈j d/n⌉ − ⌊j d₀/n⌋`. -/
def rr (n : ℕ) (d0 d : ℕ) (j : ℕ) : ℤ := al n (-(d : ℤ)) j 0 + al n d0 j 0

section Global

variable {t θ : L} {n : ℕ} (F0 : ℚ[X][X])

lemma eq_of_root (hF0 : F0.Monic) (hdegF : F0.natDegree = n) (hroot : ev t θ F0 = 0) :
    θ ^ n + ∑ i ∈ Finset.range n, aeval t (F0.coeff i) * θ ^ i = 0 := by
  rw [ev_eq_sum t θ F0 (n := n + 1) (by omega), Finset.sum_range_succ] at hroot
  have h1 : F0.coeff n = 1 := by rw [← hdegF]; exact hF0.coeff_natDegree
  rw [h1, map_one, one_mul, add_comm] at hroot
  exact hroot

/-- `δ(θⁱ)` times a denominator `Dn ∈ (F₀, ∂F₀/∂Y)` is a combination of `1, …, θⁿ⁻¹` over
`ℚ[t]`. -/
lemma expand_fin (δ : Derivation ℤ L L) (hδ : δ t = t) (hn : 0 < n) (hF0 : F0.Monic)
    (hdegF : F0.natDegree = n) (hroot : ev t θ F0 = 0) (U V : ℚ[X][X]) (Dn : ℚ[X])
    (hUV : U * F0 + V * derivative F0 = C Dn) (i : ℕ) :
    ∃ Z : ℕ → ℚ[X], δ (θ ^ i) * aeval t Dn = ∑ j ∈ Finset.range n, aeval t (Z j) * θ ^ j := by
  have h1 : ev t θ V * ev t θ (derivative F0) = aeval t Dn := by
    have := congrArg (ev t θ) hUV
    rw [map_add, map_mul, map_mul, hroot, mul_zero, zero_add, ev_C] at this
    exact this
  have h2 : ev t θ (dcoef F0) + ev t θ (derivative F0) * δ θ = 0 := by
    rw [← deriv_ev δ hδ, hroot, map_zero]
  set Yi : ℚ[X][X] := monomial i (1 : ℚ[X]) with hYi
  have h4 : δ (θ ^ i) = ev t θ (derivative Yi) * δ θ := by
    have := deriv_ev δ hδ θ Yi
    rw [hYi, ev_monomial, dcoef_monomial, derivative_one, mul_zero, map_zero, map_zero, zero_add,
      map_one, one_mul] at this
    exact this
  set W : ℚ[X][X] := -(derivative Yi * (V * dcoef F0)) with hW
  have h5 : δ (θ ^ i) * aeval t Dn = ev t θ W := by
    rw [h4, ← h1, hW, map_neg, map_mul, map_mul]
    linear_combination (ev t θ (derivative Yi) * ev t θ V) * h2
  have hF1 : F0 ≠ 1 := fun h ↦ by rw [h, natDegree_one] at hdegF; omega
  have hdeg : (W %ₘ F0).natDegree < n := by
    rw [← hdegF]; exact natDegree_modByMonic_lt W hF0 hF1
  refine ⟨fun j ↦ (W %ₘ F0).coeff j, ?_⟩
  rw [h5, ← ev_eq_sum t θ _ hdeg]
  have hmd : W %ₘ F0 + F0 * (W /ₘ F0) = W := by
    exact modByMonic_add_div W F0
  have := congrArg (ev t θ) hmd
  rw [map_add, map_mul, hroot, zero_mul, add_zero] at this
  exact this.symm

set_option maxHeartbeats 3200000 in
-- a long assembly
/-- **The matrix of `δ = t d/dt` in the basis normal at `t = 0`, with its values at `0` and at
infinity** (see the header). -/
theorem global_matrix (ht : Transcendental ℚ t) (δ : Derivation ℤ L L) (hδ : δ t = t)
    (hn : 0 < n) (hF0 : F0.Monic) (hdegF : F0.natDegree = n) (hroot : ev t θ F0 = 0)
    (hind : ∀ c : ℕ → L, (∀ j, c j ∈ ℚ⟮t⟯) → ∑ j ∈ Finset.range n, c j * θ ^ j = 0 →
      ∀ j < n, c j = 0)
    (d0 d : ℕ) (ha0 : F0.coeff 0 ≠ 0) (hd0 : (F0.coeff 0).natTrailingDegree = d0)
    (hw0 : ∀ i, 0 < i → i < n → F0.coeff i = 0 ∨
      d0 * (n - i) < n * (F0.coeff i).natTrailingDegree)
    (hd : (F0.coeff 0).natDegree = d)
    (hw : ∀ i, 0 < i → i < n → F0.coeff i = 0 ∨ n * (F0.coeff i).natDegree < d * (n - i))
    (U V : ℚ[X][X]) (k : ℕ) (S1 : ℚ[X]) (hS1 : S1.coeff 0 ≠ 0)
    (hUV : U * F0 + V * derivative F0 = C (X ^ k * S1)) :
    ∃ Pm : ℕ → ℕ → ℚ[X],
      (∀ i < n, δ (bw t θ n d0 i) =
        ∑ j ∈ Finset.range n, aeval t (Pm i j) / aeval t S1 * bw t θ n d0 j) ∧
      (∀ i < n, ∀ j < n, j ≠ i → rho n d0 j ≤ rho n d0 i → (Pm i j).coeff 0 = 0) ∧
      (∀ i < n, (Pm i i).coeff 0 = ((rho n d0 i : ℚ) / n) * S1.coeff 0) ∧
      (∀ i < n, ∀ j < n, ∃ A B : ℚ[X], B ≠ 0 ∧ A.natDegree ≤ B.natDegree ∧
        t ^ (rr n d0 d j - rr n d0 d i) * (aeval t (Pm i j) / aeval t S1) -
            (if i = j then ((rr n d0 d i : ℤ) : L) else 0) = aeval t A / aeval t B ∧
        (j ≠ i → rho n (-(d : ℤ)) j ≤ rho n (-(d : ℤ)) i → A.coeff B.natDegree = 0) ∧
        (j = i → A.coeff B.natDegree = (-(rho n (-(d : ℤ)) i : ℚ) / n) * B.leadingCoeff)) := by
  classical
  have ht0 : t ≠ 0 := ht.ne_zero
  have hti : Transcendental ℚ t⁻¹ := transcendental_inv ht
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have heq := eq_of_root F0 hF0 hdegF hroot
  set Dn : ℚ[X] := X ^ k * S1 with hDn
  have hDn0 : Dn ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_zero_of_coeff_zero hS1)
  have hDnt : aeval t Dn ≠ 0 := aeval_ne_zero_of_transc ht hDn0
  have hS1t : aeval t S1 ≠ 0 := aeval_ne_zero_of_transc ht (ne_zero_of_coeff_zero hS1)
  have hDnv : aeval t Dn = t ^ k * aeval t S1 := by simp [hDn]
  choose Z hZ using expand_fin F0 δ hδ hn hF0 hdegF hroot U V Dn hUV
  -- the matrix of the powers of `θ`
  have hpow : ∀ i, δ (θ ^ i) = ∑ j ∈ Finset.range n, aeval t (Z i j) / aeval t Dn * θ ^ j := by
    intro i
    rw [eq_div_of_mul_eq hDnt (hZ i), Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hθexp : δ θ = ∑ j ∈ Finset.range n, aeval t (Z 1 j) / aeval t Dn * θ ^ j := by
    have := hpow 1; rwa [pow_one] at this
  -- comparison of coefficients
  have hcmp : ∀ c c' : ℕ → L, (∀ j, c j ∈ ℚ⟮t⟯) → (∀ j, c' j ∈ ℚ⟮t⟯) →
      ∑ j ∈ Finset.range n, c j * θ ^ j = ∑ j ∈ Finset.range n, c' j * θ ^ j →
      ∀ j < n, c j = c' j := by
    intro c c' hc hc' hs j hj
    have := hind (fun j ↦ c j - c' j) (fun j ↦ sub_mem (hc j) (hc' j))
      (by simp only [sub_mul, Finset.sum_sub_distrib]; rw [hs, sub_self]) j hj
    exact sub_eq_zero.mp this
  -- the place `t = 0`
  obtain ⟨G, hG, hGc⟩ := X_pow_trailing (F0.coeff 0)
  have hQ0 : ∃ (kk : ℕ → ℤ) (c : ℕ → L), (∀ j, c j ∈ Reg t ht) ∧
      δ θ = ∑ j ∈ Finset.range n, c j * (t ^ kk j * θ ^ j) := by
    choose kk cc hcc hcc' using fun j ↦ rat_reg_zero ht (Z 1 j) Dn hDn0
    exact ⟨kk, cc, hcc, by
      rw [hθexp]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcc' j]; ring⟩
  have loc0 : ∀ i : Fin n, _ := fun i ↦
    local_matrix ht δ 1 (by simpa using hδ) hn (d0 : ℤ) θ (fun i ↦ aeval t (F0.coeff i)) heq G
      (hGc ha0) (by
        show aeval t (F0.coeff 0) = aeval t G * t ^ (d0 : ℤ)
        conv_lhs => rw [hG]
        rw [hd0, map_mul, map_pow, aeval_X, zpow_natCast]; ring)
      (fun i h0 hin ↦ by
        rcases hw0 i h0 hin with hz | hlt
        · refine ⟨d0 + 1, 0, by simp [hz], ?_⟩
          have : (0 : ℤ) ≤ (d0 : ℤ) * i := by positivity
          have : (0 : ℤ) ≤ (n : ℤ) * d0 := by positivity
          nlinarith
        · obtain ⟨H, hH, -⟩ := X_pow_trailing (F0.coeff i)
          refine ⟨((F0.coeff i).natTrailingDegree : ℕ), H, ?_, ?_⟩
          · show aeval t (F0.coeff i) = aeval t H * t ^ (((F0.coeff i).natTrailingDegree : ℕ) : ℤ)
            conv_lhs => rw [hH]
            rw [map_mul, map_pow, aeval_X, zpow_natCast]; ring
          · have h1 := (Nat.cast_lt (α := ℤ)).mpr hlt
            push_cast [Nat.cast_sub hin.le] at h1
            linarith [mul_sub (d0 : ℤ) (n : ℤ) (i : ℤ)]) hQ0 i i.2
  choose A0 B0 hB0 hsum0 hoff0 hdiag0 using loc0
  -- the place `t = ∞`
  have hδτ : δ t⁻¹ = ((-1 : ℤ) : L) * t⁻¹ := by
    rw [Derivation.leibniz_inv, hδ, smul_eq_mul]
    push_cast
    field_simp
  have hQi : ∃ (kk : ℕ → ℤ) (c : ℕ → L), (∀ j, c j ∈ Reg t⁻¹ hti) ∧
      δ θ = ∑ j ∈ Finset.range n, c j * (t⁻¹ ^ kk j * θ ^ j) := by
    choose kk cc hcc hcc' using fun j ↦ rat_reg_inf ht hti (Z 1 j) Dn hDn0
    exact ⟨kk, cc, hcc, by
      rw [hθexp]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcc' j]; ring⟩
  have hlead : (F0.coeff 0).reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr ha0
  have loci : ∀ i : Fin n, _ := fun i ↦
    local_matrix hti δ (-1) hδτ hn (-(d : ℤ)) θ (fun i ↦ aeval t (F0.coeff i)) heq
      (F0.coeff 0).reverse hlead (by
        show aeval t (F0.coeff 0) = _
        rw [aeval_reverse ht0, hd])
      (fun i h0 hin ↦ by
        rcases hw i h0 hin with hz | hlt
        · refine ⟨1, 0, by simp [hz], ?_⟩
          have h1 : (d : ℤ) * i ≤ d * n :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hin.le) (Int.natCast_nonneg d)
          have h2 : (0 : ℤ) ≤ (n : ℤ) * d := by positivity
          nlinarith
        · refine ⟨-((F0.coeff i).natDegree : ℤ), (F0.coeff i).reverse, aeval_reverse ht0 _, ?_⟩
          have h1 := (Nat.cast_lt (α := ℤ)).mpr hlt
          push_cast [Nat.cast_sub hin.le] at h1
          linarith [mul_sub (d : ℤ) (n : ℤ) (i : ℤ)]) hQi i i.2
  choose Ai Bi hBi hsumi hoffi hdiagi using loci
  -- the coefficients in the powers of `θ`
  set q : ℕ → ℕ → L := fun i j ↦ aeval t (Z i j) / aeval t Dn with hq
  have hqm : ∀ i j, q i j ∈ ℚ⟮t⟯ := fun i j ↦ ratfun_mem_adj t _ _
  have hE0 : ∀ (i : Fin n) (j : ℕ), j < n →
      aeval t (A0 i j) / aeval t (B0 i j) * t ^ al n (d0 : ℤ) j 0 =
        (if j = (i : ℕ) then (al n (d0 : ℤ) i 0 : L) * t ^ al n (d0 : ℤ) i 0 else 0) +
          t ^ al n (d0 : ℤ) i 0 * q i j := by
    intro i
    refine hcmp _ _ (fun j ↦ mul_mem (ratfun_mem_adj t _ _) (zpow_mem_adj t _))
      (fun j ↦ add_mem (by
        split_ifs
        · exact mul_mem (intCast_mem _ _) (zpow_mem_adj t _)
        · exact zero_mem _) (mul_mem (zpow_mem_adj t _) (hqm i j))) ?_
    have h1 := hsum0 i
    unfold bw at h1
    rw [Derivation.leibniz, deriv_zpow_pi δ 1 ht0 (by simpa using hδ), hpow, smul_eq_mul,
      smul_eq_mul] at h1
    have h2 : ∑ j ∈ Finset.range n, aeval t (A0 i j) / aeval t (B0 i j) * t ^ al n (d0 : ℤ) j 0 *
        θ ^ j = ∑ j ∈ Finset.range n, aeval t (A0 i j) / aeval t (B0 i j) *
          (t ^ al n (d0 : ℤ) j 0 * θ ^ j) := Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, ← h1]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.range n) (i : ℕ)]
    simp only [Finset.mem_range, i.2, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · push_cast; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by simp only [hq]; ring
  have hEi : ∀ (i : Fin n) (j : ℕ), j < n →
      aeval t⁻¹ (Ai i j) / aeval t⁻¹ (Bi i j) * t⁻¹ ^ al n (-(d : ℤ)) j 0 =
        (if j = (i : ℕ) then -(al n (-(d : ℤ)) i 0 : L) * t⁻¹ ^ al n (-(d : ℤ)) i 0 else 0) +
          t⁻¹ ^ al n (-(d : ℤ)) i 0 * q i j := by
    intro i
    have hinvm : ∀ a : ℤ, t⁻¹ ^ a ∈ ℚ⟮t⟯ := fun a ↦ by rw [inv_zpow']; exact zpow_mem_adj t _
    have hrm : ∀ A B : ℚ[X], aeval t⁻¹ A / aeval t⁻¹ B ∈ ℚ⟮t⟯ := fun A B ↦ by
      have h : ∀ f : ℚ[X], aeval t⁻¹ f ∈ ℚ⟮t⟯ := fun f ↦ by
        rw [aeval_eq_sum_range]
        exact sum_mem fun i _ ↦ by
          rw [Algebra.smul_def]
          exact mul_mem (IntermediateField.algebraMap_mem _ _)
            (pow_mem (inv_mem (mem_adjoin_simple_self ℚ t)) _)
      exact div_mem (h A) (h B)
    refine hcmp _ _ (fun j ↦ mul_mem (hrm _ _) (hinvm _))
      (fun j ↦ add_mem (by
        split_ifs
        · exact mul_mem (neg_mem (intCast_mem _ _)) (hinvm _)
        · exact zero_mem _) (mul_mem (hinvm _) (hqm i j))) ?_
    have h1 := hsumi i
    unfold bw at h1
    rw [Derivation.leibniz, deriv_zpow_pi δ (-1) (inv_ne_zero ht0) hδτ, hpow, smul_eq_mul,
      smul_eq_mul] at h1
    have h2 : ∑ j ∈ Finset.range n, aeval t⁻¹ (Ai i j) / aeval t⁻¹ (Bi i j) *
        t⁻¹ ^ al n (-(d : ℤ)) j 0 * θ ^ j = ∑ j ∈ Finset.range n,
          aeval t⁻¹ (Ai i j) / aeval t⁻¹ (Bi i j) * (t⁻¹ ^ al n (-(d : ℤ)) j 0 * θ ^ j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, ← h1]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.range n) (i : ℕ)]
    simp only [Finset.mem_range, i.2, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · push_cast; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by simp only [hq]; ring
  -- the numerators over `S₁`
  have hPm : ∀ (i : Fin n) (j : ℕ), ∃ Pm : ℚ[X], j < n → A0 i j * S1 = B0 i j * Pm := by
    intro i j
    by_cases hj : j < n
    swap
    · exact ⟨0, fun h ↦ absurd h hj⟩
    have hE := hE0 i j hj
    set u : ℤ := al n (d0 : ℤ) j 0 - al n (d0 : ℤ) i 0 + k with hu
    set w : ℕ := (-u).toNat with hw'
    set E : ℕ := (u + w).toNat with hE'
    have hEw : (E : ℤ) = u + w := by omega
    set c : ℚ := if j = (i : ℕ) then ((al n (d0 : ℤ) i 0 : ℤ) : ℚ) else 0 with hc
    have hpoly : A0 i j * S1 * X ^ E = B0 i j * ((C c * X ^ k * S1 + Z i j) * X ^ w) := by
      apply transcendental_iff_injective.mp ht
      simp only [map_mul, map_add, map_pow, aeval_X, aeval_C, eq_ratCast]
      set x : L := t ^ al n (d0 : ℤ) i 0 with hx
      have hx0 : x ≠ 0 := zpow_ne_zero _ ht0
      have hb : aeval t (B0 i j) ≠ 0 :=
        aeval_ne_zero_of_transc ht (ne_zero_of_coeff_zero (hB0 i j))
      have hy : t ^ al n (d0 : ℤ) j 0 = x * t ^ E / (t ^ w * t ^ k) := by
        rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ ht0)), hx,
          ← zpow_natCast t E, ← zpow_natCast t w, ← zpow_natCast t k, ← zpow_add₀ ht0,
          ← zpow_add₀ ht0, ← zpow_add₀ ht0]
        congr 1
        omega
      have hcL : (if j = (i : ℕ) then (al n (d0 : ℤ) i 0 : L) * x else 0) = (c : L) * x := by
        simp only [hc]
        split_ifs <;> simp
      rw [hy, hcL] at hE
      simp only [hq, hDnv] at hE
      have e1 : aeval t (A0 i j) / aeval t (B0 i j) * (x * t ^ E / (t ^ w * t ^ k)) =
          aeval t (A0 i j) * t ^ E * x / (aeval t (B0 i j) * t ^ w * t ^ k) := by
        field_simp
      have e2 : (c : L) * x + x * (aeval t (Z i j) / (t ^ k * aeval t S1)) =
          ((c : L) * t ^ k * aeval t S1 + aeval t (Z i j)) * x / (t ^ k * aeval t S1) := by
        field_simp
      rw [e1, e2, div_eq_div_iff (mul_ne_zero (mul_ne_zero hb (pow_ne_zero _ ht0))
        (pow_ne_zero _ ht0)) (mul_ne_zero (pow_ne_zero _ ht0) hS1t)] at hE
      have hc0 : x * t ^ k ≠ 0 := mul_ne_zero hx0 (pow_ne_zero _ ht0)
      apply mul_left_cancel₀ hc0
      linear_combination hE
    obtain ⟨Pm, h⟩ := clear_pow _ _ _ _ E (hB0 i j) hpoly
    exact ⟨Pm, fun _ ↦ h⟩
  choose Pm' hPm' using hPm
  have hm0 : ∀ (i : Fin n) (j : ℕ), j < n →
      aeval t (A0 i j) / aeval t (B0 i j) = aeval t (Pm' i j) / aeval t S1 := by
    intro i j hj
    rw [div_eq_div_iff (aeval_ne_zero_of_transc ht (ne_zero_of_coeff_zero (hB0 i j))) hS1t]
    have := congrArg (aeval t) (hPm' i j hj)
    simp only [map_mul] at this
    linear_combination this
  have hv : ∀ (i : Fin n) (j : ℕ), j < n →
      (A0 i j).coeff 0 * S1.coeff 0 = (B0 i j).coeff 0 * (Pm' i j).coeff 0 := by
    intro i j hj
    have := congrArg (fun p : ℚ[X] ↦ p.coeff 0) (hPm' i j hj)
    simpa [mul_coeff_zero] using this
  refine ⟨fun i j ↦ if h : i < n then Pm' ⟨i, h⟩ j else 0, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_true]
    rw [hsum0 ⟨i, hi⟩]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hm0 ⟨i, hi⟩ j (Finset.mem_range.mp hj)]
  · intro i hi j hj hji hρ
    simp only [hi, dite_true]
    have h1 := hoff0 ⟨i, hi⟩ j hj hji hρ
    have h2 := hv ⟨i, hi⟩ j hj
    rw [h1, zero_mul] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (hB0 _ _)
  · intro i hi
    simp only [hi, dite_true]
    have h1 := hdiag0 ⟨i, hi⟩
    have h2 := hv ⟨i, hi⟩ i hi
    rw [h1] at h2
    push_cast at h2
    apply mul_left_cancel₀ (hB0 ⟨i, hi⟩ i)
    linear_combination -h2
  · intro i hi j hj
    obtain ⟨A, B, hBne, hdeg, hval, hcA, hlB⟩ :=
      reg_inf_to_poly ht0 (Ai ⟨i, hi⟩ j) (Bi ⟨i, hi⟩ j) (hBi _ _)
    refine ⟨A, B, hBne, hdeg, ?_, ?_, ?_⟩
    · rw [← hval]
      simp only [hi, dite_true]
      rw [← hm0 ⟨i, hi⟩ j hj]
      have e0 := hE0 ⟨i, hi⟩ j hj
      have ei := hEi ⟨i, hi⟩ j hj
      simp only [inv_zpow] at ei
      set m0 : L := aeval t (A0 ⟨i, hi⟩ j) / aeval t (B0 ⟨i, hi⟩ j) with hm0'
      set mi : L := aeval t⁻¹ (Ai ⟨i, hi⟩ j) / aeval t⁻¹ (Bi ⟨i, hi⟩ j) with hmi'
      set x0i : L := t ^ al n (d0 : ℤ) i 0 with hx0i
      set x0j : L := t ^ al n (d0 : ℤ) j 0 with hx0j
      set yi : L := t ^ al n (-(d : ℤ)) i 0 with hyi
      set yj : L := t ^ al n (-(d : ℤ)) j 0 with hyj
      have nx0i : x0i ≠ 0 := zpow_ne_zero _ ht0
      have nx0j : x0j ≠ 0 := zpow_ne_zero _ ht0
      have nyi : yi ≠ 0 := zpow_ne_zero _ ht0
      have nyj : yj ≠ 0 := zpow_ne_zero _ ht0
      have hz : t ^ (rr n d0 d j - rr n d0 d i) = yj * x0j / (yi * x0i) := by
        unfold rr
        rw [zpow_sub₀ ht0, zpow_add₀ ht0, zpow_add₀ ht0]
      by_cases hji : j = i
      · subst hji
        simp only [ite_true] at e0 ei
        have h0 : m0 = (al n (d0 : ℤ) j 0 : L) + q j j := by
          apply mul_right_cancel₀ nx0j
          linear_combination e0
        have hI : mi = -(al n (-(d : ℤ)) j 0 : L) + q j j := by
          apply mul_right_cancel₀ (inv_ne_zero nyj)
          linear_combination ei
        rw [h0, hI, sub_self, zpow_zero]
        simp only [ite_true]
        unfold rr
        push_cast
        ring
      · have hij : ¬ i = j := fun h ↦ hji h.symm
        simp only [hji, ite_false, zero_add] at e0 ei
        simp only [hij, ite_false, sub_zero]
        have hI' : mi * yi = q i j * yj := by
          calc mi * yi = (mi * yj⁻¹) * (yi * yj) := by field_simp
            _ = (yi⁻¹ * q i j) * (yi * yj) := by rw [ei]
            _ = q i j * yj := by field_simp
        rw [hz, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero nyi nx0i)]
        linear_combination yj * e0 - x0i * hI'
    · intro hji hρ
      rw [hcA]
      exact hoffi ⟨i, hi⟩ j hj hji hρ
    · intro hji
      subst hji
      rw [hcA, hlB, hdiagi ⟨j, hj⟩]
      push_cast
      ring

end Global

end RTB.Lat253
