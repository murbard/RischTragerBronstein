import RischTragerBronstein.Mixed.Lattice253

/-!
# (a253) The functions regular at `p = 0`, and the local matrix of a derivation

`Reg p`: the subring of `L` of the `A(p)/B(p)`, `A, B ∈ ℚ[X]`, `B(0) ≠ 0`, for `p`
transcendental over `ℚ`. With a derivation `δ p = s p` it satisfies `δ (Reg p) ⊆ p · Reg p`, so
`Mixed/Lattice253.lean` applies:

* **`local_matrix`**: for `θⁿ + ∑ aᵢ θⁱ = 0` whose coefficients have the one-segment shape in
  `p` (`a₀ = G(p) pᵉ`, `G(0) ≠ 0`; `aᵢ = Hᵢ(p) p^{mᵢ}`, `n mᵢ + e i > n e`) and `δ θ` a
  combination of the `θʲ` with coefficients in `Reg p [1/p]`, the matrix of `δ` in the basis
  `wⱼ = p^{−⌊e j/n⌋} θʲ` is `(Aᵢⱼ(p)/Bᵢⱼ(p))` with `Bᵢⱼ(0) ≠ 0`, `Aᵢⱼ(0) = 0` for `j ≠ i`,
  `ρⱼ ≤ ρᵢ`, and `Aᵢᵢ(0) = (s ρᵢ/n) Bᵢᵢ(0)`.
* `rat_reg_zero`, `rat_reg_inf`: every `A(t)/B(t)`, `B ≠ 0`, is `c tᵏ` with `c ∈ Reg t`, and
  `c t⁻ᵏ` with `c ∈ Reg t⁻¹`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial

set_option linter.unusedSectionVars false

namespace RTB.Lat253

variable {L : Type*} [Field L] [CharZero L]

lemma aeval_ne_zero_of_transc {p : L} (hp : Transcendental ℚ p) {B : ℚ[X]} (hB : B ≠ 0) :
    aeval p B ≠ 0 := fun h ↦ hB ((transcendental_iff.mp hp) B h)

lemma ne_zero_of_coeff_zero {B : ℚ[X]} (hB : B.coeff 0 ≠ 0) : B ≠ 0 := fun h ↦ hB (by rw [h]; simp)

/-- **The rational functions of `p` regular at `p = 0`.** -/
def Reg (p : L) (hp : Transcendental ℚ p) : Subring L where
  carrier := {z | ∃ A B : ℚ[X], B.coeff 0 ≠ 0 ∧ z = aeval p A / aeval p B}
  mul_mem' := by
    rintro _ _ ⟨A, B, hB, rfl⟩ ⟨A', B', hB', rfl⟩
    exact ⟨A * A', B * B', by rw [mul_coeff_zero]; exact mul_ne_zero hB hB',
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨A, B, hB, rfl⟩ ⟨A', B', hB', rfl⟩
    refine ⟨A * B' + B * A', B * B', by rw [mul_coeff_zero]; exact mul_ne_zero hB hB', ?_⟩
    rw [div_add_div _ _ (aeval_ne_zero_of_transc hp (ne_zero_of_coeff_zero hB))
      (aeval_ne_zero_of_transc hp (ne_zero_of_coeff_zero hB'))]
    simp only [map_add, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨A, B, hB, rfl⟩
    exact ⟨-A, B, hB, by rw [map_neg, neg_div]⟩

lemma mem_Reg {p : L} {hp : Transcendental ℚ p} {z : L} :
    z ∈ Reg p hp ↔ ∃ A B : ℚ[X], B.coeff 0 ≠ 0 ∧ z = aeval p A / aeval p B := Iff.rfl

lemma aeval_mem_Reg {p : L} (hp : Transcendental ℚ p) (A : ℚ[X]) : aeval p A ∈ Reg p hp :=
  ⟨A, 1, by simp, by simp⟩

lemma inv_aeval_mem_Reg {p : L} (hp : Transcendental ℚ p) {B : ℚ[X]} (hB : B.coeff 0 ≠ 0) :
    (aeval p B)⁻¹ ∈ Reg p hp := ⟨1, B, hB, by simp⟩

lemma self_mem_Reg {p : L} (hp : Transcendental ℚ p) : p ∈ Reg p hp := by
  simpa using aeval_mem_Reg hp X

lemma natInv_mem_Reg {p : L} (hp : Transcendental ℚ p) (n : ℕ) : (n : L)⁻¹ ∈ Reg p hp := by
  have := aeval_mem_Reg hp (C ((n : ℚ)⁻¹))
  simpa using this

/-- An element of `Reg p` with its value at `0`. -/
lemma Reg_add_mul {p : L} (hp : Transcendental ℚ p) (q : ℚ) {r : L} (hr : r ∈ Reg p hp) :
    ∃ A B : ℚ[X], B.coeff 0 ≠ 0 ∧ (q : L) + p * r = aeval p A / aeval p B ∧
      A.coeff 0 = q * B.coeff 0 := by
  obtain ⟨A, B, hB, rfl⟩ := hr
  refine ⟨C q * B + X * A, B, hB, ?_, by simp⟩
  have hB0 := aeval_ne_zero_of_transc hp (ne_zero_of_coeff_zero hB)
  simp only [map_add, map_mul, aeval_C, aeval_X, eq_ratCast]
  field_simp

section Deriv

variable (δ : Derivation ℤ L L)

lemma deriv_ratCast (q : ℚ) : δ (q : L) = 0 := by
  have hd : ((q.den : ℕ) : L) ≠ 0 := by exact_mod_cast q.den_nz
  have h : (q : L) * (q.den : L) = (q.num : L) := by
    have := Rat.mul_den_eq_num q
    exact_mod_cast congrArg (fun r : ℚ ↦ (r : L)) this
  have h2 := congrArg δ h
  rw [Derivation.leibniz, Derivation.map_natCast, Derivation.map_intCast, smul_zero, zero_add,
    smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hd

lemma deriv_aeval (p : L) (A : ℚ[X]) : δ (aeval p A) = aeval p (derivative A) * δ p := by
  induction A using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, derivative_add, map_add, add_mul]
  | monomial k q =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, eq_ratCast, eq_ratCast, deriv_ratCast, smul_zero, add_zero,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

/-- **`δ (Reg p) ⊆ p · Reg p`** when `δ p = s p`. -/
lemma deriv_Reg {p : L} (hp : Transcendental ℚ p) (s : ℤ) (hδ : δ p = s * p) :
    ∀ r ∈ Reg p hp, ∃ r' ∈ Reg p hp, δ r = p * r' := by
  rintro _ ⟨A, B, hB, rfl⟩
  have hB0 := aeval_ne_zero_of_transc hp (ne_zero_of_coeff_zero hB)
  refine ⟨aeval p (C (s : ℚ) * (derivative A * B - A * derivative B)) / aeval p (B * B),
    ⟨_, _, by rw [mul_coeff_zero]; exact mul_ne_zero hB hB, rfl⟩, ?_⟩
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, deriv_aeval, deriv_aeval, hδ]
  simp only [smul_eq_mul, map_mul, map_sub, aeval_C, eq_ratCast, Rat.cast_intCast]
  field_simp
  ring

end Deriv

/-- A lower bound of finitely many integers. -/
lemma exists_lower (n : ℕ) (f : ℕ → ℤ) : ∃ K : ℤ, ∀ j < n, K ≤ f j := by
  induction n with
  | zero => exact ⟨0, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨min K (f n), fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact le_trans (min_le_left _ _) (hK j h)
    · exact min_le_right _ _

/-- **The local matrix of `δ`** in the basis `wⱼ = p^{−⌊e j/n⌋} θʲ`. -/
theorem local_matrix {p : L} (hp : Transcendental ℚ p) (δ : Derivation ℤ L L) (s : ℤ)
    (hδ : δ p = s * p) {n : ℕ} (hn : 0 < n) (e : ℤ) (θ : L)
    (a : ℕ → L) (heq : θ ^ n + ∑ i ∈ Finset.range n, a i * θ ^ i = 0)
    (G : ℚ[X]) (hG : G.coeff 0 ≠ 0) (ha0 : a 0 = aeval p G * p ^ e)
    (ha : ∀ i, 0 < i → i < n → ∃ (m : ℤ) (H : ℚ[X]), a i = aeval p H * p ^ m ∧
      n * e + 1 ≤ n * m + e * i)
    (hQ : ∃ (k : ℕ → ℤ) (c : ℕ → L), (∀ j, c j ∈ Reg p hp) ∧
      δ θ = ∑ j ∈ Finset.range n, c j * (p ^ k j * θ ^ j))
    (i : ℕ) (hi : i < n) :
    ∃ A B : ℕ → ℚ[X], (∀ j, (B j).coeff 0 ≠ 0) ∧
      δ (bw p θ n e i) = ∑ j ∈ Finset.range n, aeval p (A j) / aeval p (B j) * bw p θ n e j ∧
      (∀ j, j < n → j ≠ i → rho n e j ≤ rho n e i → (A j).coeff 0 = 0) ∧
      (A i).coeff 0 = ((s : ℚ) * rho n e i / n) * (B i).coeff 0 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpR := self_mem_Reg hp
  have hG0 := aeval_ne_zero_of_transc hp (ne_zero_of_coeff_zero hG)
  have ha' : ∀ i, 0 < i → i < n → ∃ (m : ℤ) (r : L), r ∈ Reg p hp ∧ a i = r * p ^ m ∧
      n * e + 1 ≤ n * m + e * i := fun i h0 hin ↦ by
    obtain ⟨m, H, hH, hw⟩ := ha i h0 hin
    exact ⟨m, _, aeval_mem_Reg hp H, hH, hw⟩
  have hθn : θ ^ n ∈ Lam (Reg p hp) p θ n e (n * e) := by
    refine theta_pow_n_mem hn hp0 hpR a heq fun i hi ↦ ?_
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      exact ⟨e, _, aeval_mem_Reg hp G, ha0, by simp⟩
    · obtain ⟨m, r, hr, hai, hw⟩ := ha' i h0 hi
      exact ⟨m, r, hr, hai, by linarith⟩
  have hQ' : ∃ k0, δ θ ∈ Lam (Reg p hp) p θ n e k0 := by
    obtain ⟨k, c, hc, hd⟩ := hQ
    obtain ⟨K, hK⟩ := exists_lower n fun j ↦ n * k j + e * j
    refine ⟨K, ?_⟩
    rw [hd]
    exact Submodule.sum_mem _ fun j hj ↦
      Lam_rmul (hc j) (Lam_gen hn hp0 hpR (Finset.mem_range.mp hj) (hK j (Finset.mem_range.mp hj)))
  have hres := resid_theta δ s hn hp0 hpR (natInv_mem_Reg hp n) hδ (deriv_Reg δ hp s hδ) a heq
    (aeval p G) (aeval_mem_Reg hp G) (inv_aeval_mem_Reg hp hG) hG0 ha0 ha' hQ'
  obtain ⟨c, hc, hsum, hoff, r, hr, hdiag⟩ :=
    resid_basis δ s hn hp0 hpR (natInv_mem_Reg hp n) hδ hθn hres i hi
  -- polynomial forms of the coefficients
  have hex : ∀ j, ∃ AB : ℚ[X] × ℚ[X], AB.2.coeff 0 ≠ 0 ∧ c j = aeval p AB.1 / aeval p AB.2 ∧
      (j < n → j ≠ i → rho n e j ≤ rho n e i → AB.1.coeff 0 = 0) ∧
      (j = i → AB.1.coeff 0 = ((s : ℚ) * rho n e i / n) * AB.2.coeff 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      obtain ⟨A, B, hB, hAB, h0⟩ := Reg_add_mul hp ((s : ℚ) * rho n e j / n) hr
      refine ⟨(A, B), hB, ?_, fun _ h _ ↦ absurd rfl h, fun _ ↦ h0⟩
      rw [hdiag, ← hAB]
      push_cast
      ring
    · by_cases hcond : j < n ∧ rho n e j ≤ rho n e i
      · obtain ⟨r', hr', hcj⟩ := hoff j hcond.1 hji hcond.2
        obtain ⟨A, B, hB, hAB, h0⟩ := Reg_add_mul hp 0 hr'
        refine ⟨(A, B), hB, ?_, fun _ _ _ ↦ by simpa using h0, fun h ↦ absurd h hji⟩
        rw [hcj, ← hAB]
        simp
      · obtain ⟨A, B, hB, hAB⟩ := hc j
        exact ⟨(A, B), hB, hAB, fun h1 _ h3 ↦ absurd ⟨h1, h3⟩ hcond, fun h ↦ absurd h hji⟩
  choose AB hB hAB hoff' hdiag' using hex
  refine ⟨fun j ↦ (AB j).1, fun j ↦ (AB j).2, hB, ?_, hoff', hdiag' i rfl⟩
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hAB j]

/-- Every `A(t)/B(t)`, `B ≠ 0`, is `c tᵏ` with `c` regular at `t = 0`. -/
lemma rat_reg_zero {t : L} (ht : Transcendental ℚ t) (A B : ℚ[X]) (hB : B ≠ 0) :
    ∃ (k : ℤ) (c : L), c ∈ Reg t ht ∧ aeval t A / aeval t B = c * t ^ k := by
  obtain ⟨B1, hB1, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB 0
  have hB10 : B1.coeff 0 ≠ 0 := by
    intro h0
    apply hnd
    rw [C_0, sub_zero]
    exact X_dvd_iff.mpr h0
  have ht0 : t ≠ 0 := ht.ne_zero
  have hB1t := aeval_ne_zero_of_transc ht (ne_zero_of_coeff_zero hB10)
  refine ⟨-(rootMultiplicity 0 B : ℤ), aeval t A / aeval t B1, ⟨A, B1, hB10, rfl⟩, ?_⟩
  nth_rewrite 1 [hB1]
  rw [C_0, sub_zero, map_mul, map_pow, aeval_X, zpow_neg, zpow_natCast]
  field_simp

/-- Every `A(t)/B(t)`, `B ≠ 0`, is `c t⁻ᵏ` with `c` regular at `t = ∞`. -/
lemma rat_reg_inf {t : L} (ht : Transcendental ℚ t) (hti : Transcendental ℚ t⁻¹) (A B : ℚ[X])
    (hB : B ≠ 0) :
    ∃ (k : ℤ) (c : L), c ∈ Reg t⁻¹ hti ∧ aeval t A / aeval t B = c * t⁻¹ ^ k := by
  have ht0 : t ≠ 0 := ht.ne_zero
  have hrev : ∀ f : ℚ[X], aeval t f = aeval t⁻¹ f.reverse * t ^ f.natDegree := fun f ↦ by
    haveI : Invertible t := invertibleOfNonzero ht0
    have := eval₂_reverse_mul_pow (algebraMap ℚ L) t f
    rw [invOf_eq_inv] at this
    exact this.symm
  have hrB : B.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hB
  have hBt := aeval_ne_zero_of_transc hti (ne_zero_of_coeff_zero hrB)
  refine ⟨(B.natDegree : ℤ) - A.natDegree, aeval t⁻¹ A.reverse / aeval t⁻¹ B.reverse,
    ⟨_, _, hrB, rfl⟩, ?_⟩
  rw [hrev A, hrev B, zpow_sub₀ (inv_ne_zero ht0), zpow_natCast, zpow_natCast, inv_pow, inv_pow]
  field_simp

end RTB.Lat253
