import RischTragerBronstein.Mixed.AsinRSCore
import RischTragerBronstein.Mixed.AsinS3Core

/-!
# A quadratic pole in the top primitive: the residue at `t² + a`

#1233 of the arcsine cluster: `(−(x + 1) log(2x + 2)/√(4 − x²) + θ₂)/(x θ₃² + θ₂²)` (`θ_k = asin(x/k)`).
In the tower `F ⊂ F(ℓ) ⊂ F(ℓ)(b) ⊂ F(ℓ)(b)(t)` (`F = C(w, y)` the curve after the first conic read on a
line, `ℓ` a logarithm with `ℓ′ ∈ C(w)`, `b`, `t` the two arcsines), the integrand is
`P(t) + (β₁ t + β₀)/(t² + a)` with `a, β₀, β₁ ∈ F(ℓ)(b)`.

* **`quad_residue`** (generic base `F₀`, `t` a primitive transcendental over `F₀`, no new constants):
  a Liouville form of `A(t) + (β₁ t + β₀)/(t² + a)` with `Δ = 4η²a + a′² ≠ 0` gives `ρ₀′ = 0` for
  `ρ₀ = (2ηaβ₁ + a′β₀)/Δ`: the residue polynomial is `r = ρ₁ X + ρ₀` (`r · (a′ + 2ηX) ≡ β₁X + β₀`
  modulo `X² + a`), and `X² + a ∣ T(r, X² + a) ≡ 2ρ₀′ X − 2ρ₁′a − ρ₁a′`, a polynomial of degree `≤ 1`.
* **`qr_not_elem`**: the tower (`ℓ` over `F` by its even derivative, `b` over `F(ℓ)`, `t` over
  `F(ℓ)(b)` by the even and odd certificates of `tp_not_elem`, with the even derivatives of `θ_e` and
  `ℓ` over one squarefree denominator and not proportional), `quad_residue` over `F(ℓ)(b)`; then
  `N = κ Δ` with `κ` a constant, `N = 2η_t a β₁ + a′β₀ = ∑ n_k bᵏ`, `Δ = ∑ d_k bᵏ` (`n_k, d_k ∈
  C(w, y, ℓ)`): the coefficient `n_{k₀}` of a power absent from `Δ` vanishes (`b` transcendental), while
  it is a polynomial in `ℓ` with a nonzero coefficient `b₀ + b₁ y` (`ℓ` transcendental, `y ∉ C(w)`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni.QRC

open Curves Curves.MT Curves.MT.Front CPoly Sup Biquad

universe u

section Top

variable {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  [Differential F] [Differential K] [DifferentialAlgebra F K]

/-- **The residue at `t² + a`** of `A(t) + (β₁ t + β₀)/(t² + a)`: a Liouville form in `F₀(t)` gives
`((2ηaβ₁ + a′β₀)/(4η²a + a′²))′ = 0`. -/
theorem quad_residue (t : K) (htr : Transcendental F t) (η : F) (ht : t′ = algebraMap F K η)
    (hconst : ∀ z ∈ F⟮t⟯, z′ = 0 → z ∈ Set.range (algebraMap F K))
    (a β1 β0 : F) (A : F[X]) (hΔ : 4 * η ^ 2 * a + a′ ^ 2 ≠ 0)
    {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → K) (hu : ∀ i ∈ s, u i ∈ F⟮t⟯ ∧ u i ≠ 0)
    (hc : ∀ i ∈ s, (c i)′ = 0) (v : K) (hv : v ∈ F⟮t⟯)
    (heq : aeval t A + (algebraMap F K β1 * t + algebraMap F K β0) / (t ^ 2 + algebraMap F K a) =
      ∑ i ∈ s, algebraMap F K (c i) * logDeriv (u i) + v′) :
    ((2 * η * a * β1 + a′ * β0) / (4 * η ^ 2 * a + a′ ^ 2))′ = 0 := by
  classical
  set Δ := 4 * η ^ 2 * a + a′ ^ 2 with hΔdef
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hΔ
    rw [hΔdef, map_zero]
    ring
  set r1 := (a′ * β1 - 2 * η * β0) / Δ with hr1
  set r0 := (2 * η * a * β1 + a′ * β0) / Δ with hr0
  have e1 : β1 = r1 * a′ + 2 * η * r0 := by
    rw [hr1, hr0]
    field_simp
    rw [hΔdef]
    ring
  have e2 : β0 = r0 * a′ - 2 * η * a * r1 := by
    rw [hr1, hr0]
    field_simp
    rw [hΔdef]
    ring
  set sd : F[X] := X ^ 2 + C a with hsd
  have hsdsq : Squarefree sd := S3C.sq_add_C_squarefree a ha0
  have hmapsd : mapCoeffs sd = C a′ := by
    rw [hsd, map_add, mapCoeffs_C, pow_two, Derivation.leibniz, mapCoeffs_X]
    simp
  have hdsd : derivative sd = C 2 * X := by
    rw [hsd, derivative_add, derivative_C, add_zero, derivative_X_pow]
    simp
  have hsd0 : aeval t sd ≠ 0 := fun h0 ↦ htr ⟨sd, hsdsq.ne_zero, h0⟩
  have hsdt : aeval t sd = t ^ 2 + algebraMap F K a := by
    rw [hsd, map_add, map_pow, aeval_X, aeval_C]
  set bp : F[X] := A * sd + (C β1 * X + C β0) with hbp
  have hdvd := residueTest_step_primitive t htr η ht hconst s c u hu hc v hv bp sd
    (C r1 * X + C r0) hsdsq (by
      rw [hmapsd, hdsd]
      refine ⟨C (2 * η * r1) - A, ?_⟩
      rw [hbp, hsd, e1, e2]
      simp only [map_add, map_mul, map_sub]
      ring) (by
      rw [hbp, map_add, map_mul, add_div, mul_div_assoc, div_self hsd0, mul_one, hsdt, ← heq]
      simp only [map_add, map_mul, aeval_C, aeval_X])
  -- `T(r, sd) − 2ρ₁′ sd = 2ρ₀′ X − 2ρ₁′ a − ρ₁ a′`
  have hT : residueTest (C r1 * X + C r0) sd - C (2 * r1′) * sd =
      C (2 * r0′) * X + C (-(2 * r1′ * a) - r1 * a′) := by
    unfold residueTest
    rw [hmapsd, hdsd, map_add, Derivation.leibniz, mapCoeffs_C, mapCoeffs_C, mapCoeffs_X, smul_zero,
      zero_add, smul_eq_mul, derivative_add, derivative_C, add_zero, derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_X, mul_one, hsd]
    simp only [map_add, map_mul, map_sub, map_neg]
    ring
  have hdvd2 : sd ∣ C (2 * r0′) * X + C (-(2 * r1′ * a) - r1 * a′) := by
    rw [← hT]
    exact dvd_sub hdvd (dvd_mul_left _ _)
  have hdeg : (C (2 * r0′) * X + C (-(2 * r1′ * a) - r1 * a′)).natDegree < sd.natDegree := by
    have h2 : sd.natDegree = 2 := by rw [hsd, natDegree_add_C, natDegree_X_pow]
    rw [h2]
    exact lt_of_le_of_lt natDegree_linear_le (by norm_num)
  have h0 := eq_zero_of_dvd_of_natDegree_lt hdvd2 hdeg
  have h1 := congrArg (fun P : F[X] ↦ P.coeff 1) h0
  simp only [coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero, add_zero, coeff_zero] at h1
  have h2 : (2 : F) * r0′ = 0 := by simpa using h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

end Top

set_option maxHeartbeats 4000000 in
/-- **A quadratic pole at `t² + a` over two arcsines and a logarithm on a curve of genus 1: not
elementary by its residue.** `F = C(w, y)`, `θ_e′ = N_e/L`, `ℓ′ = N_ℓ/L` (`L` squarefree, proper,
`N_e`, `N_ℓ` not proportional), `θ_o′` odd with a simple pole along `m_q` prime to `p`; `b`, `t` the two
arcsines (`eb`); the integrand `∑ c_k bⁱ tʲ + (β₁ t + β₀)/(t² + a)` with `c_k ∈ C(w, y, ℓ)`, `a, β₀, β₁ ∈ C(w, y, ℓ, b)`;
`2η_t a β₁ + a′β₀ = ∑ n_k bᵏ`, `4η_t² a + a′² = ∑ d_k bᵏ` (`n_k, d_k ∈ C(w, y, ℓ)`), `d_{k₁}` and
`n_{k₀}` (`k₀` not a power of `Δ`) polynomials in `ℓ` with a nonzero coefficient in `C(w) + C(w) y`. -/
theorem qr_not_elem {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (w y θe θo ℓ : E) (hw : w′ = 1) (p : CPoly ℚ)
    (hsqc : squarefreeCheck p = true) (hlen : 1 < (trim p).length)
    (hy : y ^ 2 = aeval w (toPoly p))
    (Lq Ne Nl : ℚ[X]) (hθe : θe′ = aeval w Ne / aeval w Lq) (hℓ : ℓ′ = aeval w Nl / aeval w Lq)
    (hLq : Squarefree Lq) (hdNe : Ne.degree < Lq.degree) (hdNl : Nl.degree < Lq.degree)
    (i1 i2 : ℕ) (hwit : Ne.coeff i1 * Nl.coeff i2 ≠ Ne.coeff i2 * Nl.coeff i1)
    (qn mq Mq : ℚ[X]) (cq : ℚ) (hcq : cq ≠ 0)
    (hθo : θo′ = (cq : E) * (aeval w qn / aeval w (mq * Mq)) / y)
    (hmq : 0 < mq.natDegree) (hmqsq : Squarefree mq) (hq1 : IsCoprime mq Mq)
    (hq2 : IsCoprime mq qn) (hq3 : IsCoprime mq (toPoly p)) (hMq : Mq ≠ 0)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({w, y, θe, θo, ℓ} : Set E))
    (eb : Bool) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → E)
    (hc : ∀ k ∈ S, c k ∈ adjoin Kc ({w, y, ℓ} : Set E))
    (a β1 β0 ηt : E) (ha : a ∈ adjoin Kc ({w, y, ℓ, if eb then θe else θo} : Set E))
    (hβ1 : β1 ∈ adjoin Kc ({w, y, ℓ, if eb then θe else θo} : Set E))
    (hβ0 : β0 ∈ adjoin Kc ({w, y, ℓ, if eb then θe else θo} : Set E))
    (hηt : ηt = (if eb then θo else θe)′)
    (Td : Finset ℕ) (dk : ℕ → E) (hdk : ∀ k ∈ Td, dk k ∈ adjoin Kc ({w, y, ℓ} : Set E))
    (hD : 4 * ηt ^ 2 * a + a′ ^ 2 = ∑ k ∈ Td, dk k * (if eb then θe else θo) ^ k)
    (Tn : Finset ℕ) (nk : ℕ → E) (hnk : ∀ k ∈ Tn, nk k ∈ adjoin Kc ({w, y, ℓ} : Set E))
    (hN : 2 * ηt * a * β1 + a′ * β0 = ∑ k ∈ Tn, nk k * (if eb then θe else θo) ^ k)
    (k1 : ℕ) (hk1 : k1 ∈ Td) (Tm1 : Finset ℕ) (b01 b11 : ℕ → E)
    (hbm1 : ∀ m ∈ Tm1, b01 m ∈ adjoin Kc ({w} : Set E) ∧ b11 m ∈ adjoin Kc ({w} : Set E))
    (hdk1 : dk k1 = ∑ m ∈ Tm1, (b01 m + b11 m * y) * ℓ ^ m)
    (m1 : ℕ) (hm1 : m1 ∈ Tm1) (hm1z : b01 m1 ≠ 0 ∨ b11 m1 ≠ 0)
    (k0 : ℕ) (hk0 : k0 ∈ Tn) (hk0d : k0 ∉ Td) (Tm0 : Finset ℕ) (b00 b10 : ℕ → E)
    (hbm0 : ∀ m ∈ Tm0, b00 m ∈ adjoin Kc ({w} : Set E) ∧ b10 m ∈ adjoin Kc ({w} : Set E))
    (hnk0 : nk k0 = ∑ m ∈ Tm0, (b00 m + b10 m * y) * ℓ ^ m)
    (m0 : ℕ) (hm0 : m0 ∈ Tm0) (hm0z : b00 m0 ≠ 0 ∨ b10 m0 ≠ 0) :
    ¬HasElementaryIntegral (∑ k ∈ S, c k * (if eb then θe else θo) ^ k.1 *
        (if eb then θo else θe) ^ k.2 +
      (β1 * (if eb then θo else θe) + β0) / ((if eb then θo else θe) ^ 2 + a)) := by
  intro hEl
  obtain ⟨K, _, _, _, _, ι, sI, cc, u, v, hd, hv, heq⟩ :=
    (hasElementaryIntegral_iff_liouvilleIn _).mp hEl
  set ψ := algebraMap E K with hψ
  have hcharK : CharZero K := charZero_of_injective_algebraMap ψ.injective
  let Cc := constants K
  let _ : Differential Cc := ⟨0⟩
  have hCc0 : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
  have hDAc : DifferentialAlgebra Cc K := ⟨fun c ↦ c.2⟩
  have hcharC : CharZero Cc := ⟨fun m n h ↦ by
    have := congrArg (fun z : Cc ↦ (z : K)) h
    simpa using this⟩
  have hconstK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap Cc K) := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hψd : ∀ z : E, (ψ z)′ = ψ z′ := fun z ↦ by rw [hψ, deriv_algebraMap]
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hpdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'
    omega
  set wK := ψ w with hwK
  set yK := ψ y with hyK
  have hwK' : wK′ = 1 := by rw [hwK, hψd, hw, map_one]
  have haevK : ∀ r : ℚ[X], ψ (aeval w r) = aeval wK r := fun r ↦ by
    rw [hwK, hψ, aeval_algebraMap_apply]
  have haevC : ∀ r : ℚ[X], aeval wK (r.map (algebraMap ℚ Cc)) = aeval wK r := fun r ↦ by
    rw [aeval_map_algebraMap]
  have hyK2 : yK ^ 2 = aeval wK (toPoly p) := by rw [hyK, ← map_pow, hy, haevK]
  obtain ⟨T, -, hSx, hSy⟩ := exists_kumBase (Cc := Cc) (L := K) hCc0 hconstK wK yK hwK' 2
    (by norm_num) p hsq hpdeg (by rw [haevC]; exact hyK2) (fun m ↦ KindC.prim (zeroL m))
  -- the field `F = C(w, y)`
  set F := T.F 0 with hF
  have hx0 : wK ∈ F := by
    rw [← hSx]
    exact (Cc⟮T.S.x⟯⟮T.S.y⟯).algebraMap_mem ⟨T.S.x, mem_adjoin_simple_self _ T.S.x⟩
  have hy0 : yK ∈ F := by
    rw [← hSy]
    change T.S.y ∈ (Cc⟮T.S.x⟯⟮T.S.y⟯).restrictScalars Cc
    exact mem_adjoin_simple_self _ T.S.y
  have hwF : ∀ z ∈ Cc⟮wK⟯, z ∈ F := by
    have : Cc⟮wK⟯ ≤ F := adjoin_le_iff.mpr (by
      rintro z rfl
      exact hx0)
    exact fun z hz ↦ this hz
  have hKc : ∀ k : Kc, (ψ (algebraMap Kc E k))′ = 0 := fun k ↦ by
    rw [hψd, deriv_algebraMap, hC, map_zero, map_zero]
  have hRat : ∀ z ∈ adjoin Kc ({w} : Set E), ψ z ∈ Cc⟮wK⟯ := by
    let M0 : IntermediateField Kc E :=
      { carrier := {k | ψ k ∈ Cc⟮wK⟯}
        mul_mem' := fun {k l} hk hl ↦ by
          change ψ (k * l) ∈ Cc⟮wK⟯; rw [map_mul]; exact mul_mem hk hl
        one_mem' := by change ψ 1 ∈ Cc⟮wK⟯; rw [map_one]; exact one_mem _
        add_mem' := fun {k l} hk hl ↦ by
          change ψ (k + l) ∈ Cc⟮wK⟯; rw [map_add]; exact add_mem hk hl
        zero_mem' := by change ψ 0 ∈ Cc⟮wK⟯; rw [map_zero]; exact zero_mem _
        algebraMap_mem' := fun k ↦ (Cc⟮wK⟯).algebraMap_mem (⟨_, hKc k⟩ : Cc)
        inv_mem' := fun k hk ↦ by
          change ψ k⁻¹ ∈ Cc⟮wK⟯; rw [map_inv₀]; exact inv_mem hk }
    have : adjoin Kc ({w} : Set E) ≤ M0 := adjoin_le_iff.mpr (by
      rintro z rfl
      exact mem_adjoin_simple_self Cc wK)
    exact fun z hz ↦ this hz
  have hpolK : ∀ r : ℚ[X], aeval wK r ∈ Cc⟮wK⟯ := fun r ↦ by
    rw [← haevC]
    exact Algebra.adjoin_le (S := (Cc⟮wK⟯).toSubalgebra)
      (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self Cc wK))
      (Polynomial.aeval_mem_adjoin_singleton Cc wK)
  have hCm : ∀ k : Cc, algebraMap Cc K k ∈ Cc⟮wK⟯ := fun k ↦ (Cc⟮wK⟯).algebraMap_mem k
  -- `η_e`, `η_ℓ`, `q_o`, `η_o`
  set ηe : K := aeval wK Ne / aeval wK Lq with hηe
  set ηl : K := aeval wK Nl / aeval wK Lq with hηl
  set qo : K := (cq : K) * (aeval wK qn / aeval wK (mq * Mq)) with hqo
  have hηem : ηe ∈ Cc⟮wK⟯ := div_mem (hpolK Ne) (hpolK Lq)
  have hηlm : ηl ∈ Cc⟮wK⟯ := div_mem (hpolK Nl) (hpolK Lq)
  have hqom : qo ∈ Cc⟮wK⟯ := mul_mem (by
      have := (Cc⟮wK⟯).algebraMap_mem (algebraMap ℚ Cc cq)
      simpa using this) (div_mem (hpolK qn) (hpolK _))
  have hθeK : (ψ θe)′ = ηe := by rw [hψd, hθe, map_div₀, haevK, haevK]
  have hℓK : (ψ ℓ)′ = ηl := by rw [hψd, hℓ, map_div₀, haevK, haevK]
  have hθoK : (ψ θo)′ = qo / yK := by
    rw [hψd, hθo, map_div₀, map_mul, map_div₀, haevK, haevK, map_ratCast]
  set ηeF : F := ⟨ηe, hwF _ hηem⟩
  set ηlF : F := ⟨ηl, hwF _ hηlm⟩
  set ηoF : F := ⟨qo / yK, div_mem (hwF _ hqom) hy0⟩
  -- the relations in `F`, split
  have hyT : T.S.y ^ 2 = aeval T.S.x (toPoly p) := by rw [hSx, hSy]; exact hyK2
  have noRel : ∀ (a0 a1 ηE : K), a0 ∈ Cc⟮wK⟯ → a1 ∈ Cc⟮wK⟯ → ηE ∈ Cc⟮wK⟯ → ∀ (ke ko : Cc)
      (d : K), d ∈ F →
      a0 + a1 * yK = d′ + algebraMap Cc K ke * ηE + algebraMap Cc K ko * (qo / yK) →
      ∃ d0 d1 : K, d0 ∈ Cc⟮wK⟯ ∧ d1 ∈ Cc⟮wK⟯ ∧ a0 = d0′ + algebraMap Cc K ke * ηE ∧
        a1 * aeval wK (toPoly p) = d1′ * aeval wK (toPoly p) +
          d1 * aeval wK (derivative (toPoly p)) / 2 + algebraMap Cc K ko * qo := by
    intro a0 a1 ηE ha0 ha1 hηE ke ko d hd h
    have h' := TPC.split_rel T p hsqc hlen hyT a0 a1 ηE qo (hSx ▸ ha0) (hSx ▸ ha1) (hSx ▸ hηE)
      (hSx ▸ hqom) ke ko d hd (by rw [hSy]; exact h)
    rw [hSx] at h'
    exact h'
  have hP0 : aeval wK (toPoly p) ≠ 0 := by
    intro h0
    have hny := no_sqrt hCc0 wK hwK' p hsqc hlen 0 (zero_mem _)
    apply hny
    simp only [Biquad.P, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact h0.symm
  have hyK0 : yK ≠ 0 := fun h0 ↦ hP0 (by rw [← hyK2, h0]; ring)
  -- the even certificate data over `Cc`
  have hNl0 : Nl ≠ 0 := by
    rintro rfl
    simp at hwit
  have hprop : ∀ k : Cc, Ne.map (algebraMap ℚ Cc) ≠ C k * Nl.map (algebraMap ℚ Cc) := by
    intro k h
    have hc : ∀ i, ((Ne.coeff i : ℚ) : Cc) = k * ((Nl.coeff i : ℚ) : Cc) := fun i ↦ by
      have := congrArg (fun P ↦ P.coeff i) h
      simpa [coeff_map, coeff_C_mul] using this
    apply hwit
    apply (algebraMap ℚ Cc).injective
    simp only [map_mul, eq_ratCast]
    rw [hc i1, hc i2]
    ring
  have hLsqC := TPC.map_sq (Cc := Cc) hLq
  have hdNeC : (Ne.map (algebraMap ℚ Cc)).degree < (Lq.map (algebraMap ℚ Cc)).degree := by
    rw [degree_map, degree_map]; exact hdNe
  have hdNlC : (Nl.map (algebraMap ℚ Cc)).degree < (Lq.map (algebraMap ℚ Cc)).degree := by
    rw [degree_map, degree_map]; exact hdNl
  -- `η_ℓ` is not a derivative in `F`
  have hLnot : ∀ (d : K), d ∈ F → ηl ≠ d′ := by
    intro d hd h
    obtain ⟨d0, -, hd0, -, h0, -⟩ := noRel ηl 0 ηl hηlm (zero_mem _) hηlm 0 0 d hd (by
      rw [zero_mul, add_zero, map_zero, zero_mul, add_zero, zero_mul, add_zero]; exact h)
    refine TPC.even_cert hCc0 wK hwK' 0 (Nl.map (algebraMap ℚ Cc)) (Lq.map (algebraMap ℚ Cc))
      (Nl.map (algebraMap ℚ Cc)) hLsqC hdNlC hdNlC 0 (by
        rw [map_zero, zero_mul]
        exact (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hNl0) d0 hd0 ?_
    rw [haevC, haevC, derivative_zero, map_zero, zero_add, map_zero, zero_mul, add_zero]
    rw [map_zero, zero_mul, add_zero] at h0
    exact h0
  -- `η_e` is not `d′ + k₁ η_ℓ + k₂ η_o`
  have hEnot : ∀ (k1 k2 : Cc) (d : K), d ∈ F →
      ηe ≠ d′ + algebraMap Cc K k1 * ηl + algebraMap Cc K k2 * (qo / yK) := by
    intro k1 k2 d hd h
    obtain ⟨d0, -, hd0, -, h0, -⟩ := noRel ηe 0 ηl hηem (zero_mem _) hηlm k1 k2 d hd (by
      rw [zero_mul, add_zero]; exact h)
    refine TPC.even_cert hCc0 wK hwK' 0 (Ne.map (algebraMap ℚ Cc)) (Lq.map (algebraMap ℚ Cc))
      (Nl.map (algebraMap ℚ Cc)) hLsqC hdNeC hdNlC k1 (hprop k1) d0 hd0 ?_
    rw [haevC, haevC, haevC, derivative_zero, map_zero, zero_add]
    exact h0
  -- `η_o` is not `d′ + k₁ η_ℓ + k₂ η_e`
  have hOnot : ∀ (k1 k2 : Cc) (d : K), d ∈ F →
      qo / yK ≠ d′ + algebraMap Cc K k1 * ηl + algebraMap Cc K k2 * ηe := by
    intro k1 k2 d hd h
    have hqP : qo / aeval wK (toPoly p) ∈ Cc⟮wK⟯ := div_mem hqom (hpolK _)
    have hcomb : algebraMap Cc K k1 * ηl + algebraMap Cc K k2 * ηe ∈ Cc⟮wK⟯ :=
      add_mem (mul_mem (hCm k1) hηlm) (mul_mem (hCm k2) hηem)
    obtain ⟨-, d1, -, hd1, -, h1⟩ := noRel 0 (qo / aeval wK (toPoly p))
      (algebraMap Cc K k1 * ηl + algebraMap Cc K k2 * ηe) (zero_mem _) hqP hcomb 1 0 d hd (by
        rw [zero_add, map_zero, zero_mul, add_zero, map_one, one_mul, ← add_assoc, ← h, ← hyK2]
        field_simp)
    rw [map_zero, zero_mul, add_zero, div_mul_cancel₀ _ hP0] at h1
    refine TPC.odd_cert hCc0 wK hwK' ((toPoly p).map (algebraMap ℚ Cc))
      ((C cq * qn).map (algebraMap ℚ Cc)) (mq.map (algebraMap ℚ Cc))
      (Mq.map (algebraMap ℚ Cc)) 0 1 (by rw [natDegree_map]; exact hmq) (TPC.map_sq hmqsq)
      (TPC.map_cop hq1) (TPC.map_cop (IsCoprime.mul_right
        ⟨0, C cq⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hcq, C_1]⟩ hq2))
      (TPC.map_cop hq3) isCoprime_one_right
      ((Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hMq) one_ne_zero 0 d1 hd1 ?_
    have hdC : ∀ q : ℚ[X], aeval wK (derivative (q.map (algebraMap ℚ Cc))) =
        aeval wK (derivative q) := fun q ↦ by rw [derivative_map, haevC]
    simp only [← Polynomial.map_mul, haevC, hdC, map_zero, zero_mul, sub_zero]
    rw [← h1, hqo, map_mul, aeval_C]
    simp only [eq_ratCast]
    ring
  have huniq : ∀ {a0 a1 b0 b1 : K}, a0 ∈ Cc⟮wK⟯ → a1 ∈ Cc⟮wK⟯ → b0 ∈ Cc⟮wK⟯ → b1 ∈ Cc⟮wK⟯ →
      a0 + a1 * yK = b0 + b1 * yK → a0 = b0 ∧ a1 = b1 := fun ha0 ha1 hb0 hb1 h ↦
    EXC.uniq hCc0 wK yK hwK' p hsqc hlen hyK2 ha0 ha1 hb0 hb1 h
  have hcK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z hz ↦
    ⟨algebraMap Cc F ⟨z, hz⟩, rfl⟩
  -- (1) `ℓ` is transcendental over `F`
  set ℓK := ψ ℓ with hℓKdef
  have hℓF : ℓK′ = algebraMap F K ηlF := hℓK
  have htrℓ : Transcendental F ℓK := transcendental_primitive ηlF hℓF fun d hd ↦
    hLnot d d.2 (congrArg Subtype.val hd).symm
  -- `F₁ = F(ℓ)`
  have hwℓ : ℓK′ = aeval ℓK (C ηlF) := by rw [aeval_C, hℓF]
  let _ : Differential F⟮ℓK⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple ℓK _ hwℓ)
  have hDA2E : DifferentialAlgebra F⟮ℓK⟯ K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple ℓK _ hwℓ)
  have hchar2 : CharZero F⟮ℓK⟯ :=
    charZero_of_injective_algebraMap (algebraMap F F⟮ℓK⟯).injective
  have hconstℓ : ∀ z ∈ F⟮ℓK⟯, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z _ hz ↦ hcK z hz
  -- a derivative in `F(ℓ)` of an element of `F` is one in `F` plus a constant multiple of `η_ℓ`
  have hlift : ∀ (α : F) (z : K), z ∈ F⟮ℓK⟯ → z′ = algebraMap F K α →
      ∃ (κ : Cc) (d : F), (α : K) = algebraMap Cc K κ * ηl + (d : K)′ := by
    intro α z hz hzα
    obtain ⟨_e, c0, d, -, hc0, hrel⟩ := liouville_step_primitive (F := F) ℓK htrℓ ηlF hℓF
      hconstℓ (∅ : Finset Empty) (fun _ ↦ 0) (fun _ ↦ 1) (by simp) z hz α (by
        rw [Finset.sum_empty, zero_add, hzα])
    rw [Finset.sum_empty, zero_add] at hrel
    refine ⟨⟨(c0 : K), congrArg Subtype.val hc0⟩, d, ?_⟩
    have := congrArg Subtype.val hrel
    exact this
  have hcmF : ∀ k : Cc, algebraMap Cc K k ∈ F := fun k ↦ (F).algebraMap_mem k
  have hcC1 : ∀ z : F⟮ℓK⟯, z′ = 0 → ∃ c : Cc, (z : K) = algebraMap Cc K c := fun z hz ↦
    ⟨⟨(z : K), congrArg Subtype.val hz⟩, rfl⟩
  have hcK1 : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap F⟮ℓK⟯ K) := fun z hz ↦ by
    obtain ⟨f, rfl⟩ := hcK z hz
    exact ⟨algebraMap F F⟮ℓK⟯ f, (IsScalarTower.algebraMap_apply F F⟮ℓK⟯ K f).symm⟩
  -- the primitives `b`, `t` over `F₁`
  set b : K := if eb then ψ θe else ψ θo with hbdef
  set t : K := if eb then ψ θo else ψ θe with htdef
  set ηbF : F := if eb then ηeF else ηoF with hηbF
  set ηtF : F := if eb then ηoF else ηeF with hηtF
  set ηb1 : F⟮ℓK⟯ := algebraMap F F⟮ℓK⟯ ηbF with hηb1
  set ηt1 : F⟮ℓK⟯ := algebraMap F F⟮ℓK⟯ ηtF with hηt1
  have hb1K : algebraMap F⟮ℓK⟯ K ηb1 = algebraMap F K ηbF :=
    (IsScalarTower.algebraMap_apply F F⟮ℓK⟯ K ηbF).symm
  have ht1K : algebraMap F⟮ℓK⟯ K ηt1 = algebraMap F K ηtF :=
    (IsScalarTower.algebraMap_apply F F⟮ℓK⟯ K ηtF).symm
  have hb : b′ = algebraMap F⟮ℓK⟯ K ηb1 := by
    rw [hb1K]
    cases eb
    · exact hθoK
    · exact hθeK
  have ht : t′ = algebraMap F⟮ℓK⟯ K ηt1 := by
    rw [ht1K]
    cases eb
    · exact hθeK
    · exact hθoK
  have hndb : ∀ z : F⟮ℓK⟯, z′ ≠ ηb1 := by
    intro z hz
    have hzK : (z : K)′ = algebraMap F K ηbF := by
      rw [← hb1K]
      exact congrArg Subtype.val hz
    obtain ⟨κ, d, hκd⟩ := hlift ηbF z z.2 hzK
    cases eb
    · exact hOnot κ 0 d d.2 (by
        rw [map_zero, zero_mul, add_zero, add_comm]
        exact hκd)
    · exact hEnot κ 0 d d.2 (by
        rw [map_zero, zero_mul, add_zero, add_comm]
        exact hκd)
  have htrb : Transcendental F⟮ℓK⟯ b := transcendental_primitive ηb1 hb hndb
  have hw1 : b′ = aeval b (C ηb1 : F⟮ℓK⟯[X]) := by rw [aeval_C, hb]
  let _ : Differential (F⟮ℓK⟯)⟮b⟯ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple b (C ηb1) hw1)
  have hDA3E : DifferentialAlgebra (F⟮ℓK⟯)⟮b⟯ K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple b (C ηb1) hw1)
  have hconst1 : ∀ z ∈ (F⟮ℓK⟯)⟮b⟯, z′ = 0 → z ∈ Set.range (algebraMap F⟮ℓK⟯ K) :=
    fun z _ hz ↦ hcK1 z hz
  have hα : ∀ c₀ d : F⟮ℓK⟯, c₀′ = 0 → ηt1 ≠ c₀ * ηb1 + d′ := by
    intro c₀ d hc₀ h
    obtain ⟨κ', hκ'⟩ := hcC1 c₀ hc₀
    have hdK : (d : K)′ = algebraMap F K (ηtF - ⟨algebraMap Cc K κ', hcmF κ'⟩ * ηbF) := by
      have := congrArg Subtype.val h
      change algebraMap F⟮ℓK⟯ K ηt1 = (c₀ : K) * algebraMap F⟮ℓK⟯ K ηb1 + (d : K)′ at this
      rw [ht1K, hb1K, hκ'] at this
      change _ = algebraMap F K ηtF - algebraMap Cc K κ' * algebraMap F K ηbF
      linear_combination -this
    obtain ⟨κ, d1, hκd⟩ := hlift _ (d : K) d.2 hdK
    have hK : algebraMap F K ηtF = (d1 : K)′ + algebraMap Cc K κ * ηl +
        algebraMap Cc K κ' * algebraMap F K ηbF := by
      have e : ((ηtF - ⟨algebraMap Cc K κ', hcmF κ'⟩ * ηbF : F) : K) =
          algebraMap F K ηtF - algebraMap Cc K κ' * algebraMap F K ηbF := rfl
      rw [e] at hκd
      linear_combination hκd
    cases eb
    · exact hEnot κ κ' d1 d1.2 hK
    · exact hOnot κ κ' d1 d1.2 hK
  have htrt : Transcendental (F⟮ℓK⟯)⟮b⟯ t :=
    transcendental_second_primitive b t htrb ηb1 ηt1 hb ht hconst1 hα fun _ ↦ rfl
  -- the Liouville form in `F₁(b)(t)`
  set B : IntermediateField (F⟮ℓK⟯)⟮b⟯ K := ((F⟮ℓK⟯)⟮b⟯)⟮t⟯ with hB
  have hbB : b ∈ B := B.algebraMap_mem ⟨b, mem_adjoin_simple_self F⟮ℓK⟯ b⟩
  have htB : t ∈ B := mem_adjoin_simple_self _ t
  have hF1B : ∀ z ∈ F⟮ℓK⟯, z ∈ B := fun z hz ↦
    B.algebraMap_mem (algebraMap F⟮ℓK⟯ (F⟮ℓK⟯)⟮b⟯ ⟨z, hz⟩)
  have hFF1 : ∀ z ∈ F, z ∈ F⟮ℓK⟯ := fun z hz ↦ (F⟮ℓK⟯).algebraMap_mem ⟨z, hz⟩
  have hℓF1 : ℓK ∈ F⟮ℓK⟯ := mem_adjoin_simple_self F ℓK
  have hBc : ∀ z : K, z′ = 0 → z ∈ B := fun z hz ↦ hF1B z (hFF1 z (by
    obtain ⟨f, rfl⟩ := hcK z hz
    exact f.2))
  have hθeB : ψ θe ∈ B := by
    cases eb
    · exact htB
    · exact hbB
  have hθoB : ψ θo ∈ B := by
    cases eb
    · exact hbB
    · exact htB
  let M1 : IntermediateField Kc E :=
    { carrier := {k | ψ k ∈ B}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ B; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ B; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ B; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ B; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun k ↦ hBc _ (hKc k)
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ B; rw [map_inv₀]; exact inv_mem hk }
  have hEB : ∀ z : E, ψ z ∈ B := fun z ↦ by
    have : adjoin Kc ({w, y, θe, θo, ℓ} : Set E) ≤ M1 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl | rfl | rfl)
      · exact hF1B _ (hFF1 _ hx0)
      · exact hF1B _ (hFF1 _ hy0)
      · exact hθeB
      · exact hθoB
      · exact hF1B _ hℓF1)
    exact this (hgen z)
  have hcf : ∀ z ∈ constField E K, z ∈ B := by
    let N : IntermediateField E K := { B.toSubfield with algebraMap_mem' := hEB }
    have : constField E K ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBc z hz
    exact fun z hz ↦ this hz
  -- the coefficients in `F₁`
  let M2 : IntermediateField Kc E :=
    { carrier := {k | ψ k ∈ F⟮ℓK⟯}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ F⟮ℓK⟯; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ F⟮ℓK⟯; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ F⟮ℓK⟯; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ F⟮ℓK⟯; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun k ↦ hFF1 _ (by
        obtain ⟨f, hf⟩ := hcK _ (hKc k)
        rw [← hf]
        exact f.2)
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ F⟮ℓK⟯; rw [map_inv₀]; exact inv_mem hk }
  have hF1B0 : ∀ z ∈ F⟮ℓK⟯, z ∈ (F⟮ℓK⟯)⟮b⟯ := fun z hz ↦ ((F⟮ℓK⟯)⟮b⟯).algebraMap_mem ⟨z, hz⟩
  have hbB0 : b ∈ (F⟮ℓK⟯)⟮b⟯ := mem_adjoin_simple_self _ b
  have hψb : ψ (if eb then θe else θo) = b := by rw [hbdef]; cases eb <;> rfl
  have hψt : ψ (if eb then θo else θe) = t := by rw [htdef]; cases eb <;> rfl
  have hM2 : ∀ z ∈ adjoin Kc ({w, y, ℓ} : Set E), ψ z ∈ F⟮ℓK⟯ := by
    have : adjoin Kc ({w, y, ℓ} : Set E) ≤ M2 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl)
      · exact hFF1 _ hx0
      · exact hFF1 _ hy0
      · exact hℓF1)
    exact fun z hz ↦ this hz
  let M3 : IntermediateField Kc E :=
    { carrier := {k | ψ k ∈ (F⟮ℓK⟯)⟮b⟯}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ (F⟮ℓK⟯)⟮b⟯; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ (F⟮ℓK⟯)⟮b⟯; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ (F⟮ℓK⟯)⟮b⟯; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ (F⟮ℓK⟯)⟮b⟯; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun k ↦ hF1B0 _ (M2.algebraMap_mem k)
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ (F⟮ℓK⟯)⟮b⟯; rw [map_inv₀]; exact inv_mem hk }
  have hM3 : ∀ z ∈ adjoin Kc ({w, y, ℓ, if eb then θe else θo} : Set E),
      ψ z ∈ (F⟮ℓK⟯)⟮b⟯ := by
    have : adjoin Kc ({w, y, ℓ, if eb then θe else θo} : Set E) ≤ M3 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl | rfl)
      · exact hF1B0 _ (hFF1 _ hx0)
      · exact hF1B0 _ (hFF1 _ hy0)
      · exact hF1B0 _ hℓF1
      · change ψ _ ∈ (F⟮ℓK⟯)⟮b⟯
        rw [hψb]
        exact hbB0)
    exact fun z hz ↦ this hz
  have hchar3 : CharZero (F⟮ℓK⟯)⟮b⟯ :=
    charZero_of_injective_algebraMap (algebraMap F⟮ℓK⟯ (F⟮ℓK⟯)⟮b⟯).injective
  have hK1 : ∀ z : F⟮ℓK⟯, algebraMap (F⟮ℓK⟯)⟮b⟯ K (algebraMap F⟮ℓK⟯ (F⟮ℓK⟯)⟮b⟯ z) =
      algebraMap F⟮ℓK⟯ K z := fun z ↦
    (IsScalarTower.algebraMap_apply F⟮ℓK⟯ (F⟮ℓK⟯)⟮b⟯ K z).symm
  set η3 : (F⟮ℓK⟯)⟮b⟯ := algebraMap F⟮ℓK⟯ (F⟮ℓK⟯)⟮b⟯ ηt1 with hη3
  have ht3 : t′ = algebraMap (F⟮ℓK⟯)⟮b⟯ K η3 := by rw [hη3, hK1]; exact ht
  have hconst3 : ∀ z ∈ ((F⟮ℓK⟯)⟮b⟯)⟮t⟯, z′ = 0 →
      z ∈ Set.range (algebraMap (F⟮ℓK⟯)⟮b⟯ K) := fun z _ hz ↦ by
    obtain ⟨f, rfl⟩ := hcK1 z hz
    exact ⟨algebraMap F⟮ℓK⟯ (F⟮ℓK⟯)⟮b⟯ f, hK1 f⟩
  set aF : (F⟮ℓK⟯)⟮b⟯ := ⟨ψ a, hM3 a ha⟩ with haF
  set β1F : (F⟮ℓK⟯)⟮b⟯ := ⟨ψ β1, hM3 β1 hβ1⟩ with hβ1F
  set β0F : (F⟮ℓK⟯)⟮b⟯ := ⟨ψ β0, hM3 β0 hβ0⟩ with hβ0F
  let cB : ℕ × ℕ → (F⟮ℓK⟯)⟮b⟯ := fun k ↦ if hk : k ∈ S then
    ⟨ψ (c k) * b ^ k.1, mul_mem (hF1B0 _ (hM2 _ (hc k hk))) (pow_mem hbB0 _)⟩ else 0
  let A : ((F⟮ℓK⟯)⟮b⟯)[X] := ∑ k ∈ S, C (cB k) * X ^ k.2
  have hA : aeval t A = ∑ k ∈ S, ψ (c k) * b ^ k.1 * t ^ k.2 := by
    simp only [A, map_sum, map_mul, aeval_C, aeval_X, map_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [cB, dif_pos hk]
    rfl
  -- the constants of the Liouville form, in `F(ℓ)(b)`
  have hex : ∀ i, ∃ f : (F⟮ℓK⟯)⟮b⟯, i ∈ sI → algebraMap (F⟮ℓK⟯)⟮b⟯ K f = cc i ∧ f′ = 0 :=
    fun i ↦ by
      by_cases hi : i ∈ sI
      · have hcF : cc i ∈ F := by
          obtain ⟨f, hf⟩ := hcK (cc i) (hd i hi).1
          rw [← hf]
          exact f.2
        exact ⟨⟨cc i, hF1B0 _ (hFF1 _ hcF)⟩, fun _ ↦ ⟨rfl, Subtype.ext (hd i hi).1⟩⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
  choose cF3 hcF3 using hex
  -- the values in `K`
  have hηtK : ((η3 : (F⟮ℓK⟯)⟮b⟯) : K) = ψ ηt := by
    rw [hηt, ← hψd, hψt]
    exact ht3.symm
  have haK' : ((aF′ : (F⟮ℓK⟯)⟮b⟯) : K) = ψ a′ := by
    rw [← hψd]
    rfl
  -- `b` is transcendental over `F(ℓ)`: a polynomial in `b` vanishing at `b` is zero
  have hpolyb : ∀ (Tk : Finset ℕ) (f : ℕ → E) (hf : ∀ k ∈ Tk, ψ (f k) ∈ F⟮ℓK⟯),
      ψ (∑ k ∈ Tk, f k * (if eb then θe else θo) ^ k) = 0 → ∀ k ∈ Tk, ψ (f k) = 0 := by
    intro Tk f hf h0 k hk
    let fF : ℕ → F⟮ℓK⟯ := fun k ↦ if hk : k ∈ Tk then ⟨ψ (f k), hf k hk⟩ else 0
    let Q : (F⟮ℓK⟯)[X] := ∑ k ∈ Tk, C (fF k) * X ^ k
    have hQb : aeval b Q = 0 := by
      simp only [Q, map_sum, map_mul, aeval_C, aeval_X, map_pow]
      rw [← h0, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [fF, dif_pos hk, map_mul, map_pow, hψb]
      rfl
    have hQ0 : Q = 0 := by
      by_contra hQ
      exact htrb ⟨Q, hQ, hQb⟩
    have hcoef : Q.coeff k = fF k := by
      simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        rw [if_neg (_root_.Ne.symm hj)]
      · intro h'
        exact absurd hk h'
    have h1 : fF k = 0 := by rw [← hcoef, hQ0, coeff_zero]
    have h2 := congrArg (fun z : F⟮ℓK⟯ ↦ (z : K)) h1
    simp only [fF, dif_pos hk] at h2
    exact h2
  -- a polynomial in `ℓ` over `C(w) + C(w) y` with a nonzero coefficient is nonzero
  have hpolyℓ : ∀ (Tm : Finset ℕ) (b0 b1 : ℕ → E),
      (∀ m ∈ Tm, b0 m ∈ adjoin Kc ({w} : Set E) ∧ b1 m ∈ adjoin Kc ({w} : Set E)) →
      ∀ m0 ∈ Tm, (b0 m0 ≠ 0 ∨ b1 m0 ≠ 0) → ψ (∑ m ∈ Tm, (b0 m + b1 m * y) * ℓ ^ m) ≠ 0 := by
    intro Tm b0 b1 hbm m0 hm0 hm0z hsum0
    have hsum : ∑ m ∈ Tm, (ψ (b0 m) + ψ (b1 m) * yK) * ℓK ^ m = 0 := by
      rw [map_sum] at hsum0
      simpa [map_mul, map_add, map_pow] using hsum0
    let cm : ℕ → F := fun m ↦ if hm : m ∈ Tm then
      ⟨ψ (b0 m) + ψ (b1 m) * yK, add_mem (hwF _ (hRat _ (hbm m hm).1))
        (mul_mem (hwF _ (hRat _ (hbm m hm).2)) hy0)⟩ else 0
    let R : F[X] := ∑ m ∈ Tm, C (cm m) * X ^ m
    have hRℓ : aeval ℓK R = 0 := by
      simp only [R, map_sum, map_mul, aeval_C, aeval_X, map_pow]
      rw [← hsum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [cm, dif_pos hm]
      rfl
    have hR0 : R = 0 := by
      by_contra hR
      exact htrℓ ⟨R, hR, hRℓ⟩
    have hcm0 : cm m0 = 0 := by
      have : R.coeff m0 = cm m0 := by
        simp only [R, finsetSum_coeff, coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single m0]
        · simp
        · intro k _ hk
          rw [if_neg (_root_.Ne.symm hk)]
        · intro h'
          exact absurd hm0 h'
      rw [← this, hR0, coeff_zero]
    have hcm0K := congrArg (fun z : F ↦ (z : K)) hcm0
    simp only [cm, dif_pos hm0] at hcm0K
    obtain ⟨h0, h1⟩ := huniq (hRat _ (hbm m0 hm0).1) (hRat _ (hbm m0 hm0).2) (zero_mem _)
      (zero_mem _) (by
        have : ψ (b0 m0) + ψ (b1 m0) * yK = 0 := hcm0K
        rw [this]
        ring)
    rcases hm0z with h | h
    · exact h ((map_eq_zero ψ).mp h0)
    · exact h ((map_eq_zero ψ).mp h1)
  -- `Δ ≠ 0`
  have hΔK : ((4 * η3 ^ 2 * aF + aF′ ^ 2 : (F⟮ℓK⟯)⟮b⟯) : K) =
      ψ (∑ k ∈ Td, dk k * (if eb then θe else θo) ^ k) := by
    rw [← hD]
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_pow,
      hηtK, haK', map_add, map_mul, map_pow, map_ofNat]
    rfl
  have hΔ0 : (4 * η3 ^ 2 * aF + aF′ ^ 2 : (F⟮ℓK⟯)⟮b⟯) ≠ 0 := by
    intro h0
    have h1 : ψ (∑ k ∈ Td, dk k * (if eb then θe else θo) ^ k) = 0 := by
      rw [← hΔK, h0]
      rfl
    have h2 := hpolyb Td dk (fun k hk ↦ hM2 _ (hdk k hk)) h1 k1 hk1
    rw [hdk1] at h2
    exact hpolyℓ Tm1 b01 b11 hbm1 m1 hm1 hm1z h2
  have heq3 : aeval t A + (algebraMap (F⟮ℓK⟯)⟮b⟯ K β1F * t + algebraMap (F⟮ℓK⟯)⟮b⟯ K β0F) /
      (t ^ 2 + algebraMap (F⟮ℓK⟯)⟮b⟯ K aF) =
      ∑ i ∈ sI, algebraMap (F⟮ℓK⟯)⟮b⟯ K (cF3 i) * logDeriv (u i) + v′ := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(hcF3 i hi).1]), ← heq, hA]
    simp only [map_add, map_sum, map_mul, map_pow, map_div₀, hψb, hψt]
    rfl
  have hρ := quad_residue (F := (F⟮ℓK⟯)⟮b⟯) (K := K) t htrt η3 ht3 hconst3 aF β1F β0F A hΔ0
    sI cF3 u (fun i hi ↦ ⟨hcf _ (hd i hi).2.1, (hd i hi).2.2⟩) (fun i hi ↦ (hcF3 i hi).2) v
    (hcf _ hv) heq3
  -- `ρ₀` is a constant: `N = κ Δ`
  set ρF : (F⟮ℓK⟯)⟮b⟯ := (2 * η3 * aF * β1F + aF′ * β0F) / (4 * η3 ^ 2 * aF + aF′ ^ 2) with hρF
  have hρK : ((ρF : (F⟮ℓK⟯)⟮b⟯) : K)′ = 0 := congrArg Subtype.val hρ
  obtain ⟨κ, hκ⟩ := hcK (ρF : K) hρK
  have hNK : ((2 * η3 * aF * β1F + aF′ * β0F : (F⟮ℓK⟯)⟮b⟯) : K) =
      ψ (∑ k ∈ Tn, nk k * (if eb then θe else θo) ^ k) := by
    rw [← hN]
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, hηtK, haK', map_add,
      map_mul, map_ofNat]
    rfl
  have hNΔ : ψ (∑ k ∈ Tn, nk k * (if eb then θe else θo) ^ k) =
      algebraMap F K κ * ψ (∑ k ∈ Td, dk k * (if eb then θe else θo) ^ k) := by
    have hΔK0 : ((4 * η3 ^ 2 * aF + aF′ ^ 2 : (F⟮ℓK⟯)⟮b⟯) : K) ≠ 0 := fun h0 ↦
      hΔ0 (Subtype.ext h0)
    rw [← hNK, ← hΔK, hκ, hρF, IntermediateField.coe_div, div_mul_cancel₀ _ hΔK0]
  -- the coefficient of `b^{k₀}`
  set κ1 : F⟮ℓK⟯ := algebraMap F F⟮ℓK⟯ κ with hκ1
  have hκ1K : (κ1 : K) = algebraMap F K κ := (IsScalarTower.algebraMap_apply F F⟮ℓK⟯ K κ).symm
  -- the polynomial `∑ (n_k − κ d_k) Xᵏ` over `F(ℓ)` has the root `b`
  let nF : ℕ → F⟮ℓK⟯ := fun k ↦ if hk : k ∈ Tn then ⟨ψ (nk k), hM2 _ (hnk k hk)⟩ else 0
  let dF : ℕ → F⟮ℓK⟯ := fun k ↦ if hk : k ∈ Td then ⟨ψ (dk k), hM2 _ (hdk k hk)⟩ else 0
  let Q : (F⟮ℓK⟯)[X] := ∑ k ∈ Tn, C (nF k) * X ^ k - C κ1 * ∑ k ∈ Td, C (dF k) * X ^ k
  have hQb : aeval b Q = 0 := by
    simp only [Q, map_sub, map_mul, map_sum, aeval_C, aeval_X, map_pow]
    have e1 : ∑ k ∈ Tn, algebraMap F⟮ℓK⟯ K (nF k) * b ^ k =
        ψ (∑ k ∈ Tn, nk k * (if eb then θe else θo) ^ k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [nF, dif_pos hk, map_mul, map_pow, hψb]
      rfl
    have e2 : ∑ k ∈ Td, algebraMap F⟮ℓK⟯ K (dF k) * b ^ k =
        ψ (∑ k ∈ Td, dk k * (if eb then θe else θo) ^ k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [dF, dif_pos hk, map_mul, map_pow, hψb]
      rfl
    have e3 : algebraMap F⟮ℓK⟯ K κ1 = algebraMap F K κ := hκ1K
    rw [e1, e2, e3, hNΔ, sub_self]
  have hQ0 : Q = 0 := by
    by_contra hQ
    exact htrb ⟨Q, hQ, hQb⟩
  have hcoef : Q.coeff k0 = nF k0 := by
    have hd0 : (∑ k ∈ Td, C (dF k) * X ^ k : (F⟮ℓK⟯)[X]).coeff k0 = 0 := by
      simp only [finsetSum_coeff, coeff_C_mul_X_pow]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [if_neg]
      rintro rfl
      exact hk0d hk
    simp only [Q, coeff_sub, coeff_C_mul, hd0, mul_zero, sub_zero, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k0]
    · simp
    · intro k _ hk
      simp [coeff_X_pow, _root_.Ne.symm hk]
    · intro h'
      exact absurd hk0 h'
  have hn0 : ψ (nk k0) = 0 := by
    have h1 : nF k0 = 0 := by rw [← hcoef, hQ0, coeff_zero]
    have h2 := congrArg (fun z : F⟮ℓK⟯ ↦ (z : K)) h1
    simp only [nF, dif_pos hk0] at h2
    exact h2
  rw [hnk0] at hn0
  exact hpolyℓ Tm0 b00 b10 hbm0 m0 hm0 hm0z hn0

end Uni.QRC
