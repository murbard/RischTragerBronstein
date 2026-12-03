import RischTragerBronstein.Mixed.AsinTXCore
import RischTragerBronstein.Liouville.StepResidueTest

/-!
# A pole at a non-constant point of a primitive: the residue at `t = −β`

#823 of the arcsine cluster: `θ₂′ θ₃³/(τ + θ₂)²` (`τ = exp(2x + 1)`, `θ_k = asin(x/k)`) beside an
exact derivative. In a93's tower `F ⊂ F(τ) ⊂ F(τ)(b) ⊂ F(τ)(b)(t)` (`F = C(w, y)` after the first
conic read on a line, `b`, `t` the two arcsines), the integrand is a rational function of the top
primitive `t` with a double pole at the non-constant point `t = −β`, `β ∈ F(τ)`.

* **`lin_residue`** (generic base `F₀`, `t` a primitive transcendental over `F₀`, no new constants):
  a Liouville form of `A(t) + a₂/(t + β)² + a₁/(t + β)` (`A ∈ F₀[t]`, `a₁, a₂, β ∈ F₀`) gives
  `δ = η + β′ ≠ 0` and `ρ′ = 0` for `ρ = (a₁ + (a₂/δ)′)/δ`: the Hermite step `(h/(t + β))′`,
  `h = −a₂/δ`, leaves `A + b₁/(t + β)`, `b₁ = a₁ + (a₂/δ)′`, and the residue test
  (`residueTest_step_primitive`) with `r = C ρ`, `sd = X + β` gives `X + β ∣ C ρ′`.
* **`rs_not_elem`**: the tower of `TXC.tx_not_elem` (`τ` transcendental over `F`, the two primitives
  over `F(τ)` and `F(τ)(b)`), `lin_residue` over `F(τ)(b)`; then `ρ δ³ = N = a₁ δ² + a₂′ δ − a₂ δ′`
  with `ρ` a constant and `δ ∈ F(τ)`: a coefficient `n_{k₀}` (`k₀ ≥ 1`) of `N` as a polynomial in
  `b` over `F(τ)` vanishes (`b` transcendental), and `n_{k₀}`, a Laurent polynomial in `τ` with a
  nonzero coefficient `b₀ + b₁ y` (`b₀, b₁ ∈ ℚ(w)`), does not (`τ` transcendental, `y ∉ C(w)`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni.RSC

open Curves Curves.MT Curves.MT.Front CPoly Sup Biquad

universe u

section Top

variable {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  [Differential F] [Differential K] [DifferentialAlgebra F K]

/-- **The residue at the non-constant point `t = −β`** of `A(t) + a₂/(t + β)² + a₁/(t + β)`: a
Liouville form in `F₀(t)` gives `δ = η + β′ ≠ 0` and `((a₁ + (a₂/δ)′)/δ)′ = 0`. -/
theorem lin_residue (t : K) (htr : Transcendental F t) (η : F) (ht : t′ = algebraMap F K η)
    (hconst : ∀ z ∈ F⟮t⟯, z′ = 0 → z ∈ Set.range (algebraMap F K))
    (β a1 a2 : F) (A : F[X])
    {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → K) (hu : ∀ i ∈ s, u i ∈ F⟮t⟯ ∧ u i ≠ 0)
    (hc : ∀ i ∈ s, (c i)′ = 0) (v : K) (hv : v ∈ F⟮t⟯)
    (heq : aeval t A + algebraMap F K a2 / (t + algebraMap F K β) ^ 2 +
        algebraMap F K a1 / (t + algebraMap F K β) =
      ∑ i ∈ s, algebraMap F K (c i) * logDeriv (u i) + v′) :
    η + β′ ≠ 0 ∧ ((a1 + (a2 / (η + β′))′) / (η + β′))′ = 0 := by
  classical
  set ψ := algebraMap F K with hψ
  have hψd : ∀ z : F, (ψ z)′ = ψ z′ := fun z ↦ by rw [hψ, deriv_algebraMap]
  set B := t + ψ β with hBdef
  have htF : t ∈ F⟮t⟯ := mem_adjoin_simple_self F t
  have hFm : ∀ z : F, ψ z ∈ F⟮t⟯ := fun z ↦ (F⟮t⟯).algebraMap_mem z
  have hBm : B ∈ F⟮t⟯ := add_mem htF (hFm β)
  have hnot : ∀ z : F, t ≠ ψ z := fun z h ↦ htr (by rw [h]; exact isAlgebraic_algebraMap z)
  have hB0 : B ≠ 0 := fun h0 ↦ hnot (-β) (by rw [map_neg]; linear_combination h0)
  set δ := η + β′ with hδdef
  have hBd : B′ = ψ δ := by rw [hBdef, map_add, ht, hψd, hδdef, map_add]
  have hδ0 : δ ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := hconst B hBm (by rw [hBd, h0, map_zero])
    exact hnot (f - β) (by rw [map_sub, hf, hBdef]; ring)
  have hδK : ψ δ ≠ 0 := (map_ne_zero ψ).mpr hδ0
  refine ⟨hδ0, ?_⟩
  set q := (a2 / δ)′ with hqdef
  set b1 := a1 + q with hb1
  set ρ := b1 / δ with hρ
  -- the Hermite step: `v₁ = v − h/B`, `h = −a₂/δ`
  have hv' : v - ψ (-(a2 / δ)) / B ∈ F⟮t⟯ := sub_mem hv (div_mem (hFm _) hBm)
  have hdiv : (ψ (-(a2 / δ)) / B)′ = -ψ q / B + ψ a2 / B ^ 2 := by
    rw [Derivation.leibniz_div, hBd, hψd]
    simp only [smul_eq_mul]
    have e1 : (-(a2 / δ))′ = -q := by rw [hqdef, map_neg]
    rw [e1, map_neg, map_neg, map_div₀]
    field_simp
    ring
  have hkey : aeval t A + ψ b1 / B =
      ∑ i ∈ s, ψ (c i) * logDeriv (u i) + (v - ψ (-(a2 / δ)) / B)′ := by
    rw [map_sub, hdiv, hb1, map_add]
    linear_combination heq
  -- the residue test at `sd = X + β`
  have hsq : Squarefree (X + C β : F[X]) :=
    (irreducible_of_degree_eq_one (degree_X_add_C β)).squarefree
  have hms : mapCoeffs (X + C β : F[X]) = C β′ := by
    rw [map_add, mapCoeffs_X, mapCoeffs_C, zero_add]
  have hds : derivative (X + C β : F[X]) = 1 := by
    rw [derivative_add, derivative_X, derivative_C, add_zero]
  have hρδ : ρ * (β′ + η) = b1 := by
    rw [hρ, show β′ + η = δ by rw [hδdef]; ring]
    field_simp
  have hdvd := residueTest_step_primitive (F := F) (E := K) t htr η ht hconst s c u hu hc
    (v - ψ (-(a2 / δ)) / B) hv' (A * (X + C β) + C b1) (X + C β) (C ρ) hsq (by
      rw [hms, hds, mul_one]
      refine ⟨-A, ?_⟩
      have e : C ρ * (C β′ + C η) - (A * (X + C β) + C b1) = C (ρ * (β′ + η)) - C b1 -
          A * (X + C β) := by
        simp only [C_mul, C_add]
        ring
      rw [e, hρδ]
      ring) (by
      rw [map_add, map_mul, aeval_C, map_add, aeval_X, aeval_C, ← hBdef, ← hkey]
      field_simp
      rfl)
  have hT : residueTest (C ρ) (X + C β : F[X]) = C ρ′ := by
    unfold residueTest
    rw [mapCoeffs_C, derivative_C, hds, mul_one, zero_mul, sub_zero]
  rw [hT] at hdvd
  by_contra hρ'
  have hu1 : IsUnit (C ρ′ : F[X]) := isUnit_C.mpr (Ne.isUnit hρ')
  have hdeg := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_unit hdvd hu1)
  rw [natDegree_X_add_C] at hdeg
  exact one_ne_zero hdeg

end Top

set_option maxHeartbeats 3200000 in
/-- **A double pole at `t = −β` over the tower of `tx_not_elem`: not elementary by its residue.**
The data of `TXC.tx_not_elem` for `F = C(w, y)`, `τ`, `θ_e`, `θ_o`; `b`, `t` the two primitives
(`eb`); the integrand `∑ c_k bⁱ tʲ + a₂/(t + β)² + a₁/(t + β)` with `c_k, β ∈ C(w, y, τ)`,
`a₁, a₂ ∈ C(w, y, τ, b)`; `δ = (t + β)′`, `a₁ δ² + a₂′ δ − a₂ δ′ = ∑ n_k bᵏ`, `n_k ∈ C(w, y, τ)`,
and for some `k₀ ≥ 1` `n_{k₀} = (∑ₘ (b₀ₘ + b₁ₘ y) τᵐ)/τⁿ` (`b₀ₘ, b₁ₘ ∈ C(w)`) with a nonzero
`b₀ₘ₀` or `b₁ₘ₀`. -/
theorem rs_not_elem {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (w y θe θo τ : E) (hw : w′ = 1) (p : CPoly ℚ)
    (hsqc : squarefreeCheck p = true) (hlen : 1 < (trim p).length)
    (hy : y ^ 2 = aeval w (toPoly p))
    (re se : ℚ[X]) (hθe : θe′ = aeval w re / aeval w se) (hse : Squarefree se)
    (hdeg : re.degree < se.degree) (hre : re ≠ 0)
    (qn mq Mq : ℚ[X]) (cq : ℚ) (hcq : cq ≠ 0)
    (hθo : θo′ = (cq : E) * (aeval w qn / aeval w (mq * Mq)) / y)
    (hmq : 0 < mq.natDegree) (hmqsq : Squarefree mq) (hq1 : IsCoprime mq Mq)
    (hq2 : IsCoprime mq qn) (hq3 : IsCoprime mq (toPoly p)) (hMq : Mq ≠ 0)
    (Gn Gd μ : CPoly ℚ) (hτ0 : τ ≠ 0)
    (hτ : τ′ = aeval w (toPoly Gn) / aeval w (toPoly Gd) * τ)
    (hGn0 : toPoly Gn ≠ 0) (hGd0 : toPoly Gd ≠ 0) (hcop : IsCoprime (toPoly Gn) (toPoly Gd))
    (hcert : hyperexpMonomialCheck Gn Gd μ = true)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({w, y, θe, θo, τ} : Set E))
    (eb : Bool) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → E)
    (hc : ∀ k ∈ S, c k ∈ adjoin Kc ({w, y, τ} : Set E))
    (β a1 a2 δ : E) (hβ : β ∈ adjoin Kc ({w, y, τ} : Set E))
    (ha1 : a1 ∈ adjoin Kc ({w, y, τ, if eb then θe else θo} : Set E))
    (ha2 : a2 ∈ adjoin Kc ({w, y, τ, if eb then θe else θo} : Set E))
    (hδ : δ = ((if eb then θo else θe) + β)′)
    (Tk : Finset ℕ) (nk : ℕ → E) (hnk : ∀ k ∈ Tk, nk k ∈ adjoin Kc ({w, y, τ} : Set E))
    (hN : a1 * δ ^ 2 + a2′ * δ - a2 * δ′ = ∑ k ∈ Tk, nk k * (if eb then θe else θo) ^ k)
    (k0 : ℕ) (hk0 : k0 ∈ Tk) (hk00 : k0 ≠ 0)
    (Tm : Finset ℕ) (b0 b1 : ℕ → E)
    (hbm : ∀ m ∈ Tm, b0 m ∈ adjoin Kc ({w} : Set E) ∧ b1 m ∈ adjoin Kc ({w} : Set E)) (nn : ℕ)
    (hnk0 : nk k0 = (∑ m ∈ Tm, (b0 m + b1 m * y) * τ ^ m) / τ ^ nn)
    (m0 : ℕ) (hm0 : m0 ∈ Tm) (hm0z : b0 m0 ≠ 0 ∨ b1 m0 ≠ 0) :
    ¬HasElementaryIntegral (∑ k ∈ S, c k * (if eb then θe else θo) ^ k.1 *
        (if eb then θo else θe) ^ k.2 +
      a2 / ((if eb then θo else θe) + β) ^ 2 + a1 / ((if eb then θo else θe) + β)) := by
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
  -- `η_e`, `q_o`, `η_o`
  set ηe : K := aeval wK re / aeval wK se with hηe
  set qo : K := (cq : K) * (aeval wK qn / aeval wK (mq * Mq)) with hqo
  have hηem : ηe ∈ Cc⟮wK⟯ := div_mem (hpolK re) (hpolK se)
  have hqom : qo ∈ Cc⟮wK⟯ := mul_mem (by
      have := (Cc⟮wK⟯).algebraMap_mem (algebraMap ℚ Cc cq)
      simpa using this) (div_mem (hpolK qn) (hpolK _))
  have hθeK : (ψ θe)′ = ηe := by rw [hψd, hθe, map_div₀, haevK, haevK]
  have hθoK : (ψ θo)′ = qo / yK := by
    rw [hψd, hθo, map_div₀, map_mul, map_div₀, haevK, haevK, map_ratCast]
  set ηeF : F := ⟨ηe, hwF _ hηem⟩
  set ηoF : F := ⟨qo / yK, div_mem (hwF _ hqom) hy0⟩
  -- the relations in `F`, split
  have hyT : T.S.y ^ 2 = aeval T.S.x (toPoly p) := by rw [hSx, hSy]; exact hyK2
  have noRel : ∀ (a0 a1 : K), a0 ∈ Cc⟮wK⟯ → a1 ∈ Cc⟮wK⟯ → ∀ (ke ko : Cc) (d : K), d ∈ F →
      a0 + a1 * yK = d′ + algebraMap Cc K ke * ηe + algebraMap Cc K ko * (qo / yK) →
      ∃ d0 d1 : K, d0 ∈ Cc⟮wK⟯ ∧ d1 ∈ Cc⟮wK⟯ ∧ a0 = d0′ + algebraMap Cc K ke * ηe ∧
        a1 * aeval wK (toPoly p) = d1′ * aeval wK (toPoly p) +
          d1 * aeval wK (derivative (toPoly p)) / 2 + algebraMap Cc K ko * qo := by
    intro a0 a1 ha0 ha1 ke ko d hd h
    have h' := TPC.split_rel T p hsqc hlen hyT a0 a1 ηe qo (hSx ▸ ha0) (hSx ▸ ha1) (hSx ▸ hηem)
      (hSx ▸ hqom) ke ko d hd (by rw [hSy]; exact h)
    rw [hSx] at h'
    exact h'
  have hP0 : aeval wK (toPoly p) ≠ 0 := by
    intro h0
    have : yK = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [hyK2, h0])
    have hny := no_sqrt hCc0 wK hwK' p hsqc hlen 0 (zero_mem _)
    apply hny
    simp only [Biquad.P, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact h0.symm
  have hyK0 : yK ≠ 0 := fun h0 ↦ hP0 (by rw [← hyK2, h0]; ring)
  -- `η_e` is not `d′ + k η_o`
  have hEnot : ∀ (k : Cc) (d : K), d ∈ F → ηe ≠ d′ + algebraMap Cc K k * (qo / yK) := by
    intro k d hd h
    obtain ⟨d0, -, hd0, -, h0, -⟩ := noRel ηe 0 hηem (zero_mem _) 0 k d hd (by
      rw [zero_mul, add_zero, map_zero, zero_mul, add_zero]; exact h)
    refine TPC.even_cert hCc0 wK hwK' 0 (re.map (algebraMap ℚ Cc)) (se.map (algebraMap ℚ Cc))
      (re.map (algebraMap ℚ Cc)) (TPC.map_sq hse) (by rw [degree_map, degree_map]; exact hdeg)
      (by rw [degree_map, degree_map]; exact hdeg) 0 (by
        rw [map_zero, zero_mul]
        exact (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hre) d0 hd0 ?_
    rw [haevC, haevC, derivative_zero, map_zero, zero_add, map_zero, zero_mul, add_zero]
    rw [map_zero, zero_mul, add_zero] at h0
    exact h0
  -- `η_o` is not `d′ + k η_e`
  have hOnot : ∀ (k : Cc) (d : K), d ∈ F → qo / yK ≠ d′ + algebraMap Cc K k * ηe := by
    intro k d hd h
    have hqP : qo / aeval wK (toPoly p) ∈ Cc⟮wK⟯ := div_mem hqom (hpolK _)
    obtain ⟨-, d1, -, hd1, -, h1⟩ := noRel 0 (qo / aeval wK (toPoly p)) (zero_mem _) hqP k 0 d hd
      (by
        rw [zero_add, map_zero, zero_mul, add_zero, ← h, ← hyK2]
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
  -- the splitting of `F` (for the Risch equation)
  have hdec : ∀ d ∈ F, ∃ d0 d1 : K, d0 ∈ Cc⟮wK⟯ ∧ d1 ∈ Cc⟮wK⟯ ∧ d = d0 + d1 * yK := by
    intro d hd
    have h' := EXC.decomp T p hsqc hlen hyT d hd
    rw [hSx, hSy] at h'
    exact h'
  have huniq : ∀ {a0 a1 b0 b1 : K}, a0 ∈ Cc⟮wK⟯ → a1 ∈ Cc⟮wK⟯ → b0 ∈ Cc⟮wK⟯ → b1 ∈ Cc⟮wK⟯ →
      a0 + a1 * yK = b0 + b1 * yK → a0 = b0 ∧ a1 = b1 := fun ha0 ha1 hb0 hb1 h ↦
    EXC.uniq hCc0 wK yK hwK' p hsqc hlen hyK2 ha0 ha1 hb0 hb1 h
  have hder : ∀ d0 d1 : K, (d0 + d1 * yK)′ = d0′ + (d1′ + d1 * (aeval wK (derivative (toPoly p)) /
      (2 * aeval wK (toPoly p)))) * yK := fun d0 d1 ↦ EXC.deriv_split wK yK hwK' p hyK2 hyK0 d0 d1
  have hdm : ∀ d ∈ Cc⟮wK⟯, d′ ∈ Cc⟮wK⟯ := fun d hd ↦ EXC.deriv_mem_adj wK hwK' d hd
  set Pq : K := aeval wK (derivative (toPoly p)) / (2 * aeval wK (toPoly p)) with hPq
  have hPqm : Pq ∈ Cc⟮wK⟯ := div_mem (hpolK _) (mul_mem (by
    have := (Cc⟮wK⟯).algebraMap_mem (2 : Cc)
    simpa using this) (hpolK _))
  -- `τ`
  set ηT : K := aeval wK (toPoly Gn) / aeval wK (toPoly Gd) with hηT
  have hηTm : ηT ∈ Cc⟮wK⟯ := div_mem (hpolK _) (hpolK _)
  set τK := ψ τ with hτKdef
  have hτK : τK′ = ηT * τK := by rw [hτKdef, hψd, hτ, map_mul, map_div₀, haevK, haevK]
  have hτK0 : τK ≠ 0 := (map_ne_zero ψ).mpr hτ0
  set ηTF : F := ⟨ηT, hwF _ hηTm⟩
  have hcK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z hz ↦
    ⟨algebraMap Cc F ⟨z, hz⟩, rfl⟩
  -- (1) `τ` is transcendental over `F`
  have hτF : τK′ = algebraMap F K ηTF * τK := hτK
  have htrτ : Transcendental F τK := by
    refine transcendental_exponential ηTF hτK0 hτF fun m hm b hb ↦ ?_
    have hbK : (b : K)′ = (m : K) * ηT * b := by
      have := congrArg Subtype.val hb
      simp at this
      exact this
    obtain ⟨b0, b1, hb0, hb1, hbe⟩ := hdec b b.2
    rw [hbe, hder] at hbK
    obtain ⟨h0, h1⟩ := huniq (hdm _ hb0)
      (add_mem (hdm _ hb1) (mul_mem hb1 hPqm))
      (mul_mem (mul_mem (IntermediateField.natCast_mem _ m) hηTm) hb0)
      (mul_mem (mul_mem (IntermediateField.natCast_mem _ m) hηTm) hb1) (by linear_combination hbK)
    have hb00 : b0 = 0 := EXC.hom_zero hCc0 wK hwK' Gn Gd μ hGn0 hGd0 hcop hcert (m : ℤ)
      (by exact_mod_cast hm) b0 hb0 (by rw [h0]; push_cast; ring)
    have hz : b1 ^ 2 * aeval wK (toPoly p) = 0 := by
      refine EXC.hom_zero hCc0 wK hwK' Gn Gd μ hGn0 hGd0 hcop hcert (2 * m : ℤ)
        (by exact_mod_cast mul_ne_zero two_ne_zero hm) _
        (mul_mem (pow_mem hb1 2) (hpolK _)) ?_
      rw [Derivation.leibniz, Derivation.leibniz_pow, deriv_aeval_rat wK hwK']
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_one_sub_one, pow_one]
      have h1' : b1′ = m * ηT * b1 - b1 * Pq := by linear_combination h1
      rw [h1', hPq]
      field_simp
      push_cast
      ring
    have hb10 : b1 = 0 := by
      rcases mul_eq_zero.mp hz with h | h
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      · exact absurd h hP0
    apply Subtype.ext
    rw [hbe, hb00, hb10]
    simp
  -- `F₁ = F(τ)`
  have hwτ : τK′ = aeval τK (C ηTF * X) := by rw [map_mul, aeval_C, aeval_X, hτF]
  let _ := algebraAdjoinSimple (F := F) τK
  let _ : Differential F⟮τK⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple τK _ hwτ)
  have hDA2E : DifferentialAlgebra F⟮τK⟯ K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple τK _ hwτ)
  have hchar2 : CharZero F⟮τK⟯ :=
    charZero_of_injective_algebraMap (algebraMap F F⟮τK⟯).injective
  have hconstτ : ∀ z ∈ F⟮τK⟯, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z _ hz ↦ hcK z hz
  -- a derivative in `F(τ)` of an element of `F` is one in `F`
  have hlift : ∀ (α : F) (z : K), z ∈ F⟮τK⟯ → z′ = algebraMap F K α → ∃ d : F, α = d′ := by
    intro α z hz hzα
    obtain ⟨_e, _m, d, -, hrel⟩ := liouville_step_exponential (F := F) τK htrτ ηTF hτF hconstτ
      (∅ : Finset Empty) (fun _ ↦ 0) (fun _ ↦ 1) (by simp) z hz α (by
        rw [Finset.sum_empty, zero_add, hzα])
    simp only [Finset.sum_empty, zero_add, zero_mul] at hrel
    exact ⟨d, hrel⟩
  have hcmF : ∀ k : Cc, algebraMap Cc K k ∈ F := fun k ↦ (F).algebraMap_mem k
  have hEnot1 : ∀ (k : Cc) (d : K), d ∈ F⟮τK⟯ → ηe ≠ d′ + algebraMap Cc K k * (qo / yK) := by
    intro k d hd h
    obtain ⟨d2, hd2⟩ := hlift (ηeF - ⟨algebraMap Cc K k, hcmF k⟩ * ηoF) d hd (by
      change d′ = ηe - algebraMap Cc K k * (qo / yK)
      rw [h]; ring)
    have hK := congrArg Subtype.val hd2
    change ηe - algebraMap Cc K k * (qo / yK) = (d2 : K)′ at hK
    exact hEnot k d2 d2.2 (by rw [← hK]; ring)
  have hOnot1 : ∀ (k : Cc) (d : K), d ∈ F⟮τK⟯ → qo / yK ≠ d′ + algebraMap Cc K k * ηe := by
    intro k d hd h
    obtain ⟨d2, hd2⟩ := hlift (ηoF - ⟨algebraMap Cc K k, hcmF k⟩ * ηeF) d hd (by
      change d′ = qo / yK - algebraMap Cc K k * ηe
      rw [h]; ring)
    have hK := congrArg Subtype.val hd2
    change qo / yK - algebraMap Cc K k * ηe = (d2 : K)′ at hK
    exact hOnot k d2 d2.2 (by rw [← hK]; ring)
  -- the primitives `b`, `t` over `F₁`
  have hcK1 : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap F⟮τK⟯ K) := fun z hz ↦ by
    obtain ⟨f, rfl⟩ := hcK z hz
    exact ⟨algebraMap F F⟮τK⟯ f, (IsScalarTower.algebraMap_apply F F⟮τK⟯ K f).symm⟩
  have hcC1 : ∀ z : F⟮τK⟯, z′ = 0 → ∃ c : Cc, (z : K) = algebraMap Cc K c := fun z hz ↦
    ⟨⟨(z : K), congrArg Subtype.val hz⟩, rfl⟩
  set b : K := if eb then ψ θe else ψ θo with hbdef
  set t : K := if eb then ψ θo else ψ θe with htdef
  set ηbF : F := if eb then ηeF else ηoF with hηbF
  set ηtF : F := if eb then ηoF else ηeF with hηtF
  set ηb1 : F⟮τK⟯ := algebraMap F F⟮τK⟯ ηbF with hηb1
  set ηt1 : F⟮τK⟯ := algebraMap F F⟮τK⟯ ηtF with hηt1
  have hb1K : algebraMap F⟮τK⟯ K ηb1 = algebraMap F K ηbF :=
    (IsScalarTower.algebraMap_apply F F⟮τK⟯ K ηbF).symm
  have ht1K : algebraMap F⟮τK⟯ K ηt1 = algebraMap F K ηtF :=
    (IsScalarTower.algebraMap_apply F F⟮τK⟯ K ηtF).symm
  have hb : b′ = algebraMap F⟮τK⟯ K ηb1 := by
    rw [hb1K]
    cases eb
    · exact hθoK
    · exact hθeK
  have ht : t′ = algebraMap F⟮τK⟯ K ηt1 := by
    rw [ht1K]
    cases eb
    · exact hθeK
    · exact hθoK
  have hndb : ∀ z : F⟮τK⟯, z′ ≠ ηb1 := by
    intro z hz
    have hzK : (z : K)′ = algebraMap F K ηbF := by
      rw [← hb1K]
      exact congrArg Subtype.val hz
    cases eb
    · exact hOnot1 0 z z.2 (by rw [map_zero, zero_mul, add_zero]; exact hzK.symm)
    · exact hEnot1 0 z z.2 (by rw [map_zero, zero_mul, add_zero]; exact hzK.symm)
  have htrb : Transcendental F⟮τK⟯ b := transcendental_primitive ηb1 hb hndb
  have hw1 : b′ = aeval b (C ηb1 : F⟮τK⟯[X]) := by rw [aeval_C, hb]
  let _ := algebraAdjoinSimple (F := F⟮τK⟯) b
  let _ : Differential (F⟮τK⟯)⟮b⟯ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple b (C ηb1) hw1)
  have hDA3E : DifferentialAlgebra (F⟮τK⟯)⟮b⟯ K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple b (C ηb1) hw1)
  have hconst1 : ∀ z ∈ (F⟮τK⟯)⟮b⟯, z′ = 0 → z ∈ Set.range (algebraMap F⟮τK⟯ K) :=
    fun z _ hz ↦ hcK1 z hz
  have hα : ∀ c₀ d : F⟮τK⟯, c₀′ = 0 → ηt1 ≠ c₀ * ηb1 + d′ := by
    intro c₀ d hc₀ h
    obtain ⟨c, hc'⟩ := hcC1 c₀ hc₀
    have hK : algebraMap F K ηtF = (d : K)′ + algebraMap Cc K c * algebraMap F K ηbF := by
      have := congrArg Subtype.val h
      change algebraMap F⟮τK⟯ K ηt1 = (c₀ : K) * algebraMap F⟮τK⟯ K ηb1 + (d : K)′ at this
      rw [← hb1K, ← ht1K, this, hc']
      ring
    cases eb
    · exact hEnot1 c d d.2 hK
    · exact hOnot1 c d d.2 hK
  have htrt : Transcendental (F⟮τK⟯)⟮b⟯ t :=
    transcendental_second_primitive b t htrb ηb1 ηt1 hb ht hconst1 hα fun _ ↦ rfl
  -- the Liouville form in `F₁(b)(t)`
  set B : IntermediateField (F⟮τK⟯)⟮b⟯ K := ((F⟮τK⟯)⟮b⟯)⟮t⟯ with hB
  have hbB : b ∈ B := B.algebraMap_mem ⟨b, mem_adjoin_simple_self F⟮τK⟯ b⟩
  have htB : t ∈ B := mem_adjoin_simple_self _ t
  have hF1B : ∀ z ∈ F⟮τK⟯, z ∈ B := fun z hz ↦
    B.algebraMap_mem (algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ ⟨z, hz⟩)
  have hFF1 : ∀ z ∈ F, z ∈ F⟮τK⟯ := fun z hz ↦ (F⟮τK⟯).algebraMap_mem ⟨z, hz⟩
  have hτF1 : τK ∈ F⟮τK⟯ := mem_adjoin_simple_self F τK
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
    have : adjoin Kc ({w, y, θe, θo, τ} : Set E) ≤ M1 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl | rfl | rfl)
      · exact hF1B _ (hFF1 _ hx0)
      · exact hF1B _ (hFF1 _ hy0)
      · exact hθeB
      · exact hθoB
      · exact hF1B _ hτF1)
    exact this (hgen z)
  have hcf : ∀ z ∈ constField E K, z ∈ B := by
    let N : IntermediateField E K := { B.toSubfield with algebraMap_mem' := hEB }
    have : constField E K ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBc z hz
    exact fun z hz ↦ this hz
  -- the coefficients in `F₁`
  let M2 : IntermediateField Kc E :=
    { carrier := {k | ψ k ∈ F⟮τK⟯}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ F⟮τK⟯; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ F⟮τK⟯; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ F⟮τK⟯; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ F⟮τK⟯; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun k ↦ hFF1 _ (by
        obtain ⟨f, hf⟩ := hcK _ (hKc k)
        rw [← hf]
        exact f.2)
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ F⟮τK⟯; rw [map_inv₀]; exact inv_mem hk }
  -- the base `F(τ)(b)` and the images of the data
  have hF1B0 : ∀ z ∈ F⟮τK⟯, z ∈ (F⟮τK⟯)⟮b⟯ := fun z hz ↦ ((F⟮τK⟯)⟮b⟯).algebraMap_mem ⟨z, hz⟩
  have hbB0 : b ∈ (F⟮τK⟯)⟮b⟯ := mem_adjoin_simple_self _ b
  have hψb : ψ (if eb then θe else θo) = b := by rw [hbdef]; cases eb <;> rfl
  have hψt : ψ (if eb then θo else θe) = t := by rw [htdef]; cases eb <;> rfl
  have hM2 : ∀ z ∈ adjoin Kc ({w, y, τ} : Set E), ψ z ∈ F⟮τK⟯ := by
    have : adjoin Kc ({w, y, τ} : Set E) ≤ M2 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl)
      · exact hFF1 _ hx0
      · exact hFF1 _ hy0
      · exact hτF1)
    exact fun z hz ↦ this hz
  let M3 : IntermediateField Kc E :=
    { carrier := {k | ψ k ∈ (F⟮τK⟯)⟮b⟯}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ (F⟮τK⟯)⟮b⟯; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ (F⟮τK⟯)⟮b⟯; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ (F⟮τK⟯)⟮b⟯; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ (F⟮τK⟯)⟮b⟯; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun k ↦ hF1B0 _ (M2.algebraMap_mem k)
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ (F⟮τK⟯)⟮b⟯; rw [map_inv₀]; exact inv_mem hk }
  have hM3 : ∀ z ∈ adjoin Kc ({w, y, τ, if eb then θe else θo} : Set E),
      ψ z ∈ (F⟮τK⟯)⟮b⟯ := by
    have : adjoin Kc ({w, y, τ, if eb then θe else θo} : Set E) ≤ M3 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl | rfl)
      · exact hF1B0 _ (hFF1 _ hx0)
      · exact hF1B0 _ (hFF1 _ hy0)
      · exact hF1B0 _ hτF1
      · change ψ _ ∈ (F⟮τK⟯)⟮b⟯
        rw [hψb]
        exact hbB0)
    exact fun z hz ↦ this hz
  have hchar3 : CharZero (F⟮τK⟯)⟮b⟯ :=
    charZero_of_injective_algebraMap (algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯).injective
  have hK1 : ∀ z : F⟮τK⟯, algebraMap (F⟮τK⟯)⟮b⟯ K (algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ z) =
      algebraMap F⟮τK⟯ K z := fun z ↦
    (IsScalarTower.algebraMap_apply F⟮τK⟯ (F⟮τK⟯)⟮b⟯ K z).symm
  set η3 : (F⟮τK⟯)⟮b⟯ := algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ ηt1 with hη3
  have ht3 : t′ = algebraMap (F⟮τK⟯)⟮b⟯ K η3 := by rw [hη3, hK1]; exact ht
  have hconst3 : ∀ z ∈ ((F⟮τK⟯)⟮b⟯)⟮t⟯, z′ = 0 →
      z ∈ Set.range (algebraMap (F⟮τK⟯)⟮b⟯ K) := fun z _ hz ↦ by
    obtain ⟨f, rfl⟩ := hcK1 z hz
    exact ⟨algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ f, hK1 f⟩
  set βF : (F⟮τK⟯)⟮b⟯ := ⟨ψ β, hF1B0 _ (hM2 β hβ)⟩ with hβF
  set a1F : (F⟮τK⟯)⟮b⟯ := ⟨ψ a1, hM3 a1 ha1⟩ with ha1F
  set a2F : (F⟮τK⟯)⟮b⟯ := ⟨ψ a2, hM3 a2 ha2⟩ with ha2F
  let cB : ℕ × ℕ → (F⟮τK⟯)⟮b⟯ := fun k ↦ if hk : k ∈ S then
    ⟨ψ (c k) * b ^ k.1, mul_mem (hF1B0 _ (hM2 _ (hc k hk))) (pow_mem hbB0 _)⟩ else 0
  let A : ((F⟮τK⟯)⟮b⟯)[X] := ∑ k ∈ S, C (cB k) * X ^ k.2
  have hA : aeval t A = ∑ k ∈ S, ψ (c k) * b ^ k.1 * t ^ k.2 := by
    simp only [A, map_sum, map_mul, aeval_C, aeval_X, map_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [cB, dif_pos hk]
    rfl
  -- the constants of the Liouville form, in `F(τ)(b)`
  have hex : ∀ i, ∃ f : (F⟮τK⟯)⟮b⟯, i ∈ sI → algebraMap (F⟮τK⟯)⟮b⟯ K f = cc i ∧ f′ = 0 :=
    fun i ↦ by
      by_cases hi : i ∈ sI
      · have hcF : cc i ∈ F := by
          obtain ⟨f, hf⟩ := hcK (cc i) (hd i hi).1
          rw [← hf]
          exact f.2
        exact ⟨⟨cc i, hF1B0 _ (hFF1 _ hcF)⟩, fun _ ↦ ⟨rfl, Subtype.ext (hd i hi).1⟩⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
  choose cF3 hcF3 using hex
  have heq3 : aeval t A + algebraMap (F⟮τK⟯)⟮b⟯ K a2F / (t + algebraMap (F⟮τK⟯)⟮b⟯ K βF) ^ 2 +
      algebraMap (F⟮τK⟯)⟮b⟯ K a1F / (t + algebraMap (F⟮τK⟯)⟮b⟯ K βF) =
      ∑ i ∈ sI, algebraMap (F⟮τK⟯)⟮b⟯ K (cF3 i) * logDeriv (u i) + v′ := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(hcF3 i hi).1]), ← heq, hA]
    simp only [map_add, map_sum, map_mul, map_pow, map_div₀, hψb, hψt]
    rfl
  obtain ⟨hδ0, hρ⟩ := lin_residue (F := (F⟮τK⟯)⟮b⟯) (K := K) t htrt η3 ht3 hconst3 βF a1F a2F A
    sI cF3 u (fun i hi ↦ ⟨hcf _ (hd i hi).2.1, (hd i hi).2.2⟩) (fun i hi ↦ (hcF3 i hi).2) v
    (hcf _ hv) heq3
  -- `ρ` is a constant, `ρ δ³ = N`
  set δF : (F⟮τK⟯)⟮b⟯ := η3 + βF′ with hδF
  set ρF : (F⟮τK⟯)⟮b⟯ := (a1F + (a2F / δF)′) / δF with hρF
  have hρK : ((ρF : (F⟮τK⟯)⟮b⟯) : K)′ = 0 := congrArg Subtype.val hρ
  obtain ⟨κ, hκ⟩ := hcK (ρF : K) hρK
  have hδK : ((δF : (F⟮τK⟯)⟮b⟯) : K) = ψ δ := by
    have e1 : ((δF : (F⟮τK⟯)⟮b⟯) : K) = t′ + (ψ β)′ := by rw [ht3]; rfl
    rw [e1, hδ, ← hψd, map_add, hψt, map_add]
  have hδK0 : ψ δ ≠ 0 := by
    rw [← hδK]
    exact fun h0 ↦ hδ0 (Subtype.ext h0)
  have hρv : ((ρF : (F⟮τK⟯)⟮b⟯) : K) = (ψ a1 + (ψ a2 / ψ δ)′) / ψ δ := by
    rw [← hδK]
    rfl
  have hNK : ψ (∑ k ∈ Tk, nk k * (if eb then θe else θo) ^ k) =
      algebraMap F K κ * (ψ δ) ^ 3 := by
    rw [← hN, hκ, hρv]
    simp only [map_add, map_sub, map_mul, map_pow, hψd]
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    simp only [hψd]
    ring
  -- a polynomial in `b` over `F(τ)` with the root `b`
  set δ1 : F⟮τK⟯ := ηt1 + (⟨ψ β, hM2 β hβ⟩ : F⟮τK⟯)′ with hδ1
  have hδ1K : ((δ1 : F⟮τK⟯) : K) = ψ δ := by
    rw [← hδK]
    have e1 : ((δ1 : F⟮τK⟯) : K) = algebraMap F⟮τK⟯ K ηt1 + (ψ β)′ := rfl
    have e2 : ((δF : (F⟮τK⟯)⟮b⟯) : K) = algebraMap (F⟮τK⟯)⟮b⟯ K η3 + (ψ β)′ := rfl
    rw [e1, e2, hη3, hK1]
  let nF : ℕ → F⟮τK⟯ := fun k ↦ if hk : k ∈ Tk then ⟨ψ (nk k), hM2 _ (hnk k hk)⟩ else 0
  let Q : (F⟮τK⟯)[X] := ∑ k ∈ Tk, C (nF k) * X ^ k - C (algebraMap F F⟮τK⟯ κ * δ1 ^ 3)
  have hQb : aeval b Q = 0 := by
    simp only [Q, map_sub, map_sum, map_mul, aeval_C, aeval_X, map_pow]
    have e1 : ∀ k ∈ Tk, algebraMap F⟮τK⟯ K (nF k) * b ^ k = ψ (nk k) * b ^ k := fun k hk ↦ by
      simp only [nF, dif_pos hk]
      rfl
    rw [Finset.sum_congr rfl e1]
    have e2 : algebraMap F⟮τK⟯ K (algebraMap F F⟮τK⟯ κ) = algebraMap F K κ :=
      (IsScalarTower.algebraMap_apply F F⟮τK⟯ K κ).symm
    have e3 : algebraMap F⟮τK⟯ K δ1 = ψ δ := hδ1K
    rw [e2, e3, ← hNK, map_sum]
    simp only [map_mul, map_pow, hψb, sub_self]
  have hQ0 : Q = 0 := by
    by_contra hQ
    exact htrb ⟨Q, hQ, hQb⟩
  have hcoef : Q.coeff k0 = nF k0 := by
    simp only [Q, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C, if_neg hk00, sub_zero]
    rw [Finset.sum_eq_single k0]
    · simp
    · intro k _ hk
      rw [if_neg (Ne.symm hk)]
    · intro h'
      exact absurd hk0 h'
  have hn0 : ψ (nk k0) = 0 := by
    have h1 : nF k0 = 0 := by rw [← hcoef, hQ0, coeff_zero]
    have h2 := congrArg (fun z : F⟮τK⟯ ↦ (z : K)) h1
    simp only [nF, dif_pos hk0] at h2
    exact h2
  -- a Laurent polynomial in `τ` over `F` with a nonzero coefficient
  rw [hnk0, map_div₀, div_eq_zero_iff] at hn0
  have hsum : ∑ m ∈ Tm, (ψ (b0 m) + ψ (b1 m) * yK) * τK ^ m = 0 := by
    rcases hn0 with h | h
    · rw [map_sum] at h
      simpa [map_mul, map_add, map_pow] using h
    · exact absurd h (by rw [map_pow]; exact pow_ne_zero _ hτK0)
  let cm : ℕ → F := fun m ↦ if hm : m ∈ Tm then
    ⟨ψ (b0 m) + ψ (b1 m) * yK, add_mem (hwF _ (hRat _ (hbm m hm).1))
      (mul_mem (hwF _ (hRat _ (hbm m hm).2)) hy0)⟩ else 0
  let R : F[X] := ∑ m ∈ Tm, C (cm m) * X ^ m
  have hRτ : aeval τK R = 0 := by
    simp only [R, map_sum, map_mul, aeval_C, aeval_X, map_pow]
    rw [← hsum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [cm, dif_pos hm]
    rfl
  have hR0 : R = 0 := by
    by_contra hR
    exact htrτ ⟨R, hR, hRτ⟩
  have hcm0 : cm m0 = 0 := by
    have : R.coeff m0 = cm m0 := by
      simp only [R, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single m0]
      · simp
      · intro k _ hk
        rw [if_neg (Ne.symm hk)]
      · intro h'
        exact absurd hm0 h'
    rw [← this, hR0, coeff_zero]
  have hcm0K := congrArg (fun z : F ↦ (z : K)) hcm0
  simp only [cm, dif_pos hm0] at hcm0K
  obtain ⟨h0, h1⟩ := huniq (hRat _ (hbm m0 hm0).1) (hRat _ (hbm m0 hm0).2) (zero_mem _) (zero_mem _)
    (by
      have : ψ (b0 m0) + ψ (b1 m0) * yK = 0 := hcm0K
      rw [this]
      ring)
  rcases hm0z with h | h
  · exact h ((map_eq_zero ψ).mp h0)
  · exact h ((map_eq_zero ψ).mp h1)

end Uni.RSC
