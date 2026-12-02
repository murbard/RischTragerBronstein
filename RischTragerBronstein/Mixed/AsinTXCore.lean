import RischTragerBronstein.Mixed.AsinExCore

/-!
# Two primitives over a hyperelliptic curve beside an exponential: the leading coefficient

`F = C(w, y)`, `y² = p(w)` (`p` squarefree, not constant), a hyperexponential `τ` over `F` with
`τ′ = η τ`, `η = G_n/G_d ∈ C(w)` (the monomial certificate `hyperexpMonomialCheck`), and two
primitives `θ_e` (`θ_e′ = η_e ∈ C(w)`) and `θ_o` (`θ_o′ = η_o ∈ C(w) y`) over `F`, as in
`AsinTPCore` (`eˣ acos x acos(x + 1)`, `τ = eˣ`, read on the line `w` of the first conic).

The tower is taken in the order `F ⊂ F(τ) ⊂ F(τ)(θ_b) ⊂ F(τ)(θ_b)(θ_t)`:

* `τ` is transcendental over `F` (the proof of `EXC.ex_not_elem`);
* a derivative in `F(τ)` of an element of `F` is one in `F` (`liouville_step_exponential` with an
  empty sum), so `θ_b`, `θ_t` are transcendental over `F(τ)`, `F(τ)(θ_b)` by the certificates of
  `AsinTPCore` (`even_cert`, `odd_cert` through `split_rel`);
* `lead_cond` over `F(τ)`: the leading coefficient `a ∈ F(τ)` of a polynomial in `θ_b`, `θ_t` with
  an elementary integral is `d′ + k_b η_b + k_t η_t`, `d ∈ F(τ)`;
* with `a = (∑ₖ (a₀ₖ + a₁ₖ y) τᵏ)/τⁿ`, Liouville at `τ` (`rde_step_exponential_laurent`) gives, for
  `m₀ ≠ n`, `b ∈ F` with `b′ + (m₀ − n) η b = a₀ₘ₀ + a₁ₘ₀ y`; its even or odd part is refuted by
  `rdeRationalW` (`EXC.even_none`, `EXC.odd_none`).

`tx_not_elem` is the theorem.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni.TXC

open Curves Curves.MT Curves.MT.Front CPoly Sup Biquad

universe u

set_option maxHeartbeats 3200000 in
/-- **Two primitives and an exponential over the curve `y² = p(w)`: not elementary by a Risch
equation of the leading coefficient.** `θ_e′ = r_e/s_e ∈ ℚ(w)`, `θ_o′ = c q_n/(m_q M_q) / y` (a
simple pole along `m_q`, prime to `p`), `τ′ = (G_n/G_d) τ` with the monomial certificate; the
integrand `∑ c_{ij} θ_b^i θ_t^j`, `c_{ij} ∈ ℚ(w, y, τ)`, with leading coefficient
`(∑ₖ (a₀ₖ + a₁ₖ y) τᵏ)/τⁿ` at `(i₀, j₀)` (`(0, 0)`: no arctangent left, Liouville at `θ_t`, then at
`θ_b`), and for some `m₀ ≠ n` the even or the odd part
of `b′ + (m₀ − n) η b = a₀ₘ₀ + a₁ₘ₀ y` without solution in `ℚ(w)` by `rdeRationalW`. -/
theorem tx_not_elem {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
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
    (i0 j0 : ℕ) (hS : (i0, j0) ∈ S) (hlead : ∀ k ∈ S, k.2 < j0 ∨ (k.2 = j0 ∧ k.1 ≤ i0))
    (Tk : Finset ℕ) (a0 a1 : ℕ → E)
    (ha : ∀ k ∈ Tk, a0 k ∈ adjoin Kc ({w} : Set E) ∧ a1 k ∈ adjoin Kc ({w} : Set E))
    (n m0 : ℕ) (hm0 : m0 ∈ Tk) (hm0n : m0 ≠ n)
    (hlc : c (i0, j0) = (∑ k ∈ Tk, (a0 k + a1 k * y) * τ ^ k) / τ ^ n)
    (hrde : (∃ A D : CPoly ℚ, a0 m0 = aeval w (toPoly A) / aeval w (toPoly D) ∧ toPoly D ≠ 0 ∧
        rdeRationalW (scaleMu ((((m0 : ℤ) - n : ℤ)) : ℚ) μ)
          (smul ((((m0 : ℤ) - n : ℤ)) : ℚ) Gn) Gd A D = none) ∨
      (∃ A D Hn Hd ν : CPoly ℚ, a1 m0 = aeval w (toPoly A) / aeval w (toPoly D) ∧
        toPoly D ≠ 0 ∧
        toPoly Hn * (C 2 * toPoly p * toPoly Gd) = toPoly Hd * (derivative (toPoly p) * toPoly Gd +
          C (2 * ((((m0 : ℤ) - n : ℤ)) : ℚ)) * toPoly p * toPoly Gn) ∧
        toPoly Hn ≠ 0 ∧ toPoly Hd ≠ 0 ∧ IsCoprime (toPoly Hn) (toPoly Hd) ∧
        hyperexpMonomialCheck Hn Hd ν = true ∧ rdeRationalW ν Hn Hd A D = none)) :
    ¬HasElementaryIntegral (∑ k ∈ S, c k *
      (if eb then θe else θo) ^ k.1 * (if eb then θo else θe) ^ k.2) := by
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
  have hcm : ∀ k ∈ S, ψ (c k) ∈ F⟮τK⟯ := fun k hk ↦ by
    have : adjoin Kc ({w, y, τ} : Set E) ≤ M2 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl)
      · exact hFF1 _ hx0
      · exact hFF1 _ hy0
      · exact hτF1)
    exact this (hc k hk)
  let cF : ℕ × ℕ → F⟮τK⟯ := fun k ↦ if hk : k ∈ S then ⟨ψ (c k), hcm k hk⟩ else 0
  have hcFv : ∀ k ∈ S, algebraMap F⟮τK⟯ K (cF k) = ψ (c k) := fun k hk ↦ by
    simp only [cF, dif_pos hk]
    rfl
  -- the constants of the Liouville form, from `F`
  have hex : ∀ i, ∃ f : F, i ∈ sI → algebraMap F K f = cc i := fun i ↦ by
    by_cases hi : i ∈ sI
    · obtain ⟨f, hf⟩ := hcK (cc i) (hd i hi).1
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose cfF hcfF using hex
  have hK0 : ∀ z : F, algebraMap F⟮τK⟯ K (algebraMap F F⟮τK⟯ z) = algebraMap F K z := fun z ↦
    (IsScalarTower.algebraMap_apply F F⟮τK⟯ K z).symm
  have hK1 : ∀ z : F⟮τK⟯, algebraMap (F⟮τK⟯)⟮b⟯ K (algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ z) =
      algebraMap F⟮τK⟯ K z := fun z ↦
    (IsScalarTower.algebraMap_apply F⟮τK⟯ (F⟮τK⟯)⟮b⟯ K z).symm
  -- (2) the leading coefficient over `F₁`: a Liouville form in `F₁` up to `k_b η_b + k_t η_t`
  obtain ⟨sL, eL, heL, dL, κ1, κ2, hrelK⟩ : ∃ (sL : Finset ι) (eL : ι → K),
      (∀ i ∈ sL, eL i ∈ F⟮τK⟯ ∧ eL i ≠ 0) ∧ ∃ (dL : F⟮τK⟯) (κ1 κ2 : Cc),
      ψ (c (i0, j0)) = ∑ i ∈ sL, algebraMap F K (cfF i) * logDeriv (eL i) + (dL : K)′ +
        algebraMap Cc K κ1 * algebraMap F K ηbF + algebraMap Cc K κ2 * algebraMap F K ηtF := by
    by_cases h00 : (i0, j0) = (0, 0)
    · -- no arctangent in the integrand: Liouville at `t`, then at `b`
      obtain ⟨hi0, hj0⟩ := Prod.mk.inj h00
      subst hi0 hj0
      have hS0 : ∀ k ∈ S, k = (0, 0) := fun k hk ↦ by
        rcases hlead k hk with h | h
        · omega
        · exact Prod.ext (by omega) h.1
      have hR0 : ψ (c (0, 0)) = ∑ i ∈ sI, cc i * logDeriv (u i) + v′ := by
        rw [← heq, map_sum, Finset.sum_eq_single (0, 0)]
        · simp
        · intro k hk hk0
          exact absurd (hS0 k hk) hk0
        · intro h'
          exact absurd hS h'
      have hconst2 : ∀ z ∈ ((F⟮τK⟯)⟮b⟯)⟮t⟯, z′ = 0 →
          z ∈ Set.range (algebraMap (F⟮τK⟯)⟮b⟯ K) := fun z _ hz ↦ by
        obtain ⟨f, rfl⟩ := hcK1 z hz
        exact ⟨algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ f, hK1 f⟩
      have ht2 : t′ = algebraMap (F⟮τK⟯)⟮b⟯ K (algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ ηt1) := by
        rw [hK1]; exact ht
      obtain ⟨e1, c01, d1, he1, hc01, hrel1⟩ := liouville_step_primitive (F := (F⟮τK⟯)⟮b⟯) t htrt
        (algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ ηt1) ht2 hconst2 sI
        (fun i ↦ algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ (algebraMap F F⟮τK⟯ (cfF i))) u
        (fun i hi ↦ ⟨hcf _ (hd i hi).2.1, (hd i hi).2.2⟩) v (hcf _ hv)
        (algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ (cF (0, 0))) (by
          rw [hK1, hcFv _ hS, hR0]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hK1, hK0, hcfF i hi])
      have hlogc : ∀ z : (F⟮τK⟯)⟮b⟯, ((logDeriv z : (F⟮τK⟯)⟮b⟯) : K) = logDeriv (z : K) :=
        fun z ↦ by
          simp only [logDeriv, IntermediateField.coe_div]
          rfl
      have hc01K : ((c01 : (F⟮τK⟯)⟮b⟯) : K)′ = 0 := congrArg Subtype.val hc01
      obtain ⟨f01, hf01⟩ := hcK1 _ hc01K
      have hf01d : f01′ = 0 := Subtype.ext (by
        change (algebraMap F⟮τK⟯ K f01)′ = 0
        rw [hf01]; exact hc01K)
      have hrel1K := congrArg (fun z : (F⟮τK⟯)⟮b⟯ ↦ (z : K)) hrel1
      simp only [IntermediateField.coe_add, IntermediateField.coe_mul,
        AddSubmonoidClass.coe_finsetSum] at hrel1K
      obtain ⟨e2, c02, d2, he2, hc02, hrel2⟩ := liouville_step_primitive (F := F⟮τK⟯) b htrb ηb1 hb
        hconst1 sI (fun i ↦ algebraMap F F⟮τK⟯ (cfF i)) (fun i ↦ (e1 i : K))
        (fun i hi ↦ ⟨(e1 i).2, fun h0 ↦ he1 i hi (Subtype.ext h0)⟩) (d1 : K) d1.2
        (cF (0, 0) - f01 * ηt1) (by
          rw [map_sub, map_mul, hf01]
          have e0 : (algebraMap F⟮τK⟯ K (cF (0, 0))) =
              (((algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ (cF (0, 0)) : (F⟮τK⟯)⟮b⟯)) : K) :=
            (hK1 (cF (0, 0))).symm
          have e1' : ((algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ ηt1 : (F⟮τK⟯)⟮b⟯) : K) =
              algebraMap F⟮τK⟯ K ηt1 := hK1 ηt1
          rw [e0, hrel1K, e1']
          have h2 : ∀ i ∈ sI, ((algebraMap F⟮τK⟯ (F⟮τK⟯)⟮b⟯ (algebraMap F F⟮τK⟯ (cfF i)) :
              (F⟮τK⟯)⟮b⟯) : K) * ((logDeriv (e1 i) : (F⟮τK⟯)⟮b⟯) : K) =
              algebraMap F⟮τK⟯ K (algebraMap F F⟮τK⟯ (cfF i)) * logDeriv ((e1 i : K)) :=
            fun i _ ↦ by rw [hlogc]; exact congrArg (· * _) (hK1 (algebraMap F F⟮τK⟯ (cfF i)))
          rw [Finset.sum_congr rfl h2]
          have h3 : ((d1′ : (F⟮τK⟯)⟮b⟯) : K) = (d1 : K)′ := rfl
          rw [h3]
          ring)
      obtain ⟨κ1, hκ1⟩ := hcC1 c02 hc02
      obtain ⟨κ2, hκ2⟩ := hcC1 f01 hf01d
      refine ⟨sI, fun i ↦ (e2 i : K), fun i hi ↦ ⟨(e2 i).2, fun h0 ↦ he2 i hi (Subtype.ext h0)⟩,
        d2, κ1, κ2, ?_⟩
      have hrel2K := congrArg (fun z : F⟮τK⟯ ↦ (z : K)) hrel2
      simp only [IntermediateField.coe_add, IntermediateField.coe_mul,
        AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_sub] at hrel2K
      have hlog1 : ∀ z : F⟮τK⟯, ((logDeriv z : F⟮τK⟯) : K) = logDeriv (z : K) := fun z ↦ by
        simp only [logDeriv, IntermediateField.coe_div]
        rfl
      have h4 : ∀ i ∈ sI, ((algebraMap F F⟮τK⟯ (cfF i) : F⟮τK⟯) : K) *
          ((logDeriv (e2 i) : F⟮τK⟯) : K) = algebraMap F K (cfF i) * logDeriv ((e2 i : K)) :=
        fun i _ ↦ by rw [hlog1]; exact congrArg (· * _) (hK0 (cfF i))
      rw [Finset.sum_congr rfl h4] at hrel2K
      have e5 : ((cF (0, 0) : F⟮τK⟯) : K) = ψ (c (0, 0)) := hcFv _ hS
      have e6 : ((f01 : F⟮τK⟯) : K) = algebraMap Cc K κ2 := hκ2
      have e7 : ((ηt1 : F⟮τK⟯) : K) = algebraMap F K ηtF := ht1K
      have e8 : ((ηb1 : F⟮τK⟯) : K) = algebraMap F K ηbF := hb1K
      have e9 : ((c02 : F⟮τK⟯) : K) = algebraMap Cc K κ1 := hκ1
      have e10 : ((d2′ : F⟮τK⟯) : K) = (d2 : K)′ := rfl
      rw [e5, e6, e7, e8, e9, e10] at hrel2K
      linear_combination hrel2K
    · obtain ⟨d, k1, k2, hk1, hk2, -, hrel⟩ := TPC.lead_cond hcK1 b t ηb1 ηt1 hb ht htrb htrt S
        cF i0 j0 hS hlead h00 sI cc u v
        (fun i hi ↦ ⟨(hd i hi).1, hcf _ (hd i hi).2.1, (hd i hi).2.2⟩)
        (hcf _ hv) (by
          rw [← heq, map_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hcFv k hk, map_mul, map_mul, map_pow, map_pow]
          cases eb <;> rfl)
      obtain ⟨κ1, hκ1⟩ := hcC1 k1 hk1
      obtain ⟨κ2, hκ2⟩ := hcC1 k2 hk2
      have hrelK := congrArg Subtype.val hrel
      change algebraMap F⟮τK⟯ K (cF (i0, j0)) = (d : K)′ + (k1 : K) * algebraMap F⟮τK⟯ K ηb1 +
        (k2 : K) * algebraMap F⟮τK⟯ K ηt1 at hrelK
      rw [hcFv _ hS, hb1K, ht1K, hκ1, hκ2] at hrelK
      refine ⟨∅, fun _ ↦ 1, by simp, d, κ1, κ2, ?_⟩
      rw [Finset.sum_empty, zero_add, hrelK]
  -- (3) Liouville at `τ` over `F`
  have ham : ∀ k ∈ Tk, ψ (a0 k + a1 k * y) ∈ F := fun k hk ↦ by
    rw [map_add, map_mul]
    exact add_mem (hwF _ (hRat _ (ha k hk).1)) (mul_mem (hwF _ (hRat _ (ha k hk).2)) hy0)
  let aF : ℕ → F := fun k ↦ if hk : k ∈ Tk then ⟨ψ (a0 k + a1 k * y), ham k hk⟩ else 0
  have haFv : ∀ k ∈ Tk, algebraMap F K (aF k) = ψ (a0 k + a1 k * y) := fun k hk ↦ by
    simp only [aF, dif_pos hk]
    rfl
  set κF : F := ⟨algebraMap Cc K κ1, hcmF κ1⟩ * ηbF + ⟨algebraMap Cc K κ2, hcmF κ2⟩ * ηtF
    with hκF
  have hκFK : algebraMap F K κF =
      algebraMap Cc K κ1 * algebraMap F K ηbF + algebraMap Cc K κ2 * algebraMap F K ηtF := rfl
  let Ap : F[X] := ∑ k ∈ Tk, C (aF k) * X ^ k - C κF * X ^ n
  have hAp : aeval τK Ap / τK ^ n = ∑ i ∈ sL, algebraMap F K (cfF i) * logDeriv (eL i) +
      (dL : K)′ := by
    have h1 : aeval τK Ap / τK ^ n = ψ (c (i0, j0)) - algebraMap F K κF := by
      simp only [Ap, map_sub, map_sum, map_mul, map_pow, aeval_C, aeval_X]
      rw [sub_div, mul_div_assoc, div_self (pow_ne_zero n hτK0), mul_one, hlc, map_div₀, map_sum,
        map_pow]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [haFv k hk, map_mul, map_pow]
    rw [h1, hrelK, hκFK]
    ring
  obtain ⟨yF, hyF⟩ := (rde_step_exponential_laurent (F := F) τK htrτ ηTF hτF hconstτ
    sL cfF eL heL (dL : K) dL.2 Ap n hAp).1 m0 hm0n
  have hcoeff : Ap.coeff m0 = aF m0 := by
    simp only [Ap, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [if_neg hm0n, mul_zero, sub_zero, Finset.sum_eq_single m0]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · intro h'
      exact absurd hm0 h'
  rw [hcoeff] at hyF
  -- (4) the even and the odd part
  obtain ⟨kz, hkz⟩ : ∃ kz : ℤ, kz = (m0 : ℤ) - n := ⟨_, rfl⟩
  rw [← hkz] at hrde
  have hyFK : (yF : K)′ + (kz : K) * ηT * yF = ψ (a0 m0) + ψ (a1 m0) * yK := by
    have h1 := congrArg Subtype.val hyF
    have hc' : ((aF m0 : F) : K) = ψ (a0 m0) + ψ (a1 m0) * yK := by
      rw [← map_mul, ← map_add]; exact haFv m0 hm0
    rw [← hc', ← h1, hkz]
    push_cast
    rfl
  obtain ⟨y0, y1, hy0m, hy1m, hye⟩ := hdec yF yF.2
  rw [hye, hder] at hyFK
  have hkm : (kz : K) ∈ Cc⟮wK⟯ := IntermediateField.intCast_mem _ kz
  obtain ⟨hev, hod⟩ := huniq (add_mem (hdm _ hy0m) (mul_mem (mul_mem hkm hηTm) hy0m))
    (add_mem (add_mem (hdm _ hy1m) (mul_mem hy1m hPqm)) (mul_mem (mul_mem hkm hηTm) hy1m))
    (hRat _ (ha m0 hm0).1) (hRat _ (ha m0 hm0).2) (by linear_combination hyFK)
  have hkz0 : kz ≠ 0 := by
    rw [hkz]
    exact sub_ne_zero.mpr (by exact_mod_cast hm0n)
  have htrw : Transcendental Cc wK :=
    transcendental_of_deriv_ne_zero hCc0 (by rw [hwK']; exact one_ne_zero)
  have hnz : ∀ r : ℚ[X], r ≠ 0 → aeval wK r ≠ 0 := fun r hr h0 ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hr
      (transcendental_iff_injective.mp htrw (by rw [haevC, h0, map_zero]))
  rcases hrde with ⟨A, D, hcA, hD0, hnone⟩ | ⟨A, D, Hn, Hd, ν, hcA, hD0, hHid, hHn0, hHd0, hHcop,
    hHcert, hnone⟩
  · -- the even part
    have e2 : ψ (a0 m0) = aeval wK (toPoly A) / aeval wK (toPoly D) := by
      rw [hcA, map_div₀, haevK, haevK]
    exact EXC.even_none hCc0 wK hwK' Gn Gd μ A D hGn0 hGd0 hcop hcert kz hkz0 hD0 hnone y0 hy0m
      (by rw [← e2, ← hev, hηT])
  · -- the odd part
    have e2 : ψ (a1 m0) = aeval wK (toPoly A) / aeval wK (toPoly D) := by
      rw [hcA, map_div₀, haevK, haevK]
    exact EXC.odd_none hCc0 wK hwK' p hP0 Gn Gd (hnz _ hGd0) kz Hn Hd ν A D hD0 hHid hHn0 hHd0
      hHcop hHcert hnone y1 hy1m (by rw [← e2, ← hod]; simp only [hPq, hηT]; ring)


set_option maxHeartbeats 1600000 in
/-- **One primitive over the curve `y² = p(w)`, with an odd derivative: not elementary by the
leading coefficient.** `θ′ = η₁ y`, `η₁ = A_n/A_d ∈ ℚ(w)` (`θ = acos(x²)` over `y² = 1 − x⁴`), `θ`
transcendental over `F = ℚ(w, y)` because the odd part `b′ + (p′/(2p)) b = η₁` of `θ′ = d′` has no
solution in `ℚ(w)` (`rdeRationalW`; the homogeneous equation: `b² p` constant, and `c p` is not a
square, `no_sq_poly`); the integrand `∑ (c₀ⱼ + c₁ⱼ y) θʲ` with leading coefficient at `j₀ > 0`,
which Liouville's theorem (`coeffs_step_primitive`) forces to be `d′ + κ θ′`, `d ∈ F`: refuted by
its even part (`P′ + A/L`, `A ≠ 0`: not a derivative in `C(w)`) or by its odd part (a simple pole
along `m`, prime to `p` and to `A_d`). -/
theorem p1_not_elem {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (w y θ : E) (hw : w′ = 1) (p : CPoly ℚ)
    (hsqc : squarefreeCheck p = true) (hlen : 1 < (trim p).length)
    (hy : y ^ 2 = aeval w (toPoly p))
    (An Ad : CPoly ℚ) (hAd0 : toPoly Ad ≠ 0) (cq : ℚ) (hcq : cq ≠ 0)
    (hθ : θ′ = (cq : E) * (aeval w (toPoly An) / aeval w (toPoly Ad)) * y)
    (Hn Hd ν : CPoly ℚ) (hH : toPoly Hn * (C 2 * toPoly p) = toPoly Hd * derivative (toPoly p))
    (hHn0 : toPoly Hn ≠ 0) (hHd0 : toPoly Hd ≠ 0) (hHcop : IsCoprime (toPoly Hn) (toPoly Hd))
    (hν : muCheck (simplePart Hd) (residuePolyW Hn Hd) ν = true)
    (hnoneθ : rdeRationalW ν Hn Hd An Ad = none)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({w, y, θ} : Set E))
    (S : Finset ℕ) (c0 c1 : ℕ → E)
    (hc : ∀ k ∈ S, c0 k ∈ adjoin Kc ({w} : Set E) ∧ c1 k ∈ adjoin Kc ({w} : Set E))
    (j0 : ℕ) (hS : j0 ∈ S) (hlead : ∀ k ∈ S, k ≤ j0) (hj0 : 0 < j0)
    (hcert : (∃ Q A Lq : ℚ[X],
        c0 j0 = aeval w (derivative Q) + aeval w A / aeval w Lq ∧
        Squarefree Lq ∧ A.degree < Lq.degree ∧ A ≠ 0) ∨
      (∃ N m M1 : ℚ[X], c1 j0 * aeval w (toPoly p) = aeval w N / aeval w (m * M1) ∧
        0 < m.natDegree ∧ Squarefree m ∧ IsCoprime m M1 ∧ IsCoprime m N ∧
        IsCoprime m (toPoly p) ∧ M1 ≠ 0 ∧ IsCoprime m (toPoly Ad))) :
    ¬HasElementaryIntegral (∑ k ∈ S, (c0 k + c1 k * y) * θ ^ k) := by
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
  set qo : K := (cq : K) * (aeval wK (toPoly An) / aeval wK (toPoly Ad)) * aeval wK (toPoly p)
    with hqo
  have hcqm : ((cq : ℚ) : K) ∈ Cc⟮wK⟯ := by
    have := (Cc⟮wK⟯).algebraMap_mem (algebraMap ℚ Cc cq)
    simpa using this
  have hqom : qo ∈ Cc⟮wK⟯ := mul_mem (mul_mem hcqm (div_mem (hpolK _) (hpolK _))) (hpolK _)
  have hP0' : aeval wK (toPoly p) ≠ 0 := by
    have hyK0' : yK ≠ 0 := by
      intro h0
      have h1 := congrArg ψ hy
      rw [map_pow, ← hyK, h0, haevK] at h1
      have htrw : Transcendental Cc wK :=
        transcendental_of_deriv_ne_zero hCc0 (by rw [hwK']; exact one_ne_zero)
      have hsq0 : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
      refine (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hsq0.ne_zero
        (transcendental_iff_injective.mp htrw ?_)
      rw [haevC, ← h1, map_zero]
      ring
    rw [← hyK2]
    exact pow_ne_zero 2 hyK0'
  have hθK : (ψ θ)′ = qo / yK := by
    have hyK0' : yK ≠ 0 := fun h0 ↦ hP0' (by rw [← hyK2, h0]; ring)
    rw [hψd, hθ, map_mul, map_mul, map_div₀, haevK, haevK, map_ratCast, hqo, ← hyK2]
    field_simp
    rfl
  set ηoF : F := ⟨qo / yK, div_mem (hwF _ hqom) hy0⟩
  have hyT : T.S.y ^ 2 = aeval T.S.x (toPoly p) := by rw [hSx, hSy]; exact hyK2
  have noRel : ∀ (a0 a1 : K), a0 ∈ Cc⟮wK⟯ → a1 ∈ Cc⟮wK⟯ → ∀ (ko : Cc) (d : K), d ∈ F →
      a0 + a1 * yK = d′ + algebraMap Cc K ko * (qo / yK) →
      ∃ d0 d1 : K, d0 ∈ Cc⟮wK⟯ ∧ d1 ∈ Cc⟮wK⟯ ∧ a0 = d0′ ∧
        a1 * aeval wK (toPoly p) = d1′ * aeval wK (toPoly p) +
          d1 * aeval wK (derivative (toPoly p)) / 2 + algebraMap Cc K ko * qo := by
    intro a0 a1 ha0 ha1 ko d hd h
    have h' := TPC.split_rel T p hsqc hlen hyT a0 a1 0 qo (hSx ▸ ha0) (hSx ▸ ha1) (zero_mem _)
      (hSx ▸ hqom) 0 ko d hd (by rw [hSy, map_zero, zero_mul, add_zero]; exact h)
    rw [hSx] at h'
    obtain ⟨d0, d1, hd0, hd1, h0, h1⟩ := h'
    exact ⟨d0, d1, hd0, hd1, by rw [h0, map_zero, zero_mul, add_zero], h1⟩
  have hP0 : aeval wK (toPoly p) ≠ 0 := by
    intro h0
    have : yK = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [hyK2, h0])
    have hny := no_sqrt hCc0 wK hwK' p hsqc hlen 0 (zero_mem _)
    apply hny
    simp only [Biquad.P, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact h0.symm
  have hdC : ∀ q : ℚ[X], aeval wK (derivative (q.map (algebraMap ℚ Cc))) =
      aeval wK (derivative q) := fun q ↦ by rw [derivative_map, haevC]
  have hinjQ : Function.Injective (algebraMap ℚ Cc) := (algebraMap ℚ Cc).injective
  -- `θ` is transcendental over `F`
  have hθF : (ψ θ)′ = algebraMap F K ηoF := hθK
  have htrw : Transcendental Cc wK :=
    transcendental_of_deriv_ne_zero hCc0 (by rw [hwK']; exact one_ne_zero)
  have hnz : ∀ r : ℚ[X], r ≠ 0 → aeval wK r ≠ 0 := fun r hr h0 ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hr
      (transcendental_iff_injective.mp htrw (by rw [haevC, h0, map_zero]))
  have hHv : aeval wK (toPoly Hn) / aeval wK (toPoly Hd) =
      aeval wK (derivative (toPoly p)) / (2 * aeval wK (toPoly p)) := by
    have h1 := congrArg (aeval wK) hH
    simp only [map_mul, aeval_C, eq_ratCast] at h1
    rw [div_eq_div_iff (hnz _ hHd0) (mul_ne_zero two_ne_zero hP0)]
    push_cast at h1
    linear_combination h1
  -- the homogeneous equation `b′ + (p′/(2p)) b = 0`: `b² p` is a constant, `c p` not a square
  have hhom : ∀ b ∈ Cc⟮wK⟯, b′ + aeval wK (toPoly Hn) / aeval wK (toPoly Hd) * b = 0 → b = 0 := by
    intro b hb hb0
    rw [hHv] at hb0
    by_contra hbne
    have hz : (b ^ 2 * aeval wK (toPoly p))′ = 0 := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, deriv_aeval_rat wK hwK']
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_one_sub_one, pow_one]
      have hb' : b′ = -(aeval wK (derivative (toPoly p)) / (2 * aeval wK (toPoly p)) * b) := by
        linear_combination hb0
      rw [hb']
      field_simp
      ring
    set c : Cc := ⟨b ^ 2 * aeval wK (toPoly p), hz⟩ with hcdef
    have hc0 : c ≠ 0 := fun h0 ↦ by
      have := congrArg Subtype.val h0
      exact mul_ne_zero (pow_ne_zero 2 hbne) hP0 this
    -- `(b p)² = c p` with `c ≠ 0`
    have hsq : (b * aeval wK (toPoly p)) ^ 2 = algebraMap Cc K c * aeval wK (toPoly p) := by
      change _ = (b ^ 2 * aeval wK (toPoly p)) * aeval wK (toPoly p)
      ring
    have hu : b * aeval wK (toPoly p) ∈ Cc⟮wK⟯ := mul_mem hb (hpolK _)
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff Cc _).mp hu
    have hsq0 : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
    have hsep : (toPoly p).Separable := PerfectField.separable_iff_squarefree.mpr hsq0
    have hsqp : Squarefree ((toPoly p).map (algebraMap ℚ Cc)) :=
      (hsep.map (f := algebraMap ℚ Cc)).squarefree
    have hcu : IsUnit (C c : Cc[X]) := isUnit_C.mpr (IsUnit.mk0 c hc0)
    have hsqC : Squarefree (C c * (toPoly p).map (algebraMap ℚ Cc)) := fun z hz ↦
      hsqp z (hcu.dvd_mul_left.mp hz)
    have htr0 : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
    have hdegC : 0 < (C c * (toPoly p).map (algebraMap ℚ Cc)).natDegree := by
      rw [natDegree_C_mul hc0, natDegree_map]
      have hL := length_trim htr0
      omega
    by_cases hs : aeval wK s = 0
    · rw [hs, div_zero] at hrs
      rcases mul_eq_zero.mp hrs with h | h
      · exact hbne h
      · exact hP0 h
    · have e1 : aeval wK r = b * aeval wK (toPoly p) * aeval wK s := by
        rw [hrs]; field_simp
      have h2 : aeval wK (r ^ 2) = aeval wK ((C c * (toPoly p).map (algebraMap ℚ Cc)) * s ^ 2) := by
        rw [map_pow, map_mul, map_mul, map_pow, aeval_C, haevC, e1, mul_pow, hsq]
      have hs0 := no_sq_poly _ hsqC hdegC s.natDegree s r le_rfl
        (transcendental_iff_injective.mp htrw h2)
      exact hs (by rw [hs0, map_zero])
  have htrθ : Transcendental F (ψ θ) := by
    refine transcendental_primitive ηoF hθF fun z hz ↦ ?_
    have hzK : (z : K)′ = qo / yK := congrArg Subtype.val hz
    have hqP : qo / aeval wK (toPoly p) ∈ Cc⟮wK⟯ := div_mem hqom (hpolK _)
    obtain ⟨-, d1, -, hd1, -, h1⟩ := noRel 0 (qo / aeval wK (toPoly p)) (zero_mem _) hqP 0 z z.2
      (by
        rw [zero_add, map_zero, zero_mul, add_zero, hzK, ← hyK2]
        field_simp)
    rw [map_zero, zero_mul, add_zero, div_mul_cancel₀ _ hP0] at h1
    obtain ⟨hμ0, hμq⟩ := muCheck_spec hν
    have hcq' : ((cq : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.mpr hcq
    refine EXC.rde_none hCc0 wK hwK' Hn Hd An Ad ν hAd0 hHn0 hHd0 hHcop hμ0 hμq hhom hnoneθ
      (d1 / (cq : K)) (div_mem hd1 hcqm) ?_
    rw [hHv, Derivation.leibniz_div, Differential.deriv_ratCast_L]
    have h2 : qo = (cq : K) * (aeval wK (toPoly An) / aeval wK (toPoly Ad)) *
      aeval wK (toPoly p) := hqo
    rw [h2] at h1
    simp only [smul_eq_mul, mul_zero, sub_zero]
    field_simp
    field_simp at h1
    linear_combination -h1
  -- `F(θ)`
  have hcK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z hz ↦
    ⟨algebraMap Cc F ⟨z, hz⟩, rfl⟩
  have hw1 : (ψ θ)′ = aeval (ψ θ) (C ηoF : F[X]) := by rw [aeval_C, hθF]
  let _ := algebraAdjoinSimple (F := F) (ψ θ)
  let _ : Differential F⟮ψ θ⟯ :=
    differentialOfDerivClosed (derivClosed_adjoin_simple (ψ θ) (C ηoF) hw1)
  have hDA2E : DifferentialAlgebra F⟮ψ θ⟯ K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple (ψ θ) (C ηoF) hw1)
  have hconst1 : ∀ z ∈ F⟮ψ θ⟯, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z _ hz ↦ hcK z hz
  set B : IntermediateField F K := F⟮ψ θ⟯ with hB
  have hθB : ψ θ ∈ B := mem_adjoin_simple_self F (ψ θ)
  have hFB : ∀ z ∈ F, z ∈ B := fun z hz ↦ B.algebraMap_mem ⟨z, hz⟩
  have hBc : ∀ z : K, z′ = 0 → z ∈ B := fun z hz ↦ hFB z (by
    obtain ⟨f, rfl⟩ := hcK z hz
    exact f.2)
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
    have : adjoin Kc ({w, y, θ} : Set E) ≤ M1 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl)
      · exact hFB _ hx0
      · exact hFB _ hy0
      · exact hθB)
    exact this (hgen z)
  have hcf : ∀ z ∈ constField E K, z ∈ B := by
    let N : IntermediateField E K := { B.toSubfield with algebraMap_mem' := hEB }
    have : constField E K ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBc z hz
    exact fun z hz ↦ this hz
  have hex : ∀ i, ∃ f : F, i ∈ sI → algebraMap F K f = cc i := fun i ↦ by
    by_cases hi : i ∈ sI
    · obtain ⟨f, hf⟩ := hcK (cc i) (hd i hi).1
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose cf hcf' using hex
  have hcm : ∀ k ∈ S, ψ (c0 k + c1 k * y) ∈ F := fun k hk ↦ by
    rw [map_add, map_mul]
    exact add_mem (hwF _ (hRat _ (hc k hk).1)) (mul_mem (hwF _ (hRat _ (hc k hk).2)) hy0)
  let cF : ℕ → F := fun k ↦ if hk : k ∈ S then ⟨ψ (c0 k + c1 k * y), hcm k hk⟩ else 0
  have hcFv : ∀ k ∈ S, algebraMap F K (cF k) = ψ (c0 k + c1 k * y) := fun k hk ↦ by
    simp only [cF, dif_pos hk]
    rfl
  let Ap : F[X] := ∑ k ∈ S, C (cF k) * X ^ k
  obtain ⟨q, hqe, hqd⟩ := coeffs_step_primitive (F := F) (ψ θ) htrθ ηoF hθF hconst1 sI cf u
    (fun i hi ↦ ⟨hcf _ (hd i hi).2.1, (hd i hi).2.2⟩) v (hcf _ hv) Ap (by
      have hs : ∑ i ∈ sI, algebraMap F K (cf i) * logDeriv (u i) =
          ∑ i ∈ sI, cc i * logDeriv (u i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hcf' i hi]
      rw [hs, ← heq]
      simp only [Ap, map_sum, map_mul, map_pow, aeval_C, aeval_X]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hcFv k hk])
  have hcC : ∀ z : F, z′ = 0 → ∃ c : Cc, (z : K) = algebraMap Cc K c := fun z hz ↦
    ⟨⟨(z : K), congrArg Subtype.val hz⟩, rfl⟩
  have hdeg : Ap.natDegree ≤ j0 := natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (natDegree_C_mul_X_pow_le _ _).trans (hlead k hk)
  have hcoef : Ap.coeff j0 = cF j0 := by
    simp only [Ap, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j0]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
    · intro h'
      exact absurd hS h'
  have h1 := hqe j0 hj0
  rw [hcoef] at h1
  have h2 := hqd j0 hdeg
  have hκ : (((j0 + 1 : ℕ) : F) * q (j0 + 1))′ = 0 := by
    rw [Derivation.leibniz, h2, TPC.natCast_deriv]
    simp
  obtain ⟨κ, hκK⟩ := hcC (((j0 + 1 : ℕ) : F) * q (j0 + 1)) hκ
  have h1K := congrArg (fun z : F ↦ (z : K)) h1
  simp only [IntermediateField.coe_add, IntermediateField.coe_mul] at h1K
  have hrelK : ψ (c0 j0) + ψ (c1 j0) * yK = ((q j0 : F) : K)′ + algebraMap Cc K κ * (qo / yK) := by
    rw [← map_mul, ← map_add, ← hcFv j0 hS, ← hκK]
    change ((cF j0 : F) : K) = ((q j0 : F) : K)′ +
      ((((j0 + 1 : ℕ) : F) * q (j0 + 1) : F) : K) * (qo / yK)
    rw [← h1K]
    simp only [IntermediateField.coe_mul]
    have e1 : (((q j0)′ : F) : K) = ((q j0 : F) : K)′ := rfl
    have e2 : ((ηoF : F) : K) = qo / yK := rfl
    rw [e1, e2]
    ring
  obtain ⟨d0, d1, hd0, hd1, h0, h1'⟩ := noRel _ _ (hRat _ (hc _ hS).1) (hRat _ (hc _ hS).2) κ _
    (q j0).2 hrelK
  rcases hcert with ⟨Q, A, Lq, hc0e, hLsq, hAdeg, hA0⟩ |
    ⟨N, m, M1', hc1o, hm, hmsq', hm1, hm2, hm3, hM1, hm4⟩
  · -- the even part: not a derivative in `C(w)`
    refine TPC.even_cert hCc0 wK hwK' (Q.map (algebraMap ℚ Cc)) (A.map (algebraMap ℚ Cc))
      (Lq.map (algebraMap ℚ Cc)) 0 (TPC.map_sq hLsq)
      (by rw [degree_map, degree_map]; exact hAdeg)
      (by
        rw [degree_zero]
        exact bot_lt_iff_ne_bot.mpr (by
          rw [Ne, degree_eq_bot]
          exact (Polynomial.map_ne_zero_iff hinjQ).mpr hLsq.ne_zero)) 0
      (by rw [map_zero, zero_mul]; exact (Polynomial.map_ne_zero_iff hinjQ).mpr hA0) d0 hd0 ?_
    have e1 : aeval wK (derivative (Q.map (algebraMap ℚ Cc))) +
        aeval wK (A.map (algebraMap ℚ Cc)) / aeval wK (Lq.map (algebraMap ℚ Cc)) = ψ (c0 j0) := by
      rw [hdC, haevC, haevC, hc0e, map_add, map_div₀, haevK, haevK, haevK]
    rw [e1, h0, map_zero, zero_mul, add_zero]
  · -- the odd part: a simple pole along `m`
    have hP := congrArg ψ hc1o
    rw [map_mul, map_div₀, haevK, haevK, haevK] at hP
    refine TPC.odd_cert hCc0 wK hwK' ((toPoly p).map (algebraMap ℚ Cc)) (N.map (algebraMap ℚ Cc))
      (m.map (algebraMap ℚ Cc)) (M1'.map (algebraMap ℚ Cc))
      ((C cq * toPoly An * toPoly p).map (algebraMap ℚ Cc)) ((toPoly Ad).map (algebraMap ℚ Cc))
      (by rw [natDegree_map]; exact hm) (TPC.map_sq hmsq')
      (TPC.map_cop hm1) (TPC.map_cop hm2) (TPC.map_cop hm3) (TPC.map_cop hm4)
      ((Polynomial.map_ne_zero_iff hinjQ).mpr hM1)
      ((Polynomial.map_ne_zero_iff hinjQ).mpr hAd0) κ d1 hd1 ?_
    simp only [← Polynomial.map_mul, haevC, hdC]
    rw [← hP, h1', hqo]
    simp only [map_mul, aeval_C, eq_ratCast]
    ring

end Uni.TXC
