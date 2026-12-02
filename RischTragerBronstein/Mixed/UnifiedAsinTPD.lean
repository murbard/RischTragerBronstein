import RischTragerBronstein.Mixed.UnifiedAsinTP
import RischTragerBronstein.Mixed.AsinExCore

/-!
# Two arcsines over a curve of genus 1: a leading coefficient without elementary integral

`asin(x)² asin(2x)`, `x asin(x) asin(2x)/√(1 − x²)`: the reduction of `UnifiedAsinTP` stops at a
leading coefficient `a ∈ F = ℚ(w, y)` whose class is of the second kind on the elliptic curve
(no residues, nonzero in `H¹_dR`), out of reach of the even and odd certificates of
`tp_not_elem`. Liouville's theorem forces `a = d′ + k_b θ_b′ + k_t θ_t′` (`lead_cond`); the right
side has the antiderivative `d + k_b θ_b + k_t θ_t` in `E(Const K)`, so `∫ a` would be elementary.
When `D₀` (the decision on the curve, `uDecideS`) says that `∫ a` is not elementary, neither is the
integral of the whole integrand (`tp_not_elem_D`, `tp3At_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni.TPC

open Curves Curves.MT Curves.MT.Front CPoly Sup Biquad

universe u

set_option maxHeartbeats 1600000 in
/-- **Two primitives over the curve `y² = p(w)`: not elementary when the leading coefficient has
no elementary integral.** Same data as `tp_not_elem`; a Liouville form forces the leading
coefficient `a` to be `d′ + k_b θ_b′ + k_t θ_t′` (`lead_cond`), so `a` would have the antiderivative
`d + k_b θ_b + k_t θ_t` in `E(Const K)`, hence an elementary integral over `E`. -/
theorem tp_not_elem_D {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (w y θe θo : E) (hw : w′ = 1) (p : CPoly ℚ)
    (hsqc : squarefreeCheck p = true) (hlen : 1 < (trim p).length)
    (hy : y ^ 2 = aeval w (toPoly p))
    (re se : ℚ[X]) (hθe : θe′ = aeval w re / aeval w se) (hse : Squarefree se)
    (hdeg : re.degree < se.degree) (hre : re ≠ 0)
    (qn mq Mq : ℚ[X]) (cq : ℚ) (hcq : cq ≠ 0)
    (hθo : θo′ = (cq : E) * (aeval w qn / aeval w (mq * Mq)) / y)
    (hmq : 0 < mq.natDegree) (hmqsq : Squarefree mq) (hq1 : IsCoprime mq Mq)
    (hq2 : IsCoprime mq qn) (hq3 : IsCoprime mq (toPoly p)) (hMq : Mq ≠ 0)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({w, y, θe, θo} : Set E))
    (eb : Bool) (S : Finset (ℕ × ℕ)) (c0 c1 : ℕ × ℕ → E)
    (hc : ∀ k ∈ S, c0 k ∈ adjoin Kc ({w} : Set E) ∧ c1 k ∈ adjoin Kc ({w} : Set E))
    (i0 j0 : ℕ) (hS : (i0, j0) ∈ S) (hlead : ∀ k ∈ S, k.2 < j0 ∨ (k.2 = j0 ∧ k.1 ≤ i0))
    (h00 : (i0, j0) ≠ (0, 0))
    (hne : ¬HasElementaryIntegral (c0 (i0, j0) + c1 (i0, j0) * y)) :
    ¬HasElementaryIntegral (∑ k ∈ S, (c0 k + c1 k * y) *
      (if eb then θe else θo) ^ k.1 * (if eb then θo else θe) ^ k.2) := by
  classical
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
    have h' := split_rel T p hsqc hlen hyT a0 a1 ηe qo (hSx ▸ ha0) (hSx ▸ ha1) (hSx ▸ hηem)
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
  have hdC : ∀ q : ℚ[X], aeval wK (derivative (q.map (algebraMap ℚ Cc))) =
      aeval wK (derivative q) := fun q ↦ by rw [derivative_map, haevC]
  -- `η_e` is not `d′ + k η_o`
  have hEnot : ∀ (k : Cc) (d : K), d ∈ F → ηe ≠ d′ + algebraMap Cc K k * (qo / yK) := by
    intro k d hd h
    obtain ⟨d0, -, hd0, -, h0, -⟩ := noRel ηe 0 hηem (zero_mem _) 0 k d hd (by
      rw [zero_mul, add_zero, map_zero, zero_mul, add_zero]; exact h)
    refine even_cert hCc0 wK hwK' 0 (re.map (algebraMap ℚ Cc)) (se.map (algebraMap ℚ Cc))
      (re.map (algebraMap ℚ Cc)) (map_sq hse) (by rw [degree_map, degree_map]; exact hdeg)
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
    refine odd_cert hCc0 wK hwK' ((toPoly p).map (algebraMap ℚ Cc))
      ((C cq * qn).map (algebraMap ℚ Cc)) (mq.map (algebraMap ℚ Cc))
      (Mq.map (algebraMap ℚ Cc)) 0 1 (by rw [natDegree_map]; exact hmq) (map_sq hmqsq)
      (map_cop hq1) (map_cop (IsCoprime.mul_right
        ⟨0, C cq⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hcq, C_1]⟩ hq2))
      (map_cop hq3) isCoprime_one_right
      ((Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hMq) one_ne_zero 0 d1 hd1 ?_
    simp only [← Polynomial.map_mul, haevC, hdC, map_zero, zero_mul, sub_zero]
    rw [← h1, hqo, map_mul, aeval_C]
    simp only [eq_ratCast]
    ring
  -- the primitives `b`, `t`
  have hcK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z hz ↦
    ⟨algebraMap Cc F ⟨z, hz⟩, rfl⟩
  have hcC : ∀ z : F, z′ = 0 → ∃ c : Cc, (z : K) = algebraMap Cc K c := fun z hz ↦
    ⟨⟨(z : K), congrArg Subtype.val hz⟩, rfl⟩
  set b : K := if eb then ψ θe else ψ θo with hbdef
  set t : K := if eb then ψ θo else ψ θe with htdef
  set ηbF : F := if eb then ηeF else ηoF with hηbF
  set ηtF : F := if eb then ηoF else ηeF with hηtF
  have hb : b′ = algebraMap F K ηbF := by
    cases eb
    · exact hθoK
    · exact hθeK
  have ht : t′ = algebraMap F K ηtF := by
    cases eb
    · exact hθeK
    · exact hθoK
  have hndb : ∀ z : F, z′ ≠ ηbF := by
    intro z hz
    have hzK : (z : K)′ = algebraMap F K ηbF := congrArg Subtype.val hz
    cases eb
    · exact hOnot 0 z z.2 (by rw [map_zero, zero_mul, add_zero]; exact hzK.symm)
    · exact hEnot 0 z z.2 (by rw [map_zero, zero_mul, add_zero]; exact hzK.symm)
  have htrb : Transcendental F b := transcendental_primitive ηbF hb hndb
  have hw1 : b′ = aeval b (C ηbF : F[X]) := by rw [aeval_C, hb]
  let _ := algebraAdjoinSimple (F := F) b
  let _ : Differential F⟮b⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple b (C ηbF) hw1)
  have hDA2E : DifferentialAlgebra F⟮b⟯ K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple b (C ηbF) hw1)
  have hconst1 : ∀ z ∈ F⟮b⟯, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z _ hz ↦ hcK z hz
  have hα : ∀ c₀ d : F, c₀′ = 0 → ηtF ≠ c₀ * ηbF + d′ := by
    intro c₀ d hc₀ h
    obtain ⟨c, hc⟩ := hcC c₀ hc₀
    have hK : algebraMap F K ηtF = (d : K)′ + algebraMap Cc K c * algebraMap F K ηbF := by
      have := congrArg Subtype.val h
      change algebraMap F K ηtF = (c₀ : K) * algebraMap F K ηbF + (d : K)′ at this
      rw [this, hc]
      ring
    cases eb
    · exact hEnot c d d.2 hK
    · exact hOnot c d d.2 hK
  have htrt : Transcendental F⟮b⟯ t :=
    transcendental_second_primitive b t htrb ηbF ηtF hb ht hconst1 hα fun _ ↦ rfl
  -- the Liouville form in `F(b)(t)`
  set B : IntermediateField F⟮b⟯ K := (F⟮b⟯)⟮t⟯ with hB
  have hbB : b ∈ B := B.algebraMap_mem ⟨b, mem_adjoin_simple_self F b⟩
  have htB : t ∈ B := mem_adjoin_simple_self _ t
  have hFB : ∀ z ∈ F, z ∈ B := fun z hz ↦
    B.algebraMap_mem (algebraMap F F⟮b⟯ ⟨z, hz⟩)
  have hBc : ∀ z : K, z′ = 0 → z ∈ B := fun z hz ↦ hFB z (by
    obtain ⟨f, rfl⟩ := hcK z hz
    exact f.2)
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
    have : adjoin Kc ({w, y, θe, θo} : Set E) ≤ M1 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl | rfl)
      · exact hFB _ hx0
      · exact hFB _ hy0
      · exact hθeB
      · exact hθoB)
    exact this (hgen z)
  have hcf : ∀ z ∈ constField E K, z ∈ B := by
    let N : IntermediateField E K := { B.toSubfield with algebraMap_mem' := hEB }
    have : constField E K ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBc z hz
    exact fun z hz ↦ this hz
  -- the coefficients in `F`
  have hcm : ∀ k ∈ S, ψ (c0 k + c1 k * y) ∈ F := fun k hk ↦ by
    rw [map_add, map_mul]
    exact add_mem (hwF _ (hRat _ (hc k hk).1)) (mul_mem (hwF _ (hRat _ (hc k hk).2)) hy0)
  let cF : ℕ × ℕ → F := fun k ↦ if hk : k ∈ S then ⟨ψ (c0 k + c1 k * y), hcm k hk⟩ else 0
  have hcFv : ∀ k ∈ S, algebraMap F K (cF k) = ψ (c0 k + c1 k * y) := fun k hk ↦ by
    simp only [cF, dif_pos hk]
    rfl
  obtain ⟨d, k1, k2, hk1, hk2, hk20, hrel⟩ := lead_cond hcK b t ηbF ηtF hb ht htrb htrt S cF i0 j0
    hS hlead h00 sI cc u v (fun i hi ↦ ⟨(hd i hi).1, hcf _ (hd i hi).2.1, (hd i hi).2.2⟩)
    (hcf _ hv) (by
      rw [← heq, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hcFv k hk, map_mul, map_mul, map_pow, map_pow]
      cases eb <;> rfl)

  apply hne
  have hrelK := congrArg Subtype.val hrel
  change algebraMap F K (cF (i0, j0)) = (d : K)′ + (k1 : K) * algebraMap F K ηbF +
    (k2 : K) * algebraMap F K ηtF at hrelK
  rw [hcFv _ hS, ← hb, ← ht] at hrelK
  -- `F ⊆ E(Const K)`
  let N : IntermediateField Cc K :=
    { (constField E K).toSubfield with
      algebraMap_mem' := fun c ↦ mem_constField_of_deriv_eq_zero c.2 }
  have hψN : ∀ z : E, ψ z ∈ constField E K := fun z ↦ (constField E K).algebraMap_mem z
  have hwN : Cc⟮wK⟯ ≤ N := adjoin_le_iff.mpr (by
    rintro z rfl
    exact hψN w)
  have hFN : ∀ z ∈ F, z ∈ constField E K := fun z hz ↦ by
    obtain ⟨d0, d1, hd0, hd1, hde⟩ := EXC.decomp T p hsqc hlen hyT z hz
    rw [hSx] at hd0 hd1
    rw [hde, hSy]
    exact add_mem (hwN hd0) (mul_mem (hwN hd1) (hψN y))
  have hbN : b ∈ constField E K := by
    cases eb
    · exact hψN θo
    · exact hψN θe
  have htN : t ∈ constField E K := by
    cases eb
    · exact hψN θe
    · exact hψN θo
  have hk1K : ((k1 : F) : K)′ = 0 := congrArg Subtype.val hk1
  have hk2K : ((k2 : F) : K)′ = 0 := congrArg Subtype.val hk2
  refine (hasElementaryIntegral_iff_liouvilleIn _).mpr ⟨K, inferInstance, inferInstance,
    inferInstance, inferInstance, Empty, ∅, fun _ ↦ 0, fun _ ↦ 1,
    (d : K) + (k1 : K) * b + (k2 : K) * t, by simp, ?_, ?_⟩
  · exact add_mem (add_mem (hFN _ d.2) (mul_mem (hFN _ k1.2) hbN)) (mul_mem (hFN _ k2.2) htN)
  · rw [Finset.sum_empty, zero_add, Derivation.map_add, Derivation.map_add, Derivation.leibniz,
      Derivation.leibniz, hk1K, hk2K, smul_zero, smul_zero, add_zero, add_zero, smul_eq_mul,
      smul_eq_mul]
    exact hrelK

end Uni.TPC

namespace Uni

open UE

namespace TP

open AX LD CPoly

/-- **A remainder decided in its own field, the nodes put back** (as in `tpRem_ok`): the answer of
`D₀` on `g` is the decision for `g` in every field generated by the nodes of `e`. -/
lemma rem_ans (D0 : UE → Option Bool) (hD0 : UOK D0) (e g : UE) (ans : Bool)
    (hgn : ∀ n ∈ g.nodes, n ∈ e.nodes) (hz : zOK g (tpR e g) = true)
    (h : D0 g = some ans) {K' F' : Type} [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F']
    (hC : ∀ c : K', c′ = 0) (hconst : ∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F'))
    (x : F') (ρ : UE → F') (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen K' x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ g) := by
  have hRn : ∀ n ∈ tpR e g, n ∈ e.nodes := fun n hn ↦ by
    simp only [tpR, List.mem_reverse, List.mem_filter] at hn
    exact List.mem_eraseDups.mp hn.1
  have hsub : ∀ s ∈ (UE.add g (zsum (tpR e g))).nodes, s ∈ e.nodes := by
    intro s hs
    simp only [UE.nodes, List.mem_append] at hs
    rcases hs with hs | hs
    · exact hgn s hs
    · obtain ⟨m, hm, hsm⟩ := zsum_nodes _ s hs
      exact nodes_sub e m (hRn m hm) s hsm
  have hR' : Realizes x ρ (UE.add g (zsum (tpR e g))) := realizes_mono hsub hR
  have hG' : Gen K' x ρ (UE.add g (zsum (tpR e g))) := gen_sub hG fun s hs ↦ by
    by_cases hsg : s ∈ g.nodes
    · simp only [UE.nodes, List.mem_append]
      exact Or.inl hsg
    · have hsR : s ∈ tpR e g := by
        simp only [tpR, List.mem_reverse, List.mem_filter, decide_eq_true_eq,
          Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨List.mem_eraseDups.mpr hs, hsg⟩
      simp only [UE.nodes, List.mem_append]
      exact Or.inr (nodes_zsum _ s hsR s (self_mem_nodesU e s hs))
  exact zsum_spec g ans (hD0 g ans h) (tpR e g) hz K' F' hC hconst x ρ hx hR' hG'

/-- The checks of `tp2Core` without the certificate of the leading coefficient. -/
def tp3Core (P : CPoly ℚ) (a ue uo : UE) (d : Data) (ev : Bool) (e : UE) (r : Red) (i0 j0 : ℕ) :
    Bool :=
  let bN := if ev then UE.atan ue else UE.atan uo
  let tN := if ev then UE.atan uo else UE.atan ue
  let re := d.ηe.1.1
  let se := d.ηe.1.2
  let od := oData d.ηo.2 P
  let fl := AX.fList e 2
  e.nodes.all (fun n ↦ decide (n = UE.root 2 a ∨ n = UE.atan ue ∨ n = UE.atan uo)) &&
  (squarefreeCheck P && (decide (1 < (trim P).length) &&
  (primChk true ue re se && (squarefreeCheck se && (!isZero re &&
  (decide ((trim re).length < (trim se).length) &&
  (decide (UE.atan ue ∈ e.nodes) && (decide (UE.atan uo ∈ e.nodes) &&
  (decide (UE.root 2 a ∈ e.nodes) &&
  (tpChkG fl e (.mul (rfUE (od.1, mul od.2.1 od.2.2)) (.inv (.root 2 a))) (.atan uo) (.cst 0) &&
  (!isZero od.1 && (squarefreeCheck od.2.1 && (decide (1 < (trim od.2.1).length) &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 od.2.2 && (Tower.Tower2Spec.coprimeCheck od.2.1 od.1 &&
  (Tower.Tower2Spec.coprimeCheck od.2.1 P && (!isZero od.2.2 &&
  (tpChk fl e (tUE (.root 2 a) bN tN r.H) (tUE (.root 2 a) bN tN r.R) &&
  (leadOK r.R i0 j0 && (r.R.all fun t ↦ !isZero t.2.1.2 && !isZero t.2.2.2))))))))))))))))))))

/-- **One order of the arctangents, the leading coefficient without elementary integral** by
`D₀`. The only answer is *not elementary*. -/
def tp3At (D0 : UE → Option Bool) (d : Data) (ev : Bool) (e : UE) : Option Bool :=
  match d.yN, d.eN, d.oN with
  | .root 2 a, .atan ue, .atan uo =>
    match polyOf a, runRed d ev e with
    | some P, some (_, _, _, r) =>
      match lead2 r.R with
      | some ((i0, j0), c) =>
        if r.stuck && tp3Core P a ue uo d ev e r i0 j0 &&
            ((feUE (.root 2 a) c).nodes.all fun n ↦ decide (n ∈ e.nodes)) &&
            zOK (feUE (.root 2 a) c) (tpR e (feUE (.root 2 a) c)) then
          match D0 (feUE (.root 2 a) c) with
          | some false => some false
          | _ => none
        else none
      | none => none
    | _, _ => none
  | _, _, _ => none

set_option maxHeartbeats 3200000 in
/-- **`tp3At` is correct**: an answer is *not elementary*, by `tp_not_elem_D`. -/
theorem tp3At_spec (D0 : UE → Option Bool) (hD0 : UOK D0) (d : Data) (ev : Bool) (e : UE)
    (ans : Bool) (h : tp3At D0 d ev e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
    [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold tp3At at h
  split at h
  rotate_left
  · cases h
  rename_i a ue uo _ _ _
  split at h
  rotate_left
  · cases h
  rename_i P _ _ _ r hP _
  split at h
  rotate_left
  · cases h
  rename_i i0 j0 c hlead
  split_ifs at h with hchk
  split at h
  rotate_left
  · cases h
  rename_i hD
  obtain rfl := (Option.some.inj h).symm
  simp only [Bool.false_eq_true, false_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hstuck, hchk⟩, hgn⟩, hz⟩ := hchk
  have hne := rem_ans D0 hD0 e _ false hgn hz hD hC hconst x ρ hx hR hG
  simp only [Bool.false_eq_true, false_iff] at hne
  unfold tp3Core at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at hchk
  obtain ⟨hnodes, hPsq, hPlen, hpc, hsesq, hre0, hrese, hmemE, hmemO, hmemY, hchkO, hqn0, hmqsq,
    hmqlen, hc1, hc2, hc3, hMq0, hchkR, hlok, hden⟩ := hchk
  set y := ρ (UE.root 2 a) with hydef
  set θe := ρ (UE.atan ue) with hθedef
  set θo := ρ (UE.atan uo) with hθodef
  set re := d.ηe.1.1 with hredef
  set se := d.ηe.1.2 with hsedef
  set qn := (oData d.ηo.2 P).1 with hqndef
  set mq := (oData d.ηo.2 P).2.1 with hmqdef
  set Mq := (oData d.ηo.2 P).2.2 with hMqdef
  have hnzE : ∀ q : CPoly ℚ, isZero q = false → aeval x (toPoly q) ≠ 0 :=
    fun q hq ↦ Curves.MT.Front.P_ne_zero hC x hx q hq
  have hnzQ : ∀ q : CPoly ℚ, toPoly q ≠ 0 → isZero q = false := fun q hq ↦ by
    rcases h0 : isZero q
    · rfl
    · exact absurd ((isZero_iff q).mp h0) hq
  have hsqP := squarefreeCheck_sound hPsq
  have hy : y ^ 2 = aeval x (toPoly P) := (hR.1 2 a hmemY).trans (polyOf_val x ρ a P hP)
  have hP0 : aeval x (toPoly P) ≠ 0 := hnzE P (hnzQ P hsqP.ne_zero)
  have hy0 : y ≠ 0 := fun h0 ↦ hP0 (by rw [← hy, h0]; ring)
  have hθe : θe′ = aeval x (toPoly re) / aeval x (toPoly se) :=
    prim_deriv true ue re se hpc hC x ρ hx e hR hmemE
  have hmqsq' := squarefreeCheck_sound hmqsq
  have hmqMq : aeval x (toPoly mq * toPoly Mq) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hnzE mq (hnzQ mq hmqsq'.ne_zero)) (hnzE Mq hMq0)
  obtain ⟨q, hq⟩ := tpChkG_val x ρ _ e _ _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hchkO
  simp only [UE.val, val_rfUE, toPoly_mul, Rat.cast_zero, add_zero] at hq
  rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul] at hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul] at hq
    exact mul_ne_zero (div_ne_zero (hnzE qn hqn0) hmqMq) (inv_ne_zero hy0) hq
  have hθo : θo′ = ((q⁻¹ : ℚ) : E) * (aeval x (toPoly qn) / aeval x (toPoly mq * toPoly Mq)) / y := by
    have hq' : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    rw [← hθodef, ← hydef] at hq
    rw [map_mul]
    calc θo′ = ((q : E))⁻¹ * ((q : E) * θo′) := by rw [← mul_assoc, inv_mul_cancel₀ hq', one_mul]
      _ = ((q : E))⁻¹ * (aeval x (toPoly qn) / (aeval x (toPoly mq) * aeval x (toPoly Mq)) *
          y⁻¹) := by rw [← hq, map_mul]
      _ = _ := by rw [Rat.cast_inv]; ring
  have hgen : ∀ z : E, z ∈ adjoin Kc ({x, y, θe, θo} : Set E) := fun z ↦ by
    refine adjoin_le_iff.mpr ?_ (hG z)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin Kc _ (by simp)
    · rcases hnodes n hn with rfl | rfl | rfl
      · exact subset_adjoin Kc _ (by simp [hydef])
      · exact subset_adjoin Kc _ (by simp [hθedef])
      · exact subset_adjoin Kc _ (by simp [hθodef])
  obtain ⟨q', hq'⟩ := tpChk_val x ρ _ e _ _ hR hx (AX.fList_ok x ρ e hR hx 2) hchkR
  simp only [leadOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hlok
  obtain ⟨⟨⟨hnd, hS⟩, h00⟩, hlead'⟩ := hlok
  set S := (r.R.map (·.1)).toFinset with hSdef
  set c0 : ℕ × ℕ → E := fun k ↦ UE.val x ρ (rfUE (tget r.R k).1) with hc0def
  set c1 : ℕ × ℕ → E := fun k ↦ UE.val x ρ (rfUE (tget r.R k).2) with hc1def
  have hvalR : UE.val x ρ (tUE (.root 2 a) (if ev then UE.atan ue else UE.atan uo)
      (if ev then UE.atan uo else UE.atan ue) r.R) =
      ∑ k ∈ S, (c0 k + c1 k * y) * (if ev then θe else θo) ^ k.1 *
        (if ev then θo else θe) ^ k.2 := by
    rw [val_tUE, sum_keys (fun k c ↦ UE.val x ρ (feUE (.root 2 a) c) *
      (UE.val x ρ (if ev then UE.atan ue else UE.atan uo) ^ k.1 *
        UE.val x ρ (if ev then UE.atan uo else UE.atan ue) ^ k.2)) r.R hnd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [val_feUE]
    have e1 : UE.val x ρ (if ev then UE.atan ue else UE.atan uo) = if ev then θe else θo := by
      cases ev <;> rfl
    have e2 : UE.val x ρ (if ev then UE.atan uo else UE.atan ue) = if ev then θo else θe := by
      cases ev <;> rfl
    rw [e1, e2]
    simp only [hc0def, hc1def, UE.val]
    ring
  have hc : ∀ k ∈ S, c0 k ∈ adjoin Kc ({x} : Set E) ∧ c1 k ∈ adjoin Kc ({x} : Set E) :=
    fun k _ ↦ by
      simp only [hc0def, hc1def, val_rfUE]
      exact ⟨div_mem (aeval_mem_adj x _) (aeval_mem_adj x _),
        div_mem (aeval_mem_adj x _) (aeval_mem_adj x _)⟩
  have hcm : ((i0, j0), c) ∈ r.R := lead2_mem r.R hlead
  have hcget : tget r.R (i0, j0) = c := tget_of_mem r.R hnd _ hcm
  have hdeg0 : ∀ m : CPoly ℚ, 1 < (trim m).length → 0 < (toPoly m).natDegree := fun m hm ↦ by
    have htr : trim m ≠ [] := fun h0 ↦ by rw [h0] at hm; simp at hm
    have hL := length_trim htr
    omega
  have hnz0 : ∀ q : CPoly ℚ, isZero q = false → toPoly q ≠ 0 := fun q hq h0 ↦ by
    rw [(isZero_iff q).mpr h0] at hq
    cases hq
  have hne' : ¬HasElementaryIntegral (c0 (i0, j0) + c1 (i0, j0) * y) := by
    have hv : c0 (i0, j0) + c1 (i0, j0) * y = UE.val x ρ (feUE (.root 2 a) c) := by
      rw [val_feUE]
      simp only [hc0def, hc1def, hcget]
      rfl
    rw [hv]
    exact hne
  intro hEl
  refine TPC.tp_not_elem_D hC x y θe θo hx P hPsq hPlen hy (toPoly re) (toPoly se) hθe
    (squarefreeCheck_sound hsesq) (degree_lt_of_trim_length_lt hrese) (hnz0 re hre0)
    (toPoly qn) (toPoly mq) (toPoly Mq) q⁻¹ (inv_ne_zero hq0) hθo (hdeg0 mq hmqlen) hmqsq'
    (Tower.coprimeCheck_sound hc1) (Tower.coprimeCheck_sound hc2) (Tower.coprimeCheck_sound hc3)
    (hnz0 Mq hMq0) hgen ev S c0 c1 hc i0 j0 (List.mem_toFinset.mpr hS)
    (fun k hk ↦ hlead' k (List.mem_toFinset.mp hk)) h00 hne' ?_
  rw [← hvalR]
  have := hEl.sub (hasElementaryIntegral_of_deriv
    ((q' : E) * UE.val x ρ (tUE (.root 2 a) (if ev then UE.atan ue else UE.atan uo)
      (if ev then UE.atan uo else UE.atan ue) r.H)))
  rwa [hq', add_sub_cancel_left] at this

lemma tp3At_ok (D0 : UE → Option Bool) (hD0 : UOK D0) (d : Data) (ev : Bool) :
    UOK (tp3At D0 d ev) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    tp3At_spec D0 hD0 d ev e ans h hC hconst x ρ hx hR hG

/-- **Two arctangents, the leading coefficient without elementary integral** (not elementary
only). -/
def tp3 (D0 : UE → Option Bool) (e : UE) : Option Bool :=
  (findData e).bind fun d ↦ (tp3At D0 d true e).orElse fun _ ↦ tp3At D0 d false e

lemma tp3_ok (D0 : UE → Option Bool) (hD0 : UOK D0) : UOK (tp3 D0) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold tp3 at h
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
  rcases res_orElse_some _ _ _ h with h1 | h1
  · exact tp3At_ok D0 hD0 d true e ans h1 K' F' hC hconst x ρ hx hR hG
  · exact tp3At_ok D0 hD0 d false e ans h1 K' F' hC hconst x ρ hx hR hG

/-- `tpD`, then `tp3`. -/
def tpD3 (D0 : UE → Option Bool) (e : UE) : Option Bool := (tpD D0 e).orElse fun _ ↦ tp3 D0 e

lemma tpD3_ok (D0 : UE → Option Bool) (hD0 : UOK D0) : UOK (tpD3 D0) :=
  (tpD_ok D0 hD0).orElse (tp3_ok D0 hD0)

end TP

/-- **Two arcsines over two conics of genus 1**, with the leading coefficient also decided by
`D₀` (`TP.tpD3`). -/
def asnTP3 (D0 : UE → Option Bool) (e : UE) : Option Bool :=
  asnDC (RNG.rnRun (dzRun (TP.tpD3 D0))) e

/-- **`asnTP3` is correct**, for a correct `D₀`. -/
theorem asnTP3_spec (D0 : UE → Option Bool) (hD0 : UOK D0) (e : UE) (ans : Bool)
    (h : asnTP3 D0 e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnDC_ok _ (RNG.rnRun_ok _ (dzRun_ok _ (TP.tpD3_ok D0 hD0))) e ans h Kc E hC hconst x ρ hx hR hG

/-- `asnTP3` with `uDecideS`: **correct for every search**. -/
theorem asnTP3S_spec (search : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (ans : Bool) (h : asnTP3 (fun g ↦ uDecideS (search g) g) e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnTP3_spec _ (fun g ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    uDecideS_spec (search g) g ans h hC hconst x ρ hx hR hG) e ans h hC hconst x ρ hx hR hG

end Uni
