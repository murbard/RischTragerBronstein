import RischTragerBronstein.Mixed.AsinQKCore
import RischTragerBronstein.Liouville.ProperFraction
import RischTragerBronstein.Liouville.HermitePrimitive

/-!
# The square root of the arctangent of an arcsine beside a third arcsine (#1316)

#1316 of the arcsine cluster: `θ₃′/(2 √(atan θ₃) (θ₅² + 1))`, `θ_k = asin(x/k)`. After the first
conic read on a line, `F = C(w, y)` (`y² = p(w)`, genus 1), `b = θ₃` and `t = θ₅` the two arcsines
(one with an even derivative `θ_e′ ∈ C(w)`, the other odd), `A = atan b` and `z = √A`; the integrand
is `U + G/(z (t² + a))` with `G ∈ C(w, y)` nonzero, `U ∈ F(b, A, z)`, `a ∈ ℚ` nonzero.

* **`no_quad_pole`** (generic base `F₀`, `t` primitive transcendental, no new constants): a
  derivative in `F₀(t)` has no part `β/(t² + a)`: `d′ = α + β/(t² + a)` forces `β = 0`
  (`deriv_eq_poly_add_proper`: a proper fraction with a squarefree denominator is not a derivative).
* **`quad_residue_c0`**: the second coefficient of the residue test at `t² + a`
  (`QRC.quad_residue` uses the first): `2ρ₁′a + ρ₁a′ = 0`, `ρ₁ = (a′β₁ − 2ηβ₀)/(4η²a + a′²)`; for
  `a′ = 0`, `β₁ = 0`: `(β₀/η)′ = 0` (`quad_res0`).
* **`ak_not_elem`**: the tower `F ⊂ F(b) ⊂ F(b)(A) ⊂ F(b)(A)(z)`, then `t`:
  `b` over `F` (the even and odd certificates of `TPC.tp_not_elem`); `A` over `F(b)`
  (`A′ = κ η_b/(b² + a_A)` is not a derivative there: `no_quad_pole`); `z ∉ F(b)(A)` (`A`
  transcendental is not a square: `QKC.not_sq_adjoin`); `t` over `F(b)(A)` (a derivative there of
  `η_t` is `c A′ + d′` with `d ∈ F(b)` by `liouville_step_primitive`, `c = 0` by `no_quad_pole`, and
  `η_t` is not a limited integral over `F`), hence over the algebraic extension `F(b)(A)(z)`
  (`Transcendental.extendScalars`). The residue at `t² + a` (`quad_res0`): `G/(z η_t)` would be a
  constant, so `z ∈ F`, a contradiction.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni.AKC

open Curves Curves.MT Curves.MT.Front CPoly Sup Biquad

universe u

section Top

variable {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  [Differential F] [Differential K] [DifferentialAlgebra F K]

/-- **No simple pole at `t² + a` in a derivative**: `d′ = α + β/(t² + a)` with `d ∈ F₀(t)`
forces `β = 0`. -/
theorem no_quad_pole (t : K) (htr : Transcendental F t) (η : F) (ht : t′ = algebraMap F K η)
    (hconst : ∀ z ∈ F⟮t⟯, z′ = 0 → z ∈ Set.range (algebraMap F K))
    (a α β : F) (ha : a ≠ 0) (d : K) (hd : d ∈ F⟮t⟯)
    (h : d′ = algebraMap F K α + algebraMap F K β / (t ^ 2 + algebraMap F K a)) : β = 0 := by
  classical
  have hw : t′ = aeval t (C η) := by rw [aeval_C, ht]
  let _ := algebraAdjoinSimple (F := F) t
  let _ : Differential F[X] := polynomialOfDeriv (C η)
  let _ : Differential F⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t (C η) hw)
  have hFR : IsFractionRing F[X] F⟮t⟯ := isFractionRing_adjoin_simple t htr
  have hDA : DifferentialAlgebra F[X] F⟮t⟯ := differentialAlgebra_adjoin_simple t (C η) hw
  have hinjt : Function.Injective (aeval t : F[X] →ₐ[F] K) := transcendental_iff_injective.mp htr
  have hconstP : ∀ P : F[X], P′ = 0 → ∃ e : F, P = C e := fun P hP ↦ by
    have h1 : ((algebraMap F[X] F⟮t⟯ P : F⟮t⟯) : K)′ = 0 := by
      have := congrArg (fun y : F⟮t⟯ ↦ (y : K)) (deriv_algebraMap (A := F[X]) (B := F⟮t⟯) P)
      simp only [hP, map_zero, ZeroMemClass.coe_zero] at this
      exact this
    obtain ⟨e, he⟩ := hconst _ (algebraMap F[X] F⟮t⟯ P).2 h1
    refine ⟨e, hinjt ?_⟩
    rw [aeval_C, he, algebraMap_adjoinSimple]
  have hD : ∀ P : F[X], P′ = implicitDeriv (C η) P := fun _ ↦ rfl
  have hnorm : ∀ p : F[X], Irreducible p → ¬p ∣ p′ := fun p hp ↦
    not_dvd_deriv_of_irreducible_primitive η hD hconstP hp
  set sd : F[X] := X ^ 2 + C a with hsd
  have hsq : Squarefree sd := S3C.sq_add_C_squarefree a ha
  have hsd2 : sd.degree = 2 := by
    rw [hsd]
    exact degree_X_pow_add_C (by norm_num) a
  by_contra hβ
  have hdeg : (C β).degree < sd.degree := by
    rw [degree_C hβ, hsd2]
    exact compareOfLessAndEq_eq_lt.mp rfl
  have hcoe : ∀ P : F[X], ((algebraMap F[X] F⟮t⟯ P : F⟮t⟯) : K) = aeval t P :=
    fun P ↦ algebraMap_adjoinSimple t P
  obtain ⟨hb, -⟩ := deriv_eq_poly_add_proper (K := F⟮t⟯) hnorm (C α) (C β) sd hsq hdeg ⟨d, hd⟩
    (Subtype.ext (by
      change d′ = _
      rw [h, IntermediateField.coe_add, IntermediateField.coe_div, hcoe, hcoe, hcoe, hsd]
      simp only [map_add, map_pow, aeval_X, aeval_C]))
  exact hβ (C_eq_zero.mp hb)

/-- **The residue at `t² + a`, second coefficient**: a Liouville form of
`A(t) + (β₁ t + β₀)/(t² + a)` with `Δ = 4η²a + a′² ≠ 0` gives `2ρ₁′a + ρ₁a′ = 0` for
`ρ₁ = (a′β₁ − 2ηβ₀)/Δ`. -/
theorem quad_residue_c0 (t : K) (htr : Transcendental F t) (η : F) (ht : t′ = algebraMap F K η)
    (hconst : ∀ z ∈ F⟮t⟯, z′ = 0 → z ∈ Set.range (algebraMap F K))
    (a β1 β0 : F) (A : F[X]) (hΔ : 4 * η ^ 2 * a + a′ ^ 2 ≠ 0)
    {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → K) (hu : ∀ i ∈ s, u i ∈ F⟮t⟯ ∧ u i ≠ 0)
    (hc : ∀ i ∈ s, (c i)′ = 0) (v : K) (hv : v ∈ F⟮t⟯)
    (heq : aeval t A + (algebraMap F K β1 * t + algebraMap F K β0) / (t ^ 2 + algebraMap F K a) =
      ∑ i ∈ s, algebraMap F K (c i) * logDeriv (u i) + v′) :
    -(2 * ((a′ * β1 - 2 * η * β0) / (4 * η ^ 2 * a + a′ ^ 2))′ * a) -
      (a′ * β1 - 2 * η * β0) / (4 * η ^ 2 * a + a′ ^ 2) * a′ = 0 := by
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
  have hT : residueTest (C r1 * X + C r0) sd - C (2 * r1′) * sd =
      C (2 * r0′) * X + C (-(2 * r1′ * a) - r1 * a′) := by
    unfold residueTest
    rw [hmapsd, hdsd, map_add, Derivation.leibniz, mapCoeffs_C, mapCoeffs_C, mapCoeffs_X, smul_zero,
      zero_add, smul_eq_mul, derivative_add, derivative_C, add_zero, derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_X, mul_one, hsd]
    simp only [map_mul, map_sub, map_neg]
    ring
  have hdvd2 : sd ∣ C (2 * r0′) * X + C (-(2 * r1′ * a) - r1 * a′) := by
    rw [← hT]
    exact dvd_sub hdvd (dvd_mul_left _ _)
  have hdeg : (C (2 * r0′) * X + C (-(2 * r1′ * a) - r1 * a′)).natDegree < sd.natDegree := by
    have h2 : sd.natDegree = 2 := by rw [hsd, natDegree_add_C, natDegree_X_pow]
    rw [h2]
    exact lt_of_le_of_lt natDegree_linear_le (by norm_num)
  have h0 := eq_zero_of_dvd_of_natDegree_lt hdvd2 hdeg
  have h1 := congrArg (fun P : F[X] ↦ P.coeff 0) h0
  simp only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero] at h1
  simpa using h1

/-- **The residue at `t² + a`, `a` constant, no `t` in the numerator**: `(β₀/η)′ = 0`. -/
theorem quad_res0 (t : K) (htr : Transcendental F t) (η : F) (ht : t′ = algebraMap F K η)
    (hconst : ∀ z ∈ F⟮t⟯, z′ = 0 → z ∈ Set.range (algebraMap F K))
    (a β0 : F) (A : F[X]) (ha : a ≠ 0) (ha' : a′ = 0) (hη : η ≠ 0)
    {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → K) (hu : ∀ i ∈ s, u i ∈ F⟮t⟯ ∧ u i ≠ 0)
    (hc : ∀ i ∈ s, (c i)′ = 0) (v : K) (hv : v ∈ F⟮t⟯)
    (heq : aeval t A + algebraMap F K β0 / (t ^ 2 + algebraMap F K a) =
      ∑ i ∈ s, algebraMap F K (c i) * logDeriv (u i) + v′) :
    (β0 / η)′ = 0 := by
  have hΔ : 4 * η ^ 2 * a + a′ ^ 2 ≠ 0 := by
    rw [ha', zero_pow two_ne_zero, add_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hη)) ha
  have h := quad_residue_c0 t htr η ht hconst a 0 β0 A hΔ s c u hu hc v hv (by
    rw [map_zero, zero_mul, zero_add]
    exact heq)
  rw [ha'] at h
  have e : (0 * 0 - 2 * η * β0) / (4 * η ^ 2 * a + 0 ^ 2) = -(1 / (2 * a)) * (β0 / η) := by
    rw [zero_mul, zero_sub, zero_pow two_ne_zero, add_zero]
    field_simp
    ring
  rw [e] at h
  have h2 : (-(1 / (2 * a)) * (β0 / η))′ = -(1 / (2 * a)) * (β0 / η)′ := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hc0 : (-(1 / (2 * a)))′ = 0 := by
      rw [Derivation.map_neg, div_eq_mul_inv, one_mul, Derivation.leibniz_inv, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, ha']
      have h2' : (2 : F)′ = 0 := by
        have := Derivation.map_natCast (Differential.deriv : Derivation ℤ F F) 2
        simpa using this
      rw [h2']
      simp
    rw [hc0]
    ring
  rw [h2] at h
  have key : -(2 * (-(1 / (2 * a)) * (β0 / η)′) * a) - -(1 / (2 * a)) * (β0 / η) * 0 =
      (β0 / η)′ := by
    field_simp
    ring
  rw [key] at h
  exact h

end Top


section MainThm

set_option maxHeartbeats 8000000 in
/-- **The square root of `A = atan b` beside a third arcsine `t`: not elementary by the residue at
`t² + a`.** `F = C(w, y)`, `θ_e′ = r_e/s_e`, `θ_o′` odd (the data of `TPC.tp_not_elem`), `b` the
inner arcsine (`θ_e` iff `eb`), `A′ = κ b′/(b² + a_A)`, `z² = A`; the integrand `U + G/(z (t² + a))`
with `U ∈ C(w, y, b, A, z)`, `G ∈ C(w, y)` nonzero. -/
theorem ak_not_elem {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (w y θe θo A z : E) (hw : w′ = 1) (p : CPoly ℚ)
    (hsqc : squarefreeCheck p = true) (hlen : 1 < (trim p).length)
    (hy : y ^ 2 = aeval w (toPoly p))
    (re se : ℚ[X]) (hθe : θe′ = aeval w re / aeval w se) (hse : Squarefree se)
    (hdeg : re.degree < se.degree) (hre : re ≠ 0)
    (qn mq Mq : ℚ[X]) (cq : ℚ) (hcq : cq ≠ 0)
    (hθo : θo′ = (cq : E) * (aeval w qn / aeval w (mq * Mq)) / y)
    (hmq : 0 < mq.natDegree) (hmqsq : Squarefree mq) (hq1 : IsCoprime mq Mq)
    (hq2 : IsCoprime mq qn) (hq3 : IsCoprime mq (toPoly p)) (hMq : Mq ≠ 0)
    (eb : Bool) (κ aA : ℚ) (hκ : κ ≠ 0) (haA : aA ≠ 0)
    (hA : A′ = (κ : E) * (if eb then θe else θo)′ / ((if eb then θe else θo) ^ 2 + (aA : E)))
    (hz : z ^ 2 = A)
    (hgen : ∀ v : E, v ∈ adjoin Kc ({w, y, θe, θo, A, z} : Set E))
    (U G : E) (hU : U ∈ adjoin Kc ({w, y, if eb then θe else θo, A, z} : Set E))
    (hG : G ∈ adjoin Kc ({w, y} : Set E)) (hG0 : G ≠ 0) (a : ℚ) (ha : a ≠ 0) :
    ¬HasElementaryIntegral (U + G / (z * ((if eb then θo else θe) ^ 2 + (a : E)))) := by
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
  have hdC : ∀ q : ℚ[X], aeval wK (derivative (q.map (algebraMap ℚ Cc))) =
      aeval wK (derivative q) := fun q ↦ by rw [derivative_map, haevC]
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
  have hchar2 : CharZero F⟮b⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮b⟯).injective
  have hbF1 : b ∈ F⟮b⟯ := mem_adjoin_simple_self F b
  have hηb0 : ηbF ≠ 0 := fun h0 ↦ hndb 0 (by rw [h0, map_zero])
  have hbK : ψ (if eb then θe else θo) = b := by cases eb <;> rfl
  have htK : ψ (if eb then θo else θe) = t := by cases eb <;> rfl
  have hcC1 : ∀ v : F⟮b⟯, v′ = 0 → ∃ k : Cc, (v : K) = algebraMap Cc K k := fun v hv ↦
    ⟨⟨(v : K), congrArg Subtype.val hv⟩, rfl⟩
  -- (1) `A` over `F(b)`
  have hAmem : (κ : K) * algebraMap F K ηbF / (b ^ 2 + (aA : K)) ∈ F⟮b⟯ :=
    div_mem (mul_mem (SubfieldClass.ratCast_mem _ κ) ((F⟮b⟯).algebraMap_mem ηbF))
      (add_mem (pow_mem hbF1 2) (SubfieldClass.ratCast_mem _ aA))
  set ηA1 : F⟮b⟯ := ⟨_, hAmem⟩ with hηA1
  set AK := ψ A with hAKdef
  set zK := ψ z with hzKdef
  have hAK : AK′ = algebraMap F⟮b⟯ K ηA1 := by
    change AK′ = (κ : K) * algebraMap F K ηbF / (b ^ 2 + (aA : K))
    rw [hAKdef, hψd, hA, map_div₀, map_mul, map_add, map_pow, map_ratCast, map_ratCast, ← hψd, hbK,
      hb]
  have hndA : ∀ d : F⟮b⟯, d′ ≠ ηA1 := by
    intro d hd'
    have hdK : (d : K)′ = algebraMap F K 0 +
        algebraMap F K ((κ : F) * ηbF) / (b ^ 2 + algebraMap F K (aA : F)) := by
      have := congrArg Subtype.val hd'
      change (d : K)′ = (κ : K) * algebraMap F K ηbF / (b ^ 2 + (aA : K)) at this
      rw [this, map_zero, zero_add, map_mul, map_ratCast, map_ratCast]
    have h0 := no_quad_pole b htrb ηbF hb hconst1 (aA : F) 0 ((κ : F) * ηbF)
      (by exact_mod_cast haA) (d : K) d.2 hdK
    exact mul_ne_zero (by exact_mod_cast hκ) hηb0 h0
  have htrA : Transcendental F⟮b⟯ AK := transcendental_primitive ηA1 hAK hndA
  have hwA : AK′ = aeval AK (C ηA1) := by rw [aeval_C, hAK]
  have hA2c : DerivClosed (F⟮b⟯)⟮AK⟯ := derivClosed_adjoin_simple AK (C ηA1) hwA
  let _ : Differential (F⟮b⟯)⟮AK⟯ := differentialOfDerivClosed hA2c
  have hDA3 : DifferentialAlgebra (F⟮b⟯)⟮AK⟯ K := differentialAlgebra_of_derivClosed hA2c
  have hchar3 : CharZero (F⟮b⟯)⟮AK⟯ :=
    charZero_of_injective_algebraMap (algebraMap F⟮b⟯ (F⟮b⟯)⟮AK⟯).injective
  have hconstA : ∀ v ∈ (F⟮b⟯)⟮AK⟯, v′ = 0 → v ∈ Set.range (algebraMap F⟮b⟯ K) := fun v _ hv ↦ by
    obtain ⟨f, rfl⟩ := hcK v hv
    exact ⟨algebraMap F F⟮b⟯ f, (IsScalarTower.algebraMap_apply F F⟮b⟯ K f).symm⟩
  -- (2) `t` over `F(b)(A)`
  set ηt2 : (F⟮b⟯)⟮AK⟯ := algebraMap F⟮b⟯ _ (algebraMap F F⟮b⟯ ηtF) with hηt2
  have ht2K : algebraMap (F⟮b⟯)⟮AK⟯ K ηt2 = algebraMap F K ηtF := by
    rw [hηt2, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have ht2 : t′ = algebraMap (F⟮b⟯)⟮AK⟯ K ηt2 := by rw [ht2K]; exact ht
  have hndt : ∀ d : (F⟮b⟯)⟮AK⟯, d′ ≠ ηt2 := by
    intro d hd'
    have h1 : (d : K)′ = algebraMap F K ηtF := by
      rw [← ht2K]
      exact congrArg Subtype.val hd'
    obtain ⟨_e, c₀, d₁, -, hc₀, hrel⟩ := liouville_step_primitive (F := F⟮b⟯) AK htrA ηA1 hAK
      hconstA (∅ : Finset Empty) (fun _ ↦ 0) (fun _ ↦ 1) (by simp) (d : K) d.2
      (algebraMap F F⟮b⟯ ηtF) (by
        rw [Finset.sum_empty, zero_add, h1, ← IsScalarTower.algebraMap_apply])
    rw [Finset.sum_empty, zero_add] at hrel
    obtain ⟨k, hk⟩ := hcC1 c₀ hc₀
    have hrelK := congrArg Subtype.val hrel
    change algebraMap F K ηtF = (c₀ : K) * ((κ : K) * algebraMap F K ηbF / (b ^ 2 + (aA : K))) +
      (d₁ : K)′ at hrelK
    rw [hk] at hrelK
    set β : F := -(algebraMap Cc F k * ((κ : F) * ηbF)) with hβ
    have hβK : algebraMap F K β = -(algebraMap Cc K k * ((κ : K) * algebraMap F K ηbF)) := by
      rw [hβ, map_neg, map_mul, map_mul, map_ratCast, ← IsScalarTower.algebraMap_apply Cc F K]
    have hd1K : (d₁ : K)′ = algebraMap F K ηtF + algebraMap F K β /
        (b ^ 2 + algebraMap F K (aA : F)) := by
      rw [hβK, map_ratCast]
      linear_combination -hrelK
    have hβ0 := no_quad_pole b htrb ηbF hb hconst1 (aA : F) ηtF β (by exact_mod_cast haA)
      (d₁ : K) d₁.2 hd1K
    have hk0 : algebraMap Cc K k = 0 := by
      rw [hβ, neg_eq_zero] at hβ0
      have hk' : algebraMap Cc F k = 0 :=
        (mul_eq_zero.mp hβ0).resolve_right (mul_ne_zero (by exact_mod_cast hκ) hηb0)
      rw [IsScalarTower.algebraMap_apply Cc F K, hk', map_zero]
    rw [hk0, zero_mul, zero_add] at hrelK
    exact deriv_ne_of_not_limited b htrb ηbF hb hconst1 ηtF hα (d₁ : K) d₁.2 hrelK.symm
  have htrt2 : Transcendental (F⟮b⟯)⟮AK⟯ t := transcendental_primitive ηt2 ht2 hndt
  -- (3) `z = √A` is not in `F(b)(A)`; `M = F(b)(A)(z)`
  have hzA : zK ^ 2 = AK := by rw [hzKdef, hAKdef, ← map_pow, hz]
  have hAK0 : AK ≠ 0 := fun h0 ↦ htrA (by rw [h0]; exact isAlgebraic_zero)
  have hzK0 : zK ≠ 0 := fun h0 ↦ hAK0 (by rw [← hzA, h0]; ring)
  have hznot : zK ∉ (F⟮b⟯)⟮AK⟯ := fun hm ↦ QKC.not_sq_adjoin (F := F⟮b⟯) AK htrA zK hm hzA
  have hAm2 : AK ∈ (F⟮b⟯)⟮AK⟯ := mem_adjoin_simple_self _ AK
  have hz2 : 2 * zK * zK′ = algebraMap F⟮b⟯ K ηA1 := by
    rw [← hAK, ← hzA, pow_two, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have hzd' : zK′ = algebraMap F⟮b⟯ K ηA1 / (AK + AK) * zK := by
    rw [← hz2, ← hzA]
    field_simp
    ring
  have hcz : algebraMap F⟮b⟯ K ηA1 / (AK + AK) ∈ (F⟮b⟯)⟮AK⟯ :=
    div_mem ((F⟮b⟯)⟮AK⟯.algebraMap_mem ηA1) (add_mem hAm2 hAm2)
  set cz : (F⟮b⟯)⟮AK⟯ := ⟨_, hcz⟩ with hczdef
  have hzw : zK′ = aeval zK (C cz * X) := by
    rw [map_mul, aeval_C, aeval_X]
    exact hzd'
  set M := ((F⟮b⟯)⟮AK⟯)⟮zK⟯ with hMdef
  have hMc : DerivClosed M := derivClosed_adjoin_simple zK (C cz * X) hzw
  let _ : Differential M := differentialOfDerivClosed hMc
  have hDAM : DifferentialAlgebra M K := differentialAlgebra_of_derivClosed hMc
  have hcharM : CharZero M := charZero_of_injective_algebraMap (algebraMap (F⟮b⟯)⟮AK⟯ M).injective
  have hzint : IsIntegral (F⟮b⟯)⟮AK⟯ zK := ⟨X ^ 2 - C ⟨AK, hAm2⟩, monic_X_pow_sub_C _ two_ne_zero,
    by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    change zK ^ 2 - AK = 0
    rw [hzA, sub_self]⟩
  have : FiniteDimensional (F⟮b⟯)⟮AK⟯ M := IntermediateField.adjoin.finiteDimensional hzint
  have hInt : Algebra.IsIntegral (F⟮b⟯)⟮AK⟯ M := Algebra.IsIntegral.of_finite _ _
  have htrt : Transcendental M t := htrt2.extendScalars_of_isIntegral M
  have hFM : ∀ v ∈ F, v ∈ M := fun v hv ↦
    M.algebraMap_mem (algebraMap F⟮b⟯ (F⟮b⟯)⟮AK⟯ (algebraMap F F⟮b⟯ ⟨v, hv⟩))
  have hbM : b ∈ M := M.algebraMap_mem (algebraMap F⟮b⟯ (F⟮b⟯)⟮AK⟯ ⟨b, hbF1⟩)
  have hAM : AK ∈ M := M.algebraMap_mem ⟨AK, hAm2⟩
  have hzM : zK ∈ M := mem_adjoin_simple_self _ zK
  have hMcK : ∀ v ∈ M⟮t⟯, v′ = 0 → v ∈ Set.range (algebraMap M K) := fun v _ hv ↦ by
    obtain ⟨f, hf⟩ := hcK v hv
    exact ⟨⟨_, hFM _ f.2⟩, hf⟩
  -- the Liouville form in `M(t)`
  set B : IntermediateField M K := M⟮t⟯ with hB
  have hMB : ∀ v ∈ M, v ∈ B := fun v hv ↦ B.algebraMap_mem ⟨v, hv⟩
  have htB : t ∈ B := mem_adjoin_simple_self _ t
  have hBc : ∀ v : K, v′ = 0 → v ∈ B := fun v hv ↦ hMB v (hFM v (by
    obtain ⟨f, rfl⟩ := hcK v hv
    exact f.2))
  have hθeB : ψ θe ∈ B := by
    cases eb
    · exact htB
    · exact hMB _ hbM
  have hθoB : ψ θo ∈ B := by
    cases eb
    · exact hMB _ hbM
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
  have hEB : ∀ v : E, ψ v ∈ B := fun v ↦ by
    have : adjoin Kc ({w, y, θe, θo, A, z} : Set E) ≤ M1 := adjoin_le_iff.mpr (by
      rintro v (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hMB _ (hFM _ hx0)
      · exact hMB _ (hFM _ hy0)
      · exact hθeB
      · exact hθoB
      · exact hMB _ hAM
      · exact hMB _ hzM)
    exact this (hgen v)
  have hcf : ∀ v ∈ constField E K, v ∈ B := by
    let N : IntermediateField E K := { B.toSubfield with algebraMap_mem' := hEB }
    have : constField E K ≤ N := adjoin_le_iff.mpr fun v hv ↦ hBc v hv
    exact fun v hv ↦ this hv
  -- `U`, `G` in `M`
  let M2 : IntermediateField Kc E :=
    { carrier := {k | ψ k ∈ M}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ M; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ M; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ M; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ M; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun k ↦ by
        change ψ (algebraMap Kc E k) ∈ M
        obtain ⟨f, hf⟩ := hcK _ (hKc k)
        rw [← hf]
        exact hFM _ f.2
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ M; rw [map_inv₀]; exact inv_mem hk }
  have hUM : ψ U ∈ M := by
    have : adjoin Kc ({w, y, if eb then θe else θo, A, z} : Set E) ≤ M2 := adjoin_le_iff.mpr (by
      rintro v (rfl | rfl | rfl | rfl | rfl)
      · exact hFM _ hx0
      · exact hFM _ hy0
      · change ψ (if eb then θe else θo) ∈ M
        rw [hbK]
        exact hbM
      · exact hAM
      · exact hzM)
    exact this hU
  let M3 : IntermediateField Kc E :=
    { carrier := {k | ψ k ∈ F}
      mul_mem' := fun {k l} hk hl ↦ by
        change ψ (k * l) ∈ F; rw [map_mul]; exact mul_mem hk hl
      one_mem' := by change ψ 1 ∈ F; rw [map_one]; exact one_mem _
      add_mem' := fun {k l} hk hl ↦ by
        change ψ (k + l) ∈ F; rw [map_add]; exact add_mem hk hl
      zero_mem' := by change ψ 0 ∈ F; rw [map_zero]; exact zero_mem _
      algebraMap_mem' := fun k ↦ by
        obtain ⟨f, hf⟩ := hcK _ (hKc k)
        change ψ (algebraMap Kc E k) ∈ F
        rw [← hf]
        exact f.2
      inv_mem' := fun k hk ↦ by
        change ψ k⁻¹ ∈ F; rw [map_inv₀]; exact inv_mem hk }
  have hGF : ψ G ∈ F := by
    have : adjoin Kc ({w, y} : Set E) ≤ M3 := adjoin_le_iff.mpr (by
      rintro v (rfl | rfl)
      · exact hx0
      · exact hy0)
    exact this hG
  have hGK0 : ψ G ≠ 0 := (map_ne_zero ψ).mpr hG0
  -- the residue at `t² + a`
  set U1 : M := ⟨ψ U, hUM⟩ with hU1
  set β0 : M := ⟨ψ G / zK, div_mem (hFM _ hGF) hzM⟩ with hβ0
  set aM : M := (a : M) with haM
  set ηtM : M := ⟨algebraMap F K ηtF, hFM _ ηtF.2⟩ with hηtM
  have ht3 : t′ = algebraMap M K ηtM := ht
  have hηt0 : ηtM ≠ 0 := by
    intro h0
    have h1 : algebraMap F K ηtF = 0 := congrArg Subtype.val h0
    apply hndt 0
    apply Subtype.ext
    change (0 : K)′ = algebraMap (F⟮b⟯)⟮AK⟯ K ηt2
    rw [ht2K, h1, map_zero]
  have hex : ∀ i, ∃ f : M, i ∈ sI → algebraMap M K f = cc i ∧ f′ = 0 := fun i ↦ by
    by_cases hi : i ∈ sI
    · obtain ⟨f, hf⟩ := hcK _ (hd i hi).1
      exact ⟨⟨cc i, hFM _ (by rw [← hf]; exact f.2)⟩, fun _ ↦ ⟨rfl, Subtype.ext (hd i hi).1⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose cF hcF using hex
  have hres := quad_res0 (F := M) t htrt ηtM ht3 hMcK aM β0 (C U1) (by rw [haM]; exact_mod_cast ha)
    (Differential.deriv_ratCast_L a) hηt0 sI cF u
    (fun i hi ↦ ⟨hcf _ (hd i hi).2.1, (hd i hi).2.2⟩) (fun i hi ↦ (hcF i hi).2) v (hcf _ hv) (by
      rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(hcF i hi).1]), ← heq, aeval_C, map_ratCast,
        map_add, map_div₀, map_mul, map_add, map_pow, map_ratCast, htK]
      change ψ U + ψ G / zK / (t ^ 2 + (a : K)) = ψ U + ψ G / (zK * (t ^ 2 + (a : K)))
      rw [div_div])
  -- `G/(z η_t)` constant: `z ∈ F`
  have hresK := congrArg Subtype.val hres
  change (ψ G / zK / algebraMap F K ηtF)′ = 0 at hresK
  obtain ⟨k, hk⟩ := hcK _ hresK
  have hηK0 : algebraMap F K ηtF ≠ 0 := fun h0 ↦ hηt0 (Subtype.ext h0)
  have hk0 : algebraMap F K k ≠ 0 := by
    rw [hk]
    exact div_ne_zero (div_ne_zero hGK0 hzK0) hηK0
  have hzF : zK = ψ G / (algebraMap F K ηtF * algebraMap F K k) := by
    rw [hk]
    field_simp
  apply hznot
  rw [hzF]
  have hF2 : ∀ v ∈ F, v ∈ (F⟮b⟯)⟮AK⟯ := fun v hv ↦
    (F⟮b⟯)⟮AK⟯.algebraMap_mem (algebraMap F F⟮b⟯ ⟨v, hv⟩)
  exact hF2 _ (div_mem hGF (mul_mem ηtF.2 k.2))

end MainThm

end Uni.AKC
