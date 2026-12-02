import RischTragerBronstein.Mixed.AsinTPCore
import RischTragerBronstein.Computable.HyperexpWLaurent

/-!
# An exponential of an arcsine over a hyperelliptic curve: the Risch equation split in two

`F = C(w, y)`, `y² = p(w)` (`p` squarefree, not constant), a primitive `θ` with
`θ′ = r_e/s_e ∈ C(w)` (proper, `s_e` squarefree: not a derivative in `C(w)`), and a hyperexponential
`τ` with `τ′ = η τ`, `η = G_n/G_d ∈ C(w)` carrying the monomial certificate
`hyperexpMonomialCheck` (no `y′ = m η y` in `C(w)`, `m ≠ 0`). Typically `θ = asin(x/3)` read on the
line `w` of its conic, `τ = e^θ`, and `y` the second radical `√(4 − x²)`.

For `f = (∑ₖ (c₀ₖ + c₁ₖ y) τᵏ)/τⁿ` (`c₀ₖ, c₁ₖ ∈ C(w)`) with an elementary integral:

* `τ` is transcendental over `F` (`m η` is not a logarithmic derivative in `F`: the even part
  and the norm of the odd part, `hom_zero`);
* `θ` is transcendental over `F(τ)` (a derivative in `F(τ)` of `θ′` would give one in `F`
  (`liouville_step_exponential`), whose even part is refuted by `even_cert`);
* Liouville's theorem at `θ` over `F(τ)` (`liouville_step_primitive`), then at `τ` over `F`
  (`rde_step_exponential_laurent`): for `j ≠ n` the Risch equation `b′ + (j − n) η b = c_j` has a
  solution `b ∈ F`;
* its even and odd parts in `y` (`σ : y ↦ −y` commutes with the derivation):
  `b₀′ + k η b₀ = c₀ⱼ` and `b₁′ + (p′/(2p) + k η) b₁ = c₁ⱼ`, `k = j − n`, both in `C(w)`,
  refuted by the verified rational solver (`rdeRationalW_complete`, through `rde_none`).

`ex_not_elem` is the theorem.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni.EXC

open CPoly

universe u

/-! ### Two facts in `C(w)` -/

section Rat

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc] [Differential L]
  [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

/-- `C(w)` is closed under the derivation. -/
lemma deriv_mem_adj (w : L) (hw : w′ = 1) (d : L) (hd : d ∈ Cc⟮w⟯) : d′ ∈ Cc⟮w⟯ := by
  have hw1 : w′ = aeval w (1 : Cc[X]) := by rw [hw, map_one]
  let _ : Differential Cc⟮w⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple w 1 hw1)
  exact ((⟨d, hd⟩ : Cc⟮w⟯)′).2

/-- **The homogeneous equation** `b′ = c η b` (`c ≠ 0`) has only `0` in `C(w)`, given the monomial
certificate of `η`. -/
theorem hom_zero (hC : ∀ c : Cc, c′ = 0) (w : L) (hw : w′ = 1) (Gn Gd μ : CPoly ℚ)
    (hGn0 : toPoly Gn ≠ 0) (hGd0 : toPoly Gd ≠ 0) (hcop : IsCoprime (toPoly Gn) (toPoly Gd))
    (hcert : hyperexpMonomialCheck Gn Gd μ = true) (c : ℤ) (hc : c ≠ 0) (b : L)
    (hb : b ∈ Cc⟮w⟯) (h : b′ = (c : L) * (aeval w (toPoly Gn) / aeval w (toPoly Gd)) * b) :
    b = 0 := by
  classical
  have htr : Transcendental Cc w :=
    transcendental_of_deriv_ne_zero hC (by rw [hw]; exact one_ne_zero)
  have hw1 : w′ = aeval w (1 : Cc[X]) := by rw [hw, map_one]
  let _ := algebraAdjoinSimple (F := Cc) w
  let _ : Differential Cc[X] := polynomialOfDeriv (1 : Cc[X])
  let _ : Differential Cc⟮w⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple w 1 hw1)
  have hFR : IsFractionRing Cc[X] Cc⟮w⟯ := isFractionRing_adjoin_simple w htr
  have hDA : DifferentialAlgebra Cc[X] Cc⟮w⟯ := differentialAlgebra_adjoin_simple w 1 hw1
  have hD : ∀ P : Cc[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hC P
  have hval : ∀ P : ℚ[X], ((algebraMap Cc[X] Cc⟮w⟯ (P.map (algebraMap ℚ Cc)) : Cc⟮w⟯) : L) =
      aeval w P := fun P ↦ by rw [algebraMap_adjoinSimple, aeval_map_algebraMap]
  have hz := hyperexpW_homogeneous (K := Cc⟮w⟯) (algebraMap ℚ Cc) hD hGn0 hGd0 hcop hcert c hc
    ⟨b, hb⟩ (Subtype.ext ?_)
  · exact congrArg Subtype.val hz
  change b′ = _
  rw [h]
  simp only [IntermediateField.coe_mul, IntermediateField.coe_div, hval]
  rw [algebraMap_adjoinSimple, aeval_C, map_intCast]

/-- **No solution in `C(w)`** of `b′ + (G_n/G_d) b = A/D` when the verified rational solver says so
(`rdeRationalW_complete`). -/
theorem rde_none (hC : ∀ c : Cc, c′ = 0) (w : L) (hw : w′ = 1) (Gn Gd A D μ : CPoly ℚ)
    (hD0 : toPoly D ≠ 0) (hGn0 : toPoly Gn ≠ 0) (hGd0 : toPoly Gd ≠ 0)
    (hcop : IsCoprime (toPoly Gn) (toPoly Gd)) (hμ0 : toPoly μ ≠ 0)
    (hμ : ∃ q : ℚ[X], (toPoly μ).comp (toPoly (residuePolyW Gn Gd)) = toPoly (simplePart Gd) * q)
    (hhom : ∀ b ∈ Cc⟮w⟯, b′ + aeval w (toPoly Gn) / aeval w (toPoly Gd) * b = 0 → b = 0)
    (hnone : rdeRationalW μ Gn Gd A D = none) (b : L) (hb : b ∈ Cc⟮w⟯) :
    b′ + aeval w (toPoly Gn) / aeval w (toPoly Gd) * b ≠ aeval w (toPoly A) / aeval w (toPoly D) := by
  classical
  have htr : Transcendental Cc w :=
    transcendental_of_deriv_ne_zero hC (by rw [hw]; exact one_ne_zero)
  have hw1 : w′ = aeval w (1 : Cc[X]) := by rw [hw, map_one]
  let _ := algebraAdjoinSimple (F := Cc) w
  let _ : Differential Cc[X] := polynomialOfDeriv (1 : Cc[X])
  let _ : Differential Cc⟮w⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple w 1 hw1)
  have hFR : IsFractionRing Cc[X] Cc⟮w⟯ := isFractionRing_adjoin_simple w htr
  have hDA : DifferentialAlgebra Cc[X] Cc⟮w⟯ := differentialAlgebra_adjoin_simple w 1 hw1
  have hD : ∀ P : Cc[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hC P
  have hval : ∀ P : ℚ[X], ((algebraMap Cc[X] Cc⟮w⟯ (P.map (algebraMap ℚ Cc)) : Cc⟮w⟯) : L) =
      aeval w P := fun P ↦ by rw [algebraMap_adjoinSimple, aeval_map_algebraMap]
  intro heq
  refine rdeRationalW_complete (K := Cc⟮w⟯) (algebraMap ℚ Cc) hD hD0 hGn0 hGd0 hcop hμ0 hμ ?_
    hnone ⟨b, hb⟩ (Subtype.ext ?_)
  · intro z hz
    have hz' := congrArg Subtype.val hz
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div,
      hval, IntermediateField.coe_zero] at hz'
    exact Subtype.ext (hhom (z : L) z.2 hz')
  · simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div,
      hval]
    exact heq


/-- **The even part**: `b′ + k η b = A/D` has no solution in `C(w)`. -/
theorem even_none (hC : ∀ c : Cc, c′ = 0) (w : L) (hw : w′ = 1) (Gn Gd μ A D : CPoly ℚ)
    (hGn0 : toPoly Gn ≠ 0) (hGd0 : toPoly Gd ≠ 0) (hcop : IsCoprime (toPoly Gn) (toPoly Gd))
    (hcert : hyperexpMonomialCheck Gn Gd μ = true) (kz : ℤ) (hkz : kz ≠ 0) (hD0 : toPoly D ≠ 0)
    (hnone : rdeRationalW (scaleMu ((kz : ℤ) : ℚ) μ) (smul ((kz : ℤ) : ℚ) Gn) Gd A D = none)
    (b : L) (hb : b ∈ Cc⟮w⟯) :
    b′ + (kz : L) * (aeval w (toPoly Gn) / aeval w (toPoly Gd)) * b ≠
      aeval w (toPoly A) / aeval w (toPoly D) := by
  have hkq0 : ((kz : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hkz
  have hu : IsUnit (C ((kz : ℤ) : ℚ) : ℚ[X]) := isUnit_C.mpr hkq0.isUnit
  obtain ⟨hμ0, hμq⟩ := muCheck_spec (hyperexpMonomialCheck_mu hcert)
  have hdv := dvd_scaleMu_comp hμq (residuePolyW_smul Gn Gd hGd0 ((kz : ℤ) : ℚ))
  intro heq
  refine rde_none hC w hw (smul ((kz : ℤ) : ℚ) Gn) Gd A D (scaleMu ((kz : ℤ) : ℚ) μ) hD0
    (by rw [toPoly_smul]; exact mul_ne_zero (C_ne_zero.mpr hkq0) hGn0) hGd0
    (by rw [toPoly_smul]; exact (isCoprime_mul_unit_left_left hu _ _).mpr hcop)
    (scaleMu_ne_zero hkq0 hμ0) hdv (fun c hc hc0 ↦ ?_) hnone b hb ?_
  · refine hom_zero hC w hw Gn Gd μ hGn0 hGd0 hcop hcert (-kz) (neg_ne_zero.mpr hkz) c hc ?_
    rw [toPoly_smul, map_mul, aeval_C] at hc0
    simp only [eq_ratCast, Rat.cast_intCast] at hc0
    push_cast
    linear_combination hc0
  · rw [toPoly_smul, map_mul, aeval_C, ← heq]
    simp only [eq_ratCast, Rat.cast_intCast]
    ring

/-- **The odd part**: `b′ + (p′/(2p) + k η) b = A/D` has no solution in `C(w)`. -/
theorem odd_none (hC : ∀ c : Cc, c′ = 0) (w : L) (hw : w′ = 1) (p : CPoly ℚ)
    (hP0 : aeval w (toPoly p) ≠ 0) (Gn Gd : CPoly ℚ) (hGd0 : aeval w (toPoly Gd) ≠ 0) (kz : ℤ)
    (Hn Hd ν A D : CPoly ℚ) (hD0 : toPoly D ≠ 0)
    (hHid : toPoly Hn * (C 2 * toPoly p * toPoly Gd) = toPoly Hd * (derivative (toPoly p) *
      toPoly Gd + C (2 * ((kz : ℤ) : ℚ)) * toPoly p * toPoly Gn))
    (hHn0 : toPoly Hn ≠ 0) (hHd0 : toPoly Hd ≠ 0) (hHcop : IsCoprime (toPoly Hn) (toPoly Hd))
    (hHcert : hyperexpMonomialCheck Hn Hd ν = true) (hnone : rdeRationalW ν Hn Hd A D = none)
    (b : L) (hb : b ∈ Cc⟮w⟯) :
    b′ + (aeval w (derivative (toPoly p)) / (2 * aeval w (toPoly p)) +
      (kz : L) * (aeval w (toPoly Gn) / aeval w (toPoly Gd))) * b ≠
      aeval w (toPoly A) / aeval w (toPoly D) := by
  have htr : Transcendental Cc w :=
    transcendental_of_deriv_ne_zero hC (by rw [hw]; exact one_ne_zero)
  have hnz : ∀ r : ℚ[X], r ≠ 0 → aeval w r ≠ 0 := fun r hr h0 ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hr
      (transcendental_iff_injective.mp htr (by rw [aeval_map_algebraMap, h0, map_zero]))
  obtain ⟨hν0, hνq⟩ := muCheck_spec (hyperexpMonomialCheck_mu hHcert)
  have hHd0K := hnz _ hHd0
  have hHval : aeval w (toPoly Hn) / aeval w (toPoly Hd) =
      aeval w (derivative (toPoly p)) / (2 * aeval w (toPoly p)) +
        (kz : L) * (aeval w (toPoly Gn) / aeval w (toPoly Gd)) := by
    have h1 := congrArg (aeval w) hHid
    simp only [map_mul, map_add, aeval_C, eq_ratCast] at h1
    rw [div_eq_iff hHd0K]
    field_simp
    push_cast at h1
    linear_combination h1
  intro heq
  refine rde_none hC w hw Hn Hd A D ν hD0 hHn0 hHd0 hHcop hν0 hνq (fun c hc hc0 ↦ ?_) hnone b hb
    (by rw [hHval]; exact heq)
  refine hom_zero hC w hw Hn Hd ν hHn0 hHd0 hHcop hHcert (-1) (by norm_num) c hc ?_
  push_cast
  linear_combination hc0

end Rat

/-! ### The theorem -/

section MainThm

open Curves Curves.MT Curves.MT.Front Sup Biquad

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]

/-- Every element of `F = C(w, y)` is `d₀ + d₁ y`, `d₀, d₁ ∈ C(w)`. -/
lemma decomp (T : MTower Fc ks Cc L) (p : CPoly ℚ) (hsqc : squarefreeCheck p = true)
    (hlen : 1 < (trim p).length) (hy : T.S.y ^ 2 = aeval T.S.x (toPoly p)) (d : L)
    (hd : d ∈ T.F 0) : ∃ d0 d1 : L, d0 ∈ Cc⟮T.S.x⟯ ∧ d1 ∈ Cc⟮T.S.x⟯ ∧ d = d0 + d1 * T.S.y := by
  classical
  set x := T.S.x with hxdef
  set y := T.S.y with hydef
  have hxm : x ∈ Cc⟮x⟯ := mem_adjoin_simple_self Cc x
  have hPm : aeval x (toPoly p) ∈ Cc⟮x⟯ := P_mem (Kc := Cc) Cc⟮x⟯ x hxm p
  set Pf : Cc⟮x⟯ := ⟨aeval x (toPoly p), hPm⟩ with hPf
  have hy' : y ^ 2 = algebraMap Cc⟮x⟯ L Pf := hy
  have hny : y ∉ Set.range (algebraMap Cc⟮x⟯ L) := by
    rintro ⟨u, hu⟩
    refine no_sqrt T.hC x T.hx p hsqc hlen (u : L) u.2 ?_
    change (algebraMap Cc⟮x⟯ L u) ^ 2 = aeval x (toPoly p)
    rw [hu, hy]
  have hcl : d ∈ Subfield.closure (Set.range (algebraMap Cc⟮x⟯ L) ∪ {y}) := by
    have h1 : d ∈ (Cc⟮x⟯⟮y⟯ : IntermediateField Cc⟮x⟯ L) := hd
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at h1
    exact h1
  obtain ⟨u, v, huv⟩ := quad_decomp_mem y hy' hny hcl
  exact ⟨u, v, u.2, v.2, huv⟩

end MainThm

section Uniq

open Curves Curves.MT Curves.MT.Front Sup Biquad

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The decomposition `d₀ + d₁ y` is unique. -/
lemma uniq (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1) (p : CPoly ℚ)
    (hsqc : squarefreeCheck p = true) (hlen : 1 < (trim p).length)
    (hy : y ^ 2 = aeval x (toPoly p)) {a0 a1 b0 b1 : E} (ha0 : a0 ∈ Kc⟮x⟯) (ha1 : a1 ∈ Kc⟮x⟯)
    (hb0 : b0 ∈ Kc⟮x⟯) (hb1 : b1 ∈ Kc⟮x⟯) (h : a0 + a1 * y = b0 + b1 * y) :
    a0 = b0 ∧ a1 = b1 := by
  by_cases h1 : a1 = b1
  · subst h1
    exact ⟨add_right_cancel h, rfl⟩
  · exfalso
    have hne : a1 - b1 ≠ 0 := sub_ne_zero.mpr h1
    refine no_sqrt hC x hx p hsqc hlen ((b0 - a0) / (a1 - b1))
      (div_mem (sub_mem hb0 ha0) (sub_mem ha1 hb1)) ?_
    have hyv : y = (b0 - a0) / (a1 - b1) := by
      rw [eq_div_iff hne]
      linear_combination h
    rw [← hyv]
    exact hy

/-- `(d₀ + d₁ y)′ = d₀′ + (d₁′ + d₁ p′/(2p)) y`. -/
lemma deriv_split (x y : E) (hx : x′ = 1) (p : CPoly ℚ) (hy : y ^ 2 = aeval x (toPoly p))
    (hy0 : y ≠ 0) (d0 d1 : E) :
    (d0 + d1 * y)′ = d0′ + (d1′ + d1 * (aeval x (derivative (toPoly p)) /
      (2 * aeval x (toPoly p)))) * y := by
  have hP0 : aeval x (toPoly p) ≠ 0 := by rw [← hy]; exact pow_ne_zero 2 hy0
  have h1 : (y ^ 2)′ = (aeval x (toPoly p))′ := by rw [hy]
  rw [Derivation.leibniz_pow, deriv_aeval_rat x hx] at h1
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h1
  have h2 : y′ * (2 * aeval x (toPoly p)) = aeval x (derivative (toPoly p)) * y := by
    rw [← hy]; linear_combination y * h1
  have hyd : y′ = aeval x (derivative (toPoly p)) / (2 * aeval x (toPoly p)) * y := by
    field_simp
    linear_combination h2
  rw [Derivation.map_add, Derivation.leibniz, hyd, smul_eq_mul, smul_eq_mul]
  ring

end Uniq

section MainThm2

open Curves Curves.MT Curves.MT.Front Sup Biquad

set_option maxHeartbeats 600000 in
/-- **An exponential of a primitive over the curve `y² = p(w)`: not elementary when one Risch
equation fails.** `θ′ = r_e/s_e`, `τ′ = (G_n/G_d) τ` with the monomial certificate; the integrand
`(∑ₖ (c₀ₖ + c₁ₖ y) τᵏ)/τⁿ`; for `j₀ ≠ n` the even part `b₀′ + k η b₀ = c₀ⱼ₀` or the odd part
`b₁′ + (H_n/H_d) b₁ = c₁ⱼ₀` (`H_n/H_d = p′/(2p) + k η`, `k = j₀ − n`) has no solution in `C(w)`
by `rdeRationalW`. -/
theorem ex_not_elem {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (w y θ τ : E) (hw : w′ = 1) (p : CPoly ℚ)
    (hsqc : squarefreeCheck p = true) (hlen : 1 < (trim p).length)
    (hy : y ^ 2 = aeval w (toPoly p))
    (re se : ℚ[X]) (hθ : θ′ = aeval w re / aeval w se) (hse : Squarefree se)
    (hdeg : re.degree < se.degree) (hre : re ≠ 0)
    (Gn Gd μ : CPoly ℚ) (hτ0 : τ ≠ 0)
    (hτ : τ′ = aeval w (toPoly Gn) / aeval w (toPoly Gd) * τ)
    (hGn0 : toPoly Gn ≠ 0) (hGd0 : toPoly Gd ≠ 0) (hcop : IsCoprime (toPoly Gn) (toPoly Gd))
    (hcert : hyperexpMonomialCheck Gn Gd μ = true)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({w, y, θ, τ} : Set E))
    (S : Finset ℕ) (c0 c1 : ℕ → E)
    (hc : ∀ k ∈ S, c0 k ∈ adjoin Kc ({w} : Set E) ∧ c1 k ∈ adjoin Kc ({w} : Set E))
    (n j0 : ℕ) (hj0 : j0 ∈ S) (hj0n : j0 ≠ n)
    (hrde : (∃ A D : CPoly ℚ, c0 j0 = aeval w (toPoly A) / aeval w (toPoly D) ∧ toPoly D ≠ 0 ∧
        rdeRationalW (scaleMu ((((j0 : ℤ) - n : ℤ)) : ℚ) μ)
          (smul ((((j0 : ℤ) - n : ℤ)) : ℚ) Gn) Gd A D = none) ∨
      (∃ A D Hn Hd ν : CPoly ℚ, c1 j0 = aeval w (toPoly A) / aeval w (toPoly D) ∧
        toPoly D ≠ 0 ∧
        toPoly Hn * (C 2 * toPoly p * toPoly Gd) = toPoly Hd * (derivative (toPoly p) * toPoly Gd +
          C (2 * ((((j0 : ℤ) - n : ℤ)) : ℚ)) * toPoly p * toPoly Gn) ∧
        toPoly Hn ≠ 0 ∧ toPoly Hd ≠ 0 ∧ IsCoprime (toPoly Hn) (toPoly Hd) ∧
        hyperexpMonomialCheck Hn Hd ν = true ∧ rdeRationalW ν Hn Hd A D = none)) :
    ¬HasElementaryIntegral ((∑ k ∈ S, (c0 k + c1 k * y) * τ ^ k) / τ ^ n) := by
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
  have htrw : Transcendental Cc wK :=
    transcendental_of_deriv_ne_zero hCc0 (by rw [hwK']; exact one_ne_zero)
  have hnz : ∀ r : ℚ[X], r ≠ 0 → aeval wK r ≠ 0 := fun r hr h0 ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hr
      (transcendental_iff_injective.mp htrw (by rw [haevC, h0, map_zero]))
  have hP0 : aeval wK (toPoly p) ≠ 0 := hnz _ hsq.ne_zero
  have hyK0 : yK ≠ 0 := fun h0 ↦ hP0 (by rw [← hyK2, h0]; ring)
  -- the splitting of `F`
  have hyT : T.S.y ^ 2 = aeval T.S.x (toPoly p) := by rw [hSx, hSy]; exact hyK2
  have hdec : ∀ d ∈ F, ∃ d0 d1 : K, d0 ∈ Cc⟮wK⟯ ∧ d1 ∈ Cc⟮wK⟯ ∧ d = d0 + d1 * yK := by
    intro d hd
    have h' := decomp T p hsqc hlen hyT d hd
    rw [hSx, hSy] at h'
    exact h'
  have huniq : ∀ {a0 a1 b0 b1 : K}, a0 ∈ Cc⟮wK⟯ → a1 ∈ Cc⟮wK⟯ → b0 ∈ Cc⟮wK⟯ → b1 ∈ Cc⟮wK⟯ →
      a0 + a1 * yK = b0 + b1 * yK → a0 = b0 ∧ a1 = b1 := fun ha0 ha1 hb0 hb1 h ↦
    uniq hCc0 wK yK hwK' p hsqc hlen hyK2 ha0 ha1 hb0 hb1 h
  have hder : ∀ d0 d1 : K, (d0 + d1 * yK)′ = d0′ + (d1′ + d1 * (aeval wK (derivative (toPoly p)) /
      (2 * aeval wK (toPoly p)))) * yK := fun d0 d1 ↦ deriv_split wK yK hwK' p hyK2 hyK0 d0 d1
  have hdm : ∀ d ∈ Cc⟮wK⟯, d′ ∈ Cc⟮wK⟯ := fun d hd ↦ deriv_mem_adj wK hwK' d hd
  set Pq : K := aeval wK (derivative (toPoly p)) / (2 * aeval wK (toPoly p)) with hPq
  have hPqm : Pq ∈ Cc⟮wK⟯ := div_mem (hpolK _) (mul_mem (by
    have := (Cc⟮wK⟯).algebraMap_mem (2 : Cc)
    simpa using this) (hpolK _))
  -- `θ` and `τ`
  set ηθ : K := aeval wK re / aeval wK se with hηθ
  set ηT : K := aeval wK (toPoly Gn) / aeval wK (toPoly Gd) with hηT
  have hηθm : ηθ ∈ Cc⟮wK⟯ := div_mem (hpolK re) (hpolK se)
  have hηTm : ηT ∈ Cc⟮wK⟯ := div_mem (hpolK _) (hpolK _)
  set θK := ψ θ with hθKdef
  set τK := ψ τ with hτKdef
  have hθK : θK′ = ηθ := by rw [hθKdef, hψd, hθ, map_div₀, haevK, haevK]
  have hτK : τK′ = ηT * τK := by rw [hτKdef, hψd, hτ, map_mul, map_div₀, haevK, haevK]
  have hτK0 : τK ≠ 0 := (map_ne_zero ψ).mpr hτ0
  set ηθF : F := ⟨ηθ, hwF _ hηθm⟩
  set ηTF : F := ⟨ηT, hwF _ hηTm⟩
  have hcK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z hz ↦
    ⟨algebraMap Cc F ⟨z, hz⟩, rfl⟩
  have hcC : ∀ z : F, z′ = 0 → ∃ c : Cc, (z : K) = algebraMap Cc K c := fun z hz ↦
    ⟨⟨(z : K), congrArg Subtype.val hz⟩, rfl⟩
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
    have hb00 : b0 = 0 := hom_zero hCc0 wK hwK' Gn Gd μ hGn0 hGd0 hcop hcert (m : ℤ)
      (by exact_mod_cast hm) b0 hb0 (by rw [h0]; push_cast; ring)
    -- the norm of the odd part
    have hz : b1 ^ 2 * aeval wK (toPoly p) = 0 := by
      refine hom_zero hCc0 wK hwK' Gn Gd μ hGn0 hGd0 hcop hcert (2 * m : ℤ)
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
  -- `F(τ)`
  have hwτ : τK′ = aeval τK (C ηTF * X) := by rw [map_mul, aeval_C, aeval_X, hτF]
  let _ := algebraAdjoinSimple (F := F) τK
  let _ : Differential F⟮τK⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple τK _ hwτ)
  have hDA2E : DifferentialAlgebra F⟮τK⟯ K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple τK _ hwτ)
  have hchar2 : CharZero F⟮τK⟯ :=
    charZero_of_injective_algebraMap (algebraMap F F⟮τK⟯).injective
  have hconstτ : ∀ z ∈ F⟮τK⟯, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z _ hz ↦ hcK z hz
  -- (2) `θ` is transcendental over `F(τ)`
  have hθ2 : θK′ = algebraMap F⟮τK⟯ K (algebraMap F F⟮τK⟯ ηθF) := hθK
  have htrθ : Transcendental F⟮τK⟯ θK := by
    refine transcendental_primitive (algebraMap F F⟮τK⟯ ηθF) hθ2 fun b hb ↦ ?_
    have hbK : (b : K)′ = ηθ := congrArg Subtype.val hb
    obtain ⟨_e, _m, d, -, hrel⟩ := liouville_step_exponential (F := F) τK htrτ ηTF hτF hconstτ
      (∅ : Finset Empty) (fun _ ↦ 0) (fun _ ↦ 1) (by simp) (b : K) b.2 ηθF (by
        rw [Finset.sum_empty, zero_add, hbK]; rfl)
    simp only [Finset.sum_empty, zero_add, zero_mul] at hrel
    have hrelK : ηθ = (d : K)′ := congrArg Subtype.val hrel
    obtain ⟨d0, d1, hd0, hd1, hde⟩ := hdec d d.2
    rw [hde, hder] at hrelK
    have hsplit := huniq hηθm (zero_mem _) (hdm _ hd0)
      (add_mem (hdm _ hd1) (mul_mem hd1 hPqm)) (by rw [zero_mul, add_zero]; exact hrelK)
    refine TPC.even_cert hCc0 wK hwK' 0 (re.map (algebraMap ℚ Cc)) (se.map (algebraMap ℚ Cc))
      (re.map (algebraMap ℚ Cc)) (TPC.map_sq hse) (by rw [degree_map, degree_map]; exact hdeg)
      (by rw [degree_map, degree_map]; exact hdeg) 0 (by
        rw [map_zero, zero_mul]
        exact (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hre) d0 hd0 ?_
    rw [haevC, haevC, derivative_zero, map_zero, zero_add, map_zero, zero_mul, add_zero]
    exact hsplit.1
  -- (3) the Liouville form in `F(τ)(θ)`
  set B : IntermediateField F⟮τK⟯ K := (F⟮τK⟯)⟮θK⟯ with hB
  have hτB : τK ∈ B := B.algebraMap_mem ⟨τK, mem_adjoin_simple_self F τK⟩
  have hθB : θK ∈ B := mem_adjoin_simple_self _ θK
  have hFB : ∀ z ∈ F, z ∈ B := fun z hz ↦
    B.algebraMap_mem (algebraMap F F⟮τK⟯ ⟨z, hz⟩)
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
    have : adjoin Kc ({w, y, θ, τ} : Set E) ≤ M1 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl | rfl)
      · exact hFB _ hx0
      · exact hFB _ hy0
      · exact hθB
      · exact hτB)
    exact this (hgen z)
  have hcf : ∀ z ∈ constField E K, z ∈ B := by
    let N : IntermediateField E K := { B.toSubfield with algebraMap_mem' := hEB }
    have : constField E K ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBc z hz
    exact fun z hz ↦ this hz
  -- the constants of the form, from `F`
  have hex : ∀ i, ∃ f : F, i ∈ sI → algebraMap F K f = cc i := fun i ↦ by
    by_cases hi : i ∈ sI
    · obtain ⟨f, hf⟩ := hcK (cc i) (hd i hi).1
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose cf hcf' using hex
  -- the coefficients and the integrand in `F(τ)`
  have hcm : ∀ k ∈ S, ψ (c0 k + c1 k * y) ∈ F := fun k hk ↦ by
    rw [map_add, map_mul]
    exact add_mem (hwF _ (hRat _ (hc k hk).1)) (mul_mem (hwF _ (hRat _ (hc k hk).2)) hy0)
  let cF : ℕ → F := fun k ↦ if hk : k ∈ S then ⟨ψ (c0 k + c1 k * y), hcm k hk⟩ else 0
  have hcFv : ∀ k ∈ S, algebraMap F K (cF k) = ψ (c0 k + c1 k * y) := fun k hk ↦ by
    simp only [cF, dif_pos hk]
    rfl
  have hτm : τK ∈ F⟮τK⟯ := mem_adjoin_simple_self F τK
  have hfm : ψ ((∑ k ∈ S, (c0 k + c1 k * y) * τ ^ k) / τ ^ n) ∈ F⟮τK⟯ := by
    rw [map_div₀, map_sum, map_pow]
    refine div_mem (sum_mem fun k hk ↦ ?_) (pow_mem hτm n)
    rw [map_mul, map_pow, ← hcFv k hk]
    exact mul_mem ((F⟮τK⟯).algebraMap_mem _) (pow_mem hτm k)
  -- (4) Liouville at `θ` over `F(τ)`
  set αF : F⟮τK⟯ := ⟨_, hfm⟩ with hαF
  have hconstθ : ∀ z ∈ (F⟮τK⟯)⟮θK⟯, z′ = 0 → z ∈ Set.range (algebraMap F⟮τK⟯ K) :=
    fun z _ hz ↦ by
      obtain ⟨f, rfl⟩ := hcK z hz
      exact ⟨algebraMap F F⟮τK⟯ f, (IsScalarTower.algebraMap_apply F F⟮τK⟯ K f).symm⟩
  have hαeq : algebraMap F⟮τK⟯ K αF = ∑ i ∈ sI, algebraMap F⟮τK⟯ K (algebraMap F F⟮τK⟯ (cf i)) *
      logDeriv (u i) + v′ := by
    change ψ _ = _
    rw [heq]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hcf' i hi, IsScalarTower.algebraMap_apply F F⟮τK⟯ K]
  obtain ⟨e, c₀, dd, he, hc₀, hrel⟩ := liouville_step_primitive (F := F⟮τK⟯) θK htrθ
    (algebraMap F F⟮τK⟯ ηθF) hθ2 hconstθ sI (fun i ↦ algebraMap F F⟮τK⟯ (cf i)) u
    (fun i hi ↦ ⟨hcf _ (hd i hi).2.1, (hd i hi).2.2⟩) v (hcf _ hv) αF hαeq
  have hc₀K : ((c₀ : F⟮τK⟯) : K)′ = 0 := congrArg Subtype.val hc₀
  obtain ⟨f0, hf0⟩ := hcK _ hc₀K
  have hrelK := congrArg (fun z : F⟮τK⟯ ↦ (z : K)) hrel
  simp only [IntermediateField.coe_add, IntermediateField.coe_mul,
    AddSubmonoidClass.coe_finsetSum] at hrelK
  -- (5) Liouville at `τ` over `F`
  let Ap : F[X] := ∑ k ∈ S, C (cF k) * X ^ k - C (f0 * ηθF) * X ^ n
  have hAp : aeval τK Ap / τK ^ n = ∑ i ∈ sI, algebraMap F K (cf i) * logDeriv ((e i : K)) +
      (dd : K)′ := by
    have h1 : aeval τK Ap / τK ^ n = ψ ((∑ k ∈ S, (c0 k + c1 k * y) * τ ^ k) / τ ^ n) -
        algebraMap F K f0 * ηθ := by
      simp only [Ap, map_sub, map_sum, map_mul, map_pow, aeval_C, aeval_X]
      rw [sub_div, mul_div_assoc, div_self (pow_ne_zero n hτK0), mul_one, map_div₀, map_sum,
        map_pow]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hcFv k hk, map_mul, map_pow]
    rw [h1, hf0]
    have h2 : (αF : K) = ψ ((∑ k ∈ S, (c0 k + c1 k * y) * τ ^ k) / τ ^ n) := rfl
    rw [← h2, hrelK]
    have h3 : ∀ i ∈ sI, (((algebraMap F F⟮τK⟯ (cf i) : F⟮τK⟯)) : K) *
        ((logDeriv (e i) : F⟮τK⟯) : K) = algebraMap F K (cf i) * logDeriv ((e i : K)) :=
      fun i _ ↦ by
        simp only [logDeriv, IntermediateField.coe_div]
        rfl
    rw [Finset.sum_congr rfl h3]
    have h4 : ((dd′ : F⟮τK⟯) : K) = (dd : K)′ := rfl
    rw [h4]
    have h5 : (((algebraMap F F⟮τK⟯ ηθF : F⟮τK⟯)) : K) = ηθ := rfl
    rw [h5]
    ring
  obtain ⟨yF, hyF⟩ := (rde_step_exponential_laurent (F := F) τK htrτ ηTF hτF hconstτ sI cf
    (fun i ↦ (e i : K)) (fun i hi ↦ ⟨(e i).2, fun h0 ↦ he i hi (Subtype.ext h0)⟩) (dd : K) dd.2
    Ap n hAp).1 j0 hj0n
  have hcoeff : Ap.coeff j0 = cF j0 := by
    simp only [Ap, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [if_neg hj0n, mul_zero, sub_zero, Finset.sum_eq_single j0]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · intro h'
      exact absurd hj0 h'
  rw [hcoeff] at hyF
  -- (6) the even and the odd part
  obtain ⟨kz, hkz⟩ : ∃ kz : ℤ, kz = (j0 : ℤ) - n := ⟨_, rfl⟩
  rw [← hkz] at hrde
  have hyFK : (yF : K)′ + (kz : K) * ηT * yF = ψ (c0 j0) + ψ (c1 j0) * yK := by
    have h1 := congrArg Subtype.val hyF
    have hc' : ((cF j0 : F) : K) = ψ (c0 j0) + ψ (c1 j0) * yK := by
      rw [← map_mul, ← map_add]; exact hcFv j0 hj0
    rw [← hc', ← h1, hkz]
    push_cast
    rfl
  obtain ⟨y0, y1, hy0m, hy1m, hye⟩ := hdec yF yF.2
  rw [hye, hder] at hyFK
  have hkm : (kz : K) ∈ Cc⟮wK⟯ := IntermediateField.intCast_mem _ kz
  obtain ⟨hev, hod⟩ := huniq (add_mem (hdm _ hy0m) (mul_mem (mul_mem hkm hηTm) hy0m))
    (add_mem (add_mem (hdm _ hy1m) (mul_mem hy1m hPqm)) (mul_mem (mul_mem hkm hηTm) hy1m))
    (hRat _ (hc j0 hj0).1) (hRat _ (hc j0 hj0).2) (by linear_combination hyFK)
  have hkz0 : kz ≠ 0 := by
    rw [hkz]
    exact sub_ne_zero.mpr (by exact_mod_cast hj0n)
  rcases hrde with ⟨A, D, hcA, hD0, hnone⟩ | ⟨A, D, Hn, Hd, ν, hcA, hD0, hHid, hHn0, hHd0, hHcop,
    hHcert, hnone⟩
  · -- the even part
    have e2 : ψ (c0 j0) = aeval wK (toPoly A) / aeval wK (toPoly D) := by
      rw [hcA, map_div₀, haevK, haevK]
    exact even_none hCc0 wK hwK' Gn Gd μ A D hGn0 hGd0 hcop hcert kz hkz0 hD0 hnone y0 hy0m
      (by rw [← e2, ← hev, hηT])
  · -- the odd part
    have e2 : ψ (c1 j0) = aeval wK (toPoly A) / aeval wK (toPoly D) := by
      rw [hcA, map_div₀, haevK, haevK]
    exact odd_none hCc0 wK hwK' p hP0 Gn Gd (hnz _ hGd0) kz Hn Hd ν A D hD0 hHid hHn0 hHd0 hHcop
      hHcert hnone y1 hy1m (by rw [← e2, ← hod]; simp only [hPq, hηT]; ring)

end MainThm2

end Uni.EXC
