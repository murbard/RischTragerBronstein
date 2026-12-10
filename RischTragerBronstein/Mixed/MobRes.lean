import RischTragerBronstein.Mixed.MobAbel

/-!
# Residues on `y² = p(x)` read off the expansion (a118)

For the quintic model of a sextic at a root (a118), the residues of the integrand at the
non-branch points are needed in three situations:

* **`res_struct0`**: at a point `(0, β)` where the integrand is `R(x) y` with `R` a rational
  function over a subfield `F₀` (`μ : F₀ →+* K`) over which `p` is defined: the residue is `β μ(s)`
  for some `s ∈ F₀`. (The branch is `β Z` with `Z² = p/p(0)` over `F₀`, `Z(0) = 1`, by uniqueness
  of the square root with a given constant term; the Laurent series of `R` at `0` has
  coefficients in `F₀`.)
* **`res_frac_reg`**: `∑ⱼ Nⱼ(x)/Hⱼ(x) · y` with every `Hⱼ(α) ≠ 0`: no residue at `(α, β)`.
* **`res_simple`**: `(c/(x − a) + N(x)/H(x)) y` with `H(a) ≠ 0`: residue `c β` at `(a, β)`.
-/

open Polynomial IntermediateField HahnSeries

namespace Differential

namespace SuperData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Field K] [CharZero K] [Algebra C K] [IsAlgClosed K]

variable (S : SuperData C L)

/-- Two square roots with the same nonzero constant term are equal. -/
lemma ps_sq_unique {Y₁ Y₂ : PowerSeries K} (h : Y₁ ^ 2 = Y₂ ^ 2)
    (hc : PowerSeries.constantCoeff Y₁ = PowerSeries.constantCoeff Y₂)
    (h0 : PowerSeries.constantCoeff Y₁ ≠ 0) : Y₁ = Y₂ := by
  have hm : (Y₁ - Y₂) * (Y₁ + Y₂) = 0 := by linear_combination h
  have hne : Y₁ + Y₂ ≠ 0 := by
    intro h1
    have := congrArg PowerSeries.constantCoeff h1
    rw [map_add, ← hc, map_zero, ← two_mul] at this
    exact h0 ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hne)

lemma cc_map {F₀ : Type*} [Field F₀] (μ : F₀ →+* K) (A : PowerSeries F₀) :
    PowerSeries.constantCoeff (PowerSeries.map μ A) = μ (PowerSeries.constantCoeff A) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `map` commutes with the inverse of a power series with a unit constant term. -/
lemma ps_map_inv {F₀ : Type*} [Field F₀] (μ : F₀ →+* K) (A : PowerSeries F₀)
    (hA : PowerSeries.constantCoeff A ≠ 0) :
    PowerSeries.map μ A⁻¹ = (PowerSeries.map μ A)⁻¹ := by
  have hA' : PowerSeries.constantCoeff (PowerSeries.map μ A) ≠ 0 := by
    rw [cc_map]; exact (map_ne_zero_iff _ μ.injective).mpr hA
  rw [PowerSeries.eq_inv_iff_mul_eq_one hA', ← map_mul, PowerSeries.inv_mul_cancel _ hA, map_one]

/-- **The residue at a point above `x = 0` of `N(x)/H(x) · y`, all over `F₀`, lies in `β F₀`.** -/
theorem res_struct0 (hn : S.n = 2) {F₀ : Type*} [Field F₀] [CharZero F₀] (ν : F₀ →+* C) (P₀ : F₀[X])
    (hP : S.p = P₀.map ν) (α β : K) (hα : α = 0) (hβ : β ≠ 0)
    (hβp : β ^ S.n = (S.p.map (algebraMap C K)).eval α) (N H : F₀[X]) (hH : H ≠ 0) :
    ∃ s : F₀, LaurentSeries.res (S.embXY α β hβ hβp
      (S.polyX (N.map ν) * (S.polyX (H.map ν))⁻¹ * AdjoinSimple.gen C⟮S.x⟯ S.y)) =
        β * algebraMap C K (ν s) := by
  classical
  subst hα
  set μ : F₀ →+* K := (algebraMap C K).comp ν with hμ
  have hmapK : ∀ Q : F₀[X], (Q.map ν).map (algebraMap C K) = Q.map μ := fun Q ↦ by
    rw [Polynomial.map_map]
  have hcoe0 : ∀ Q : F₀[X], PowerSeries.map μ (Q : PowerSeries F₀) =
      ((Q.map μ : K[X]) : PowerSeries K) :=
    fun Q ↦ by ext k; simp [Polynomial.coeff_coe, coeff_map]
  -- the branch: `β Z`, `Z² = P₀/P₀(0)` over `F₀`
  have hP0 : (S.p.map (algebraMap C K)).eval 0 = μ (P₀.eval 0) := by
    rw [hP, hmapK, eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero]
  have hc0 : P₀.eval 0 ≠ 0 := by
    intro h0
    rw [hP0, h0, map_zero] at hβp
    exact hβ (pow_eq_zero_iff (by rw [hn]; norm_num) |>.mp hβp)
  set s0 : PowerSeries F₀ := PowerSeries.C (P₀.eval 0)⁻¹ * (P₀ : PowerSeries F₀) with hs0
  have hs0c : PowerSeries.constantCoeff s0 = 1 ^ 2 := by
    rw [hs0, map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, coeff_zero_eq_eval_zero, inv_mul_cancel₀ hc0, one_pow]
  obtain ⟨Z, hZ2, hZc⟩ := LaurentSeries.exists_pow_eq 2 two_pos (by norm_num) s0 1 one_ne_zero hs0c
  have hY : branchY S.n S.hn (S.hnK K) S.p 0 β hβ hβp =
      PowerSeries.C β * PowerSeries.map μ Z := by
    have e2 : (2 : ℕ) = S.n := hn.symm
    apply ps_sq_unique
    · have h1 : branchY S.n S.hn (S.hnK K) S.p 0 β hβ hβp ^ 2 = pShift S.p 0 := by
        conv_lhs => rw [show (2 : ℕ) = S.n from hn.symm]
        exact branchY_pow S.n S.hn (S.hnK K) S.p 0 β hβ hβp
      rw [pShift] at h1
      rw [h1]
      have hL : ((S.p.map (algebraMap C K)).comp (X + Polynomial.C 0) : K[X]) = P₀.map μ := by
        rw [Polynomial.C_0, add_zero, comp_X, hP, hmapK]
      have hβsq : β ^ 2 = μ (P₀.eval 0) := by rw [← hP0, ← hβp, hn]
      rw [hL, mul_pow, ← map_pow (PowerSeries.map μ) Z 2, hZ2, hs0, map_mul, PowerSeries.map_C,
        ← mul_assoc, ← map_pow PowerSeries.C β 2, ← map_mul, hβsq, map_inv₀,
        mul_inv_cancel₀ ((map_ne_zero_iff _ μ.injective).mpr hc0), map_one, one_mul, hcoe0]
    · rw [branchY_const, map_mul, PowerSeries.constantCoeff_C, cc_map, hZc,
        map_one, mul_one]
    · rw [branchY_const]; exact hβ
  -- the denominator: `H = X^k H₁`, `H₁(0) ≠ 0`
  obtain ⟨H₁, hH₁, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd H hH 0
  set k := H.rootMultiplicity 0 with hk
  have hH₁0 : H₁.eval 0 ≠ 0 := by
    intro h0; apply hndvd; rw [Polynomial.dvd_iff_isRoot, IsRoot]; simpa using h0
  set A0 : PowerSeries F₀ := (N : PowerSeries F₀) * (H₁ : PowerSeries F₀)⁻¹ * Z with hA0
  have hH₁c : PowerSeries.constantCoeff (H₁ : PowerSeries F₀) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_eq_eval_zero]; exact hH₁0
  have hA0m : PowerSeries.map μ A0 = ((N.map μ : K[X]) : PowerSeries K) *
      ((H₁.map μ : K[X]) : PowerSeries K)⁻¹ * PowerSeries.map μ Z := by
    rw [hA0, map_mul, map_mul, ps_map_inv μ _ hH₁c, hcoe0, hcoe0]
  have hc' : PowerSeries.constantCoeff ((H₁.map μ : K[X]) : PowerSeries K) ≠ 0 := by
    rw [← hcoe0, cc_map]; exact (map_ne_zero_iff _ μ.injective).mpr hH₁c
  have hinv : (ofPowerSeries ℤ K ((H₁.map μ : K[X]) : PowerSeries K))⁻¹ =
      ofPowerSeries ℤ K (((H₁.map μ : K[X]) : PowerSeries K)⁻¹) := by
    rw [inv_eq_of_mul_eq_one_right]
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hc', map_one]
  have hsing : (single (k : ℤ) (1 : K))⁻¹ = single (-(k : ℤ)) 1 := by
    rw [inv_eq_of_mul_eq_one_right]; rw [single_mul_single]; simp
  have hHk : ((H.map ν).map (algebraMap C K)).comp (X + Polynomial.C 0) = X ^ k * H₁.map μ := by
    rw [Polynomial.C_0, add_zero, comp_X, hmapK, hH₁, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_zero, Polynomial.C_0, sub_zero]
  have hNk : ((N.map ν).map (algebraMap C K)).comp (X + Polynomial.C 0) = N.map μ := by
    rw [Polynomial.C_0, add_zero, comp_X, hmapK]
  -- the expansion
  have hemb : S.embXY 0 β hβ hβp
      (S.polyX (N.map ν) * (S.polyX (H.map ν))⁻¹ * AdjoinSimple.gen C⟮S.x⟯ S.y) =
      single (-(k : ℤ)) (1 : K) * ofPowerSeries ℤ K (PowerSeries.C β * PowerSeries.map μ A0) := by
    rw [map_mul, map_mul, map_inv₀, S.embXY_polyX, S.embXY_polyX, S.embXY_gen, hY, hHk, hNk,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, ofPowerSeries_X,
      single_pow, one_pow, mul_inv, hinv, hA0m]
    simp only [nsmul_eq_mul, mul_one]
    rw [hsing, map_mul, map_mul, map_mul, map_mul]
    ring
  refine ⟨if k = 0 then 0 else PowerSeries.coeff (k - 1) A0, ?_⟩
  rw [hemb]
  unfold LaurentSeries.res
  rw [coeff_single_mul, one_mul]
  have e := PowerSeries.coeff_coe (R := K) (PowerSeries.C β * PowerSeries.map μ A0)
    (-1 - -(k : ℤ))
  erw [e]
  by_cases hk0 : k = 0
  · rw [if_pos (by rw [hk0]; norm_num), if_pos hk0, map_zero, map_zero, mul_zero]
  · rw [if_neg (by omega), if_neg hk0, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
    have : (-1 - -(k : ℤ)).natAbs = k - 1 := by omega
    rw [this]
    rfl

/-- `P(x) y` as `elemW`. -/
lemma elemW_mono (hn : 2 ≤ S.n) (P : C[X]) :
    S.elemW (Polynomial.monomial 1 P) = S.polyX P * AdjoinSimple.gen C⟮S.x⟯ S.y := by
  unfold elemW
  rw [Finset.sum_eq_single 1 (fun i _ hi ↦ by
      rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]; simp [polyX])
    (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), Polynomial.coeff_monomial, if_pos rfl,
    pow_one]

/-- A term `N(x)/H(x) · y` with `H(α) ≠ 0` has order `≥ 0` at `(α, β)`. -/
lemma order_frac_nonneg (N H : C[X]) (α β : K) (hβ : β ≠ 0)
    (hβp : β ^ S.n = (S.p.map (algebraMap C K)).eval α)
    (hH : (H.map (algebraMap C K)).eval α ≠ 0) :
    0 ≤ (S.embXY α β hβ hβp
      (S.polyX N * (S.polyX H)⁻¹ * AdjoinSimple.gen C⟮S.x⟯ S.y)).order := by
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  have e : S.polyX N * (S.polyX H)⁻¹ * AdjoinSimple.gen C⟮S.x⟯ S.y =
      (S.polyX N * AdjoinSimple.gen C⟮S.x⟯ S.y) * (S.polyX H)⁻¹ := by ring
  rw [e]
  refine order_div_X_sub_ge (S.embXY α β hβ hβp) le_rfl _ _ ?_ ?_
  · rw [← S.ordAt_nb _ α β hβ hβp]
    by_cases hN : N = 0
    · rw [hN, show S.polyX 0 = 0 by simp [polyX], zero_mul, S.ordAt_nb _ α β hβ hβp, map_zero,
        HahnSeries.order_zero]
    have h1 := S.ordAt_polyX N hN α β hβp
    have h2 := S.ordAt_gen (K := K) α β hβp
    rw [S.ordAt_mul hβp (S.polyX_ne_zero hN) (by
      intro h0; apply S.y_ne_zero; have := congrArg Subtype.val h0; simpa using this), h1, h2]
    simp only [if_neg hβ, one_mul]
    positivity
  · rw [← S.ordAt_nb _ α β hβ hβp, S.ordAt_polyX H hH0 α β hβp, if_neg hβ, one_mul,
      rootMultiplicity_eq_zero (by simpa [IsRoot] using hH)]
    simp

/-- **No residue** where every denominator is nonzero. -/
theorem res_frac_reg {ι : Type*} (s : Finset ι) (N H : ι → C[X]) (α β : K) (hβ : β ≠ 0)
    (hβp : β ^ S.n = (S.p.map (algebraMap C K)).eval α)
    (hH : ∀ j ∈ s, ((H j).map (algebraMap C K)).eval α ≠ 0) :
    LaurentSeries.res (S.embXY α β hβ hβp
      (∑ j ∈ s, S.polyX (N j) * (S.polyX (H j))⁻¹ * AdjoinSimple.gen C⟮S.x⟯ S.y)) = 0 := by
  rw [map_sum, LaurentSeries.res_sum]
  exact Finset.sum_eq_zero fun j hj ↦
    res_zero_of_order _ (S.order_frac_nonneg (N j) (H j) α β hβ hβp (hH j hj))

/-- **A simple pole**: `c y/(x − a) + ∑ Nⱼ/Hⱼ y` with `Hⱼ(a) ≠ 0` has residue `c β` at `(a, β)`. -/
theorem res_simple (hn : 2 ≤ S.n) {ι : Type*} (s : Finset ι) (c a : C) (N H : ι → C[X]) (β : K)
    (hβ : β ≠ 0) (hβp : β ^ S.n = (S.p.map (algebraMap C K)).eval (algebraMap C K a))
    (hH : ∀ j ∈ s, ((H j).map (algebraMap C K)).eval (algebraMap C K a) ≠ 0) :
    LaurentSeries.res (S.embXY (algebraMap C K a) β hβ hβp
      (S.polyX (Polynomial.C c) * AdjoinSimple.gen C⟮S.x⟯ S.y *
          (S.polyX (X - Polynomial.C a))⁻¹ +
        ∑ j ∈ s, S.polyX (N j) * (S.polyX (H j))⁻¹ * AdjoinSimple.gen C⟮S.x⟯ S.y)) =
      algebraMap C K c * β := by
  rw [map_add, LaurentSeries.res_add, S.res_frac_reg s N H _ β hβ hβp hH, add_zero,
    ← S.elemW_mono hn, S.res_elemW_div _ (fun i hi ↦ by
      rw [Polynomial.coeff_monomial, if_neg (by omega)]) a β hβ hβp]
  simp [Sup.evalW, Polynomial.map_monomial]

end SuperData

end Differential
