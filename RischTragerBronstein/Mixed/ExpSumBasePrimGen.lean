import RischTragerBronstein.Mixed.UnifiedSumReal
import RischTragerBronstein.Mixed.UnifiedPairLog

/-!
# Sums of exponentials of polynomials over general rational primitives `C(x)(log P(x))` & `C(x)(atan u(x))`

Generalizes `ExpSumBaseLog.lean`, `UnifiedExpSumLog.lean`, `UnifiedPairLog.lean`, and
`UnifiedSumReal.lean` from affine logarithms `log(α x + β)` (`v′ = 1/(x − a)`) to **any** rational
primitive `v` (`v = log u` with `u ∈ ℚ(x)` of arbitrary degree `deg ≥ 1`, e.g. `log(x² + 1)`, or
`v = atan u` with non-constant `u ∈ ℚ(x)`, e.g. `atan x`, `atan(x² + 1)`, `atan(1/x)`) whose
rational derivative `v′ = En(x)/Ed(x)` has a non-vanishing logarithmic/arctangent residue part in
`CPoly.integrateRational En Ed`:

* `Differential.XB.no_prim_rat`: if `CPoly.rationalCheck En Ed Iη = true` and
  `CPoly.isZero Iη.r = false`, then `aeval x (toPoly En) / aeval x (toPoly Ed)` is not a derivative
  in `Fl x [] = C(x)` for **any** field of constants `C = constants E`;
* `Differential.XB.transcendental_primBase`, `Differential.XB.hom_primBase`: `v` is transcendental
  over `C(x)` and `e′ = μ e` (`μ ∈ PX x`, `μ ≠ 0`) has no non-zero solution in `C(x)(v)`;
* `Differential.XB.rde_top_primBase`, `Differential.XB.rde_top2_primBase`: top and second-top
  coefficient reduction for Risch differential equations over `C(x)(v)`;
* `Differential.XB.hasElementaryIntegral_term_of_sum_primBase`,
  `Differential.XB.exists_rde_of_sum_primBase`: sums of exponentials of polynomials over `C(x)(v)`
  split by characters (`sin(x) log(x² + 1) / (x² + 1)`, `cos(x) atan(x)`,
  `cos(x) cos(x²) atan(x)`, `(cos(x) atan(x) − sin(x)/(x² + 1))`, `atan(x) cos(x²) + cos(x² + 1)/x`);
* **`Uni.xpgDecide`**, **`Uni.xpgDecideU`**, **`Uni.xpgAllDecide`** (`UOK`),
  **`Uni.xpgDecideR`** (`UOK`, real exponential sums without trig),
  **`Uni.tDecideXPG`** (`TOK`, trigonometric + exponential sums),
  **`Uni.tDecideXPGK`** (`runTrigNK` pair witness).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

namespace XB

open XP CPoly

section Base

variable {E : Type*} [Field E] [Differential E] [CharZero E]

attribute [local instance] constDiff constDA constCharZero

variable (x : E)

/-- Any rational function `En(x)/Ed(x)` with rational coefficients belongs to `Fl x [] = C(x)`. -/
lemma rat_eta_mem_Fl (En Ed : CPoly ℚ) :
    aeval x (toPoly En) / aeval x (toPoly Ed) ∈ Fl x [] := by
  have hmem : ∀ Q : ℚ[X], aeval x Q ∈ Fl x [] := fun Q ↦ by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n q =>
      rw [aeval_monomial]
      exact mul_mem (const_mem_Fl x [] (Differential.deriv_ratCast_L q))
        (pow_mem (x_mem_Fl x []) n)
  exact div_mem (hmem _) (hmem _)

set_option maxHeartbeats 1600000 in
/-- **A rational function `En(x)/Ed(x)` over `ℚ` whose rational integral has `Iη.r ≠ 0` is not a
derivative in `C(x) = Fl x []`, for any field of constants `C = constants E`.** -/
lemma no_prim_rat (hx : x′ = 1) (En Ed : CPoly ℚ) (Iη : RationalIntegral ℚ)
    (hcη : rationalCheck En Ed Iη = true) (hη0 : isZero Iη.r = false)
    (b : E) (hb : b ∈ Fl x [])
    (h : b′ = aeval x (toPoly En) / aeval x (toPoly Ed)) : False := by
  classical
  let Cc := constants E
  have hCc0 : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
  let ι : ℚ →+* Cc :=
    { toFun := fun r ↦ ⟨(r : E), Differential.deriv_ratCast_L r⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  have hι : ∀ P : ℚ[X], aeval x (P.map ι) = aeval x P := fun P ↦ by
    rw [aeval_def, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_rat _ _
  have htrx : Transcendental Cc x :=
    transcendental_of_deriv_ne_zero hCc0 (by rw [hx]; exact one_ne_zero)
  have hw : x′ = aeval x (1 : Cc[X]) := by rw [hx, map_one]
  let _ := algebraAdjoinSimple (F := Cc) x
  let _ : Differential Cc[X] := polynomialOfDeriv (1 : Cc[X])
  let _ : Differential Cc⟮x⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple x 1 hw)
  have _ : IsFractionRing Cc[X] Cc⟮x⟯ := isFractionRing_adjoin_simple x htrx
  have _ : DifferentialAlgebra Cc[X] Cc⟮x⟯ := differentialAlgebra_adjoin_simple x 1 hw
  have _ : DifferentialAlgebra Cc⟮x⟯ E :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple x 1 hw)
  have _ : CharZero Cc⟮x⟯ :=
    charZero_of_injective_algebraMap (algebraMap Cc Cc⟮x⟯).injective
  have hD : ∀ P : Cc[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hCc0 P
  have hvalE : ∀ P : ℚ[X], algebraMap Cc⟮x⟯ E (algebraMap Cc[X] Cc⟮x⟯ (P.map ι)) = aeval x P :=
    fun P ↦ (algebraMap_adjoinSimple x _).trans (hι P)
  set η' : Cc⟮x⟯ := algebraMap Cc[X] Cc⟮x⟯ ((toPoly En).map ι) /
    algebraMap Cc[X] Cc⟮x⟯ ((toPoly Ed).map ι) with hη'
  obtain ⟨hdec, hsq, hdeg⟩ := rationalCheck_sound_map (K := Cc⟮x⟯) ι hD En Ed Iη hcη
  have hrη0 : (toPoly Iη.r).map ι ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff ι.injective, ← isZero_iff, hη0]
    exact Bool.noConfusion
  let y : Cc⟮x⟯ := ⟨b, hb⟩
  have hy : y′ = η' := by
    apply Subtype.ext
    rw [coe_deriv_of_derivClosed]
    change b′ = algebraMap Cc⟮x⟯ E η'
    rw [h, hη', map_div₀, hvalE, hvalE]
  refine hrη0 (eq_zero_of_deriv_eq_proper_fraction (K := Cc⟮x⟯) hD _ _ hsq hdeg
    (y - (algebraMap Cc[X] Cc⟮x⟯ ((toPoly Iη.gn).map ι) /
      algebraMap Cc[X] Cc⟮x⟯ ((toPoly Iη.gd).map ι) +
      algebraMap Cc[X] Cc⟮x⟯ ((toPoly Iη.Q).map ι))) ?_)
  rw [CPoly.deriv_sub', hy, hη', hdec]
  ring

/-- A rational primitive `v` (`v′ = En(x)/Ed(x)`, `Iη.r ≠ 0`) is transcendental over `C(x)`. -/
lemma transcendental_primBase (hx : x′ = 1) (v : E) (En Ed : CPoly ℚ) (Iη : RationalIntegral ℚ)
    (hcη : rationalCheck En Ed Iη = true) (hη0 : isZero Iη.r = false)
    (hv : v′ = aeval x (toPoly En) / aeval x (toPoly Ed)) :
    Transcendental (Fl x []) v := by
  have hcl : DerivClosed (Fl x []) := derivClosed_Fl' x [] (fun _ h ↦ by cases h) hx
  let _ : Differential (Fl x []) := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra (Fl x []) E := differentialAlgebra_of_derivClosed hcl
  have _ : CharZero (Fl x []) := ⟨fun a b hab ↦ by exact_mod_cast congrArg Subtype.val hab⟩
  set η : Fl x [] := ⟨aeval x (toPoly En) / aeval x (toPoly Ed), rat_eta_mem_Fl x En Ed⟩
  have hv' : v′ = algebraMap (Fl x []) E η := hv
  exact transcendental_primitive η hv' fun b hb ↦ by
    have hb' := congrArg Subtype.val hb
    rw [coe_deriv_of_derivClosed] at hb'
    exact no_prim_rat x hx En Ed Iη hcη hη0 b b.2 hb'

set_option maxHeartbeats 1600000 in
/-- **No exponential of a polynomial in `C(x)(v)`** (`v` a rational primitive): `e′ = μ e` with
`μ ≠ 0` a polynomial in `x` forces `e = 0`. -/
theorem hom_primBase (hx : x′ = 1) (v : E) (En Ed : CPoly ℚ) (Iη : RationalIntegral ℚ)
    (hcη : rationalCheck En Ed Iη = true) (hη0 : isZero Iη.r = false)
    (hv : v′ = aeval x (toPoly En) / aeval x (toPoly Ed))
    (μ : E) (hμ : μ ∈ PX x) (hμ0 : μ ≠ 0) (e : E) (he : e ∈ Fl x [v])
    (h : e′ = μ * e) : e = 0 := by
  classical
  have hcl : DerivClosed (Fl x []) := derivClosed_Fl' x [] (fun _ h ↦ by cases h) hx
  have htr0 := transcendental_primBase x hx v En Ed Iη hcη hη0 hv
  have hηm : aeval x (toPoly En) / aeval x (toPoly Ed) ∈ Fl x [] := rat_eta_mem_Fl x En Ed
  have hμ1 : μ ∈ Fl x [] := PX_le_Fl x [] hμ
  have hbase : ∀ y ∈ Fl x [], y′ = μ * y → y = 0 := fun y hy hyd ↦
    hom_base' x hx μ hμ hμ0 y hy hyd
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField (constants E) E, M = Fl x [] := ⟨_, rfl⟩
  rw [← hMdef] at hcl htr0 hηm hμ1 hbase
  let _ : Differential M := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
  have hinj : Function.Injective (aeval v : M[X] →ₐ[M] E) := transcendental_iff_injective.mp htr0
  obtain ⟨η, hηdef⟩ : ∃ η : M, (η : E) = aeval x (toPoly En) / aeval x (toPoly Ed) :=
    ⟨⟨_, hηm⟩, rfl⟩
  obtain ⟨μM, hμM⟩ : ∃ μM : M, (μM : E) = μ := ⟨⟨_, hμ1⟩, rfl⟩
  have hw : v′ = aeval v (C η) := by
    rw [aeval_C]; change v′ = (η : E); rw [hηdef]; exact hv
  have he' : e ∈ (M⟮v⟯ : IntermediateField M E) := by
    have h1 : e ∈ Fl x [] ⊔ (constants E)⟮v⟯ := he
    rw [← hMdef, ← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
    exact h1
  obtain ⟨P, D, hPD⟩ := (mem_adjoin_simple_iff M e).mp he'
  by_cases hD0 : aeval v D = 0
  · rw [hPD, hD0, div_zero]
  have hDne : D ≠ 0 := fun h0 ↦ hD0 (by rw [h0, map_zero])
  have hdP := deriv_aeval_eq_implicitDeriv v (C η) hw P
  have hdD := deriv_aeval_eq_implicitDeriv v (C η) hw D
  have hpoly : D * implicitDeriv (C η) P - P * implicitDeriv (C η) D = C μM * (P * D) := by
    apply hinj
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, ← hdP, ← hdD, aeval_C]
    change _ = (μM : E) * _
    rw [hμM]
    rw [hPD, Derivation.leibniz_div] at h
    simp only [smul_eq_mul] at h
    field_simp at h
    linear_combination h
  by_cases hP0 : P = 0
  · rw [hPD, hP0, map_zero, zero_div]
  exfalso
  have hdegI : ∀ Y : M[X], (implicitDeriv (C η) Y).natDegree ≤ Y.natDegree := fun Y ↦ by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt hk,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_lt hk), map_zero, zero_mul, mul_zero,
      add_zero]
  have htop : ∀ Y : M[X], (implicitDeriv (C η) Y).coeff Y.natDegree = (Y.leadingCoeff)′ :=
    fun Y ↦ by
      rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul,
        mul_zero, add_zero, coeff_natDegree]
  have hc1 : (D * implicitDeriv (C η) P).coeff (D.natDegree + P.natDegree) =
      D.leadingCoeff * (P.leadingCoeff)′ := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdegI P), htop, coeff_natDegree]
  have hc2 : (P * implicitDeriv (C η) D).coeff (P.natDegree + D.natDegree) =
      P.leadingCoeff * (D.leadingCoeff)′ := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdegI D), htop, coeff_natDegree]
  have hc3 : (C μM * (P * D)).coeff (P.natDegree + D.natDegree) =
      μM * (P.leadingCoeff * D.leadingCoeff) := by
    rw [coeff_C_mul, coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl, coeff_natDegree, coeff_natDegree]
  have hc : D.leadingCoeff * (P.leadingCoeff)′ - P.leadingCoeff * (D.leadingCoeff)′ =
      μM * (P.leadingCoeff * D.leadingCoeff) := by
    rw [← hc1, ← hc3, ← hpoly, coeff_sub, add_comm D.natDegree P.natDegree, hc2]
  have hlP : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hlD : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hDne
  have hy : (P.leadingCoeff / D.leadingCoeff)′ = μM * (P.leadingCoeff / D.leadingCoeff) := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; linear_combination hc
  have hyE := congrArg Subtype.val hy
  rw [coe_deriv_of_derivClosed] at hyE
  have hy0 := hbase _ (P.leadingCoeff / D.leadingCoeff).2 (by
    rw [hyE]; change (μM : E) * _ = _; rw [hμM])
  have hy1 : P.leadingCoeff / D.leadingCoeff = 0 := Subtype.ext hy0
  rcases div_eq_zero_iff.mp hy1 with h1 | h1
  · exact hlP h1
  · exact hlD h1

set_option maxHeartbeats 3200000 in
/-- **The top coefficient over `C(x)(v)`** (`v` a rational primitive). -/
theorem rde_top_primBase (hx : x′ = 1) (v : E) (En Ed : CPoly ℚ) (Iη : RationalIntegral ℚ)
    (hcη : rationalCheck En Ed Iη = true) (hη0 : isZero Iη.r = false)
    (hv : v′ = aeval x (toPoly En) / aeval x (toPoly Ed))
    (μ : E) (hμ : μ ∈ PX x) (hμ0 : μ ≠ 0) (y : E) (hy : y ∈ Fl x [v]) (cs : List E)
    (hcs : ∀ c ∈ cs, c ∈ Fl x []) (n : ℕ) (hn : cs.length ≤ n + 1)
    (h : y′ + μ * y = hsum v cs) : ∃ z ∈ Fl x [], z′ + μ * z = cs.getD n 0 := by
  classical
  have hcl : DerivClosed (Fl x []) := derivClosed_Fl' x [] (fun _ h ↦ by cases h) hx
  have htr0 := transcendental_primBase x hx v En Ed Iη hcη hη0 hv
  have hηm : aeval x (toPoly En) / aeval x (toPoly Ed) ∈ Fl x [] := rat_eta_mem_Fl x En Ed
  have hμ1 : μ ∈ Fl x [] := PX_le_Fl x [] hμ
  have hbase : ∀ z ∈ Fl x [], z′ + μ * z = 0 → z = 0 := fun z hz hzd ↦
    hom_base' x hx (-μ) (neg_mem hμ) (neg_ne_zero.mpr hμ0) z hz (by linear_combination hzd)
  obtain ⟨M, hMdef⟩ : ∃ M : IntermediateField (constants E) E, M = Fl x [] := ⟨_, rfl⟩
  rw [← hMdef] at hcl htr0 hηm hμ1 hbase hcs ⊢
  let _ : Differential M := differentialOfDerivClosed hcl
  have _ : DifferentialAlgebra M E := differentialAlgebra_of_derivClosed hcl
  have hinj : Function.Injective (aeval v : M[X] →ₐ[M] E) := transcendental_iff_injective.mp htr0
  obtain ⟨η, hηdef⟩ : ∃ η : M, (η : E) = aeval x (toPoly En) / aeval x (toPoly Ed) :=
    ⟨⟨_, hηm⟩, rfl⟩
  obtain ⟨μM, hμM⟩ : ∃ μM : M, (μM : E) = μ := ⟨⟨_, hμ1⟩, rfl⟩
  obtain ⟨A, hA, hAk⟩ := exists_poly_of_list M v cs hcs
  have hcoe0 : ∀ m : M, (m : E) = 0 → m = 0 := fun m hm ↦ Subtype.ext hm
  have hAdeg : A.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hcoe0 _ (by
    rw [hAk, List.getD_eq_default _ _ (by omega)])
  have hw : v′ = aeval v (C η) := by
    rw [aeval_C]; change v′ = (η : E); rw [hηdef]; exact hv
  have hzero : y = 0 → ∃ z ∈ M, z′ + μ * z = cs.getD n 0 := fun hy0 ↦ by
    rw [hy0, map_zero, mul_zero, add_zero, ← hA] at h
    have hA0 : A = 0 := hinj (by rw [← h, map_zero])
    refine ⟨0, zero_mem _, ?_⟩
    rw [← hAk, hA0]; simp
  have he' : y ∈ (M⟮v⟯ : IntermediateField M E) := by
    have h1 : y ∈ Fl x [] ⊔ (constants E)⟮v⟯ := hy
    rw [← hMdef, ← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
    exact h1
  obtain ⟨P, D, hPD⟩ := (mem_adjoin_simple_iff M y).mp he'
  by_cases hD0 : aeval v D = 0
  · exact hzero (by rw [hPD, hD0, div_zero])
  by_cases hP0 : P = 0
  · exact hzero (by rw [hPD, hP0, map_zero, zero_div])
  have hDne : D ≠ 0 := fun h0 ↦ hD0 (by rw [h0, map_zero])
  have hdP := deriv_aeval_eq_implicitDeriv v (C η) hw P
  have hdD := deriv_aeval_eq_implicitDeriv v (C η) hw D
  have hpoly : D * implicitDeriv (C η) P - P * implicitDeriv (C η) D + C μM * (P * D) =
      A * (D * D) := by
    apply hinj
    simp only [map_add, map_sub, map_mul, aeval_C]
    rw [← hdP, ← hdD, hA]
    change _ + (μM : E) * _ = _
    rw [hμM]
    rw [hPD, Derivation.leibniz_div] at h
    simp only [smul_eq_mul] at h
    field_simp at h
    linear_combination h
  have hdegI : ∀ Y : M[X], (implicitDeriv (C η) Y).natDegree ≤ Y.natDegree := fun Y ↦ by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt hk,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_lt hk), map_zero, zero_mul, mul_zero,
      add_zero]
  have htop : ∀ Y : M[X], (implicitDeriv (C η) Y).coeff Y.natDegree = (Y.leadingCoeff)′ :=
    fun Y ↦ by
      rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul,
        mul_zero, add_zero, coeff_natDegree]
  have hc1 : (D * implicitDeriv (C η) P).coeff (D.natDegree + P.natDegree) =
      D.leadingCoeff * (P.leadingCoeff)′ := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdegI P), htop, coeff_natDegree]
  have hc2 : (P * implicitDeriv (C η) D).coeff (P.natDegree + D.natDegree) =
      P.leadingCoeff * (D.leadingCoeff)′ := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl (hdegI D), htop, coeff_natDegree]
  have hc3 : (C μM * (P * D)).coeff (P.natDegree + D.natDegree) =
      μM * (P.leadingCoeff * D.leadingCoeff) := by
    rw [coeff_C_mul, coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl, coeff_natDegree,
      coeff_natDegree]
  have hlP : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hlD : D.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hDne
  obtain ⟨z, hzdef⟩ : ∃ z : M, z = P.leadingCoeff / D.leadingCoeff := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := by rw [hzdef]; exact div_ne_zero hlP hlD
  have hcz : D.leadingCoeff * (P.leadingCoeff)′ - P.leadingCoeff * (D.leadingCoeff)′ +
      μM * (P.leadingCoeff * D.leadingCoeff) =
      (z′ + μM * z) * (D.leadingCoeff * D.leadingCoeff) := by
    rw [hzdef, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hzE : ∀ w : M, z′ + μM * z = w → (z : E)′ + μ * (z : E) = (w : E) := fun w hw' ↦ by
    have h1 := congrArg Subtype.val hw'
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv_of_derivClosed, hμM] at h1
    exact h1
  have hzne : z′ + μM * z ≠ 0 := fun h0 ↦ hz0 (hcoe0 z (hbase z z.2 (by
    have := hzE 0 h0; simpa using this)))
  have hL : (D * implicitDeriv (C η) P - P * implicitDeriv (C η) D + C μM * (P * D)).coeff
      (P.natDegree + D.natDegree) = (z′ + μM * z) * (D.leadingCoeff * D.leadingCoeff) := by
    rw [coeff_add, coeff_sub, hc2, hc3, add_comm P.natDegree D.natDegree, hc1, hcz]
  have hLne : (A * (D * D)).coeff (P.natDegree + D.natDegree) ≠ 0 := by
    rw [← hpoly, hL]; exact mul_ne_zero hzne (mul_ne_zero hlD hlD)
  have hLdeg : (A * (D * D)).natDegree ≤ P.natDegree + D.natDegree := by
    rw [← hpoly]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · refine natDegree_mul_le.trans ?_; have := hdegI P; omega
    · refine natDegree_mul_le.trans ?_; have := hdegI D; omega
    · exact (natDegree_C_mul_le _ _).trans natDegree_mul_le
  have hA0 : A ≠ 0 := fun h0 ↦ hLne (by rw [h0, zero_mul, coeff_zero])
  have hdeq : A.natDegree + (D.natDegree + D.natDegree) = P.natDegree + D.natDegree := by
    have h1 : (A * (D * D)).natDegree = A.natDegree + (D.natDegree + D.natDegree) := by
      rw [natDegree_mul hA0 (mul_ne_zero hDne hDne), natDegree_mul hDne hDne]
    have h2 := le_natDegree_of_ne_zero hLne
    omega
  have hR : (A * (D * D)).coeff (P.natDegree + D.natDegree) =
      A.leadingCoeff * (D.leadingCoeff * D.leadingCoeff) := by
    rw [← hdeq, coeff_mul_add_eq_of_natDegree_le le_rfl natDegree_mul_le,
      coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl, coeff_natDegree, coeff_natDegree]
  have hzA : z′ + μM * z = A.leadingCoeff := by
    have h1 : (z′ + μM * z) * (D.leadingCoeff * D.leadingCoeff) =
        A.leadingCoeff * (D.leadingCoeff * D.leadingCoeff) := by rw [← hL, hpoly, hR]
    exact mul_right_cancel₀ (mul_ne_zero hlD hlD) h1
  by_cases hAn : A.natDegree = n
  · refine ⟨z, z.2, ?_⟩
    rw [hzE _ hzA, ← hAk, ← hAn]; rfl
  · refine ⟨0, zero_mem _, ?_⟩
    have h1 : A.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [← hAk, h1]; simp

set_option maxHeartbeats 3200000 in
/-- **The second coefficient over `C(x)(v)`** (`v` a rational primitive). -/
theorem rde_top2_primBase (hx : x′ = 1) (v : E) (En Ed : CPoly ℚ) (Iη : RationalIntegral ℚ)
    (hcη : rationalCheck En Ed Iη = true) (hη0 : isZero Iη.r = false)
    (hv : v′ = aeval x (toPoly En) / aeval x (toPoly Ed))
    (μ : E) (hμ : μ ∈ PX x) (hμ0 : μ ≠ 0) (y : E) (hy : y ∈ Fl x [v]) (cs : List E)
    (hcs : ∀ c ∈ cs, c ∈ Fl x []) (n : ℕ) (hn : cs.length ≤ n + 2)
    (h : y′ + μ * y = hsum v cs) (z : E) (hz : z ∈ Fl x [])
    (hzeq : z′ + μ * z = cs.getD (n + 1) 0) :
    ∃ w ∈ Fl x [], w′ + μ * w = cs.getD n 0 - ((n : E) + 1) * z * v′ := by
  have hvM : v′ ∈ Fl x [] := by rw [hv]; exact rat_eta_mem_Fl x En Ed
  have hgM : ∀ k : ℕ, cs.getD k 0 ∈ Fl x [] := fun k ↦ by
    rcases Nat.lt_or_ge k cs.length with hk | hk
    · rw [List.getD_eq_getElem _ _ hk]; exact hcs _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ hk]; exact zero_mem _
  obtain ⟨cs', hcs'def⟩ : ∃ cs' : List E, cs' = (List.range (n + 1)).map fun k ↦
      if k = n then cs.getD n 0 - ((n : E) + 1) * z * v′ else cs.getD k 0 := ⟨_, rfl⟩
  have hlen : cs'.length ≤ n + 1 := by rw [hcs'def]; simp
  have hget : ∀ k < n + 1, cs'.getD k 0 =
      if k = n then cs.getD n 0 - ((n : E) + 1) * z * v′ else cs.getD k 0 := fun k hk ↦ by
    rw [hcs'def, List.getD_eq_getElem _ _ (by simpa using hk)]; simp
  have hmem : ∀ c ∈ cs', c ∈ Fl x [] := by
    rw [hcs'def]
    intro c hc
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
    split_ifs
    · exact sub_mem (hgM n) (mul_mem (mul_mem
        (add_mem (IntermediateField.natCast_mem _ n) (one_mem _)) hz) hvM)
    · exact hgM k
  have hvmem : v ∈ Fl x [v] := by
    have h1 : v ∈ (constants E)⟮v⟯ := mem_adjoin_simple_self _ v
    exact (le_sup_right : (constants E)⟮v⟯ ≤ Fl x [] ⊔ (constants E)⟮v⟯) h1
  have hzmem : z ∈ Fl x [v] :=
    (le_sup_left : Fl x [] ≤ Fl x [] ⊔ (constants E)⟮v⟯) hz
  have key : (y - z * v ^ (n + 1))′ + μ * (y - z * v ^ (n + 1)) = hsum v cs' := by
    rw [Uni.hsum_sum v cs' (n + 1) hlen, Finset.sum_congr rfl fun k hk ↦ by
      rw [hget k (Finset.mem_range.mp hk)]]
    have h2 := h
    rw [Uni.hsum_sum v cs (n + 2) hn, Finset.sum_range_succ] at h2
    rw [Finset.sum_range_succ, if_pos rfl]
    have h3 : ∑ k ∈ Finset.range n,
        (if k = n then cs.getD n 0 - ((n : E) + 1) * z * v′ else cs.getD k 0) * v ^ k =
        ∑ k ∈ Finset.range n, cs.getD k 0 * v ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hne : k ≠ n := Nat.ne_of_lt (Finset.mem_range.mp hk)
        simp [hne]
    rw [h3]
    rw [Finset.sum_range_succ] at h2
    rw [map_sub, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, Nat.add_sub_cancel]
    linear_combination h2 - v ^ (n + 1) * hzeq
  exact rde_top_primBase x hx v En Ed Iη hcη hη0 hv μ hμ hμ0 _
    (sub_mem hy (mul_mem hzmem (pow_mem hvmem _))) cs' hmem n hlen key |>.imp fun w hw ↦
      ⟨hw.1, by rw [hw.2, hget n (by omega), if_pos rfl]⟩

end Base

section Main

variable {L : Type} [Field L] [Differential L] [CharZero L]

attribute [local instance] constDiff constDA constCharZero

private lemma map_aeval_rat {E : Type*} [Field E] [CharZero E] (ψ : L →+* E) (x : L)
    (Q : ℚ[X]) : ψ (aeval x Q) = aeval (ψ x) Q := by
  rw [aeval_def, Polynomial.hom_eval₂, aeval_def]
  congr 1
  exact RingHom.ext_rat _ _

set_option maxHeartbeats 3200000 in
/-- **Sums of exponentials of polynomials over `C(x)(v)` (`v` a rational primitive) split.** -/
theorem hasElementaryIntegral_term_of_sum_primBase (x : L) (hx : x′ = 1) (v : L)
    (En Ed : CPoly ℚ) (Iη : RationalIntegral ℚ)
    (hcη : rationalCheck En Ed Iη = true) (hη0 : isZero Iη.r = false)
    (hv : v′ = aeval x (toPoly En) / aeval x (toPoly Ed))
    (gs : List (L × L)) (hgs : GenP x gs)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : L | c′ = 0}))
    (terms : List (List ℤ × L)) (hterms : ∀ p ∈ terms, p.2 ∈ RXV x v)
    (hnd : (terms.map fun p ↦ lin gs p.1).Nodup) (w : List ℤ × L) (hw : w ∈ terms)
    (hw0 : lin gs w.1 ≠ 0)
    (h : HasElementaryIntegral ((terms.map (termVal' gs)).sum)) :
    HasElementaryIntegral (termVal' gs w) := by
  classical
  obtain ⟨E, _, _, _, _, hE, G, hG⟩ := h
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  set ψ := algebraMap L E with hψ
  have hψd : ∀ a : L, (ψ a)′ = ψ a′ := fun a ↦ deriv_algebraMap a
  have hψc : ∀ a : L, a′ = 0 → (ψ a)′ = 0 := fun a ha ↦ by rw [hψd, ha, map_zero]
  set mp : L × L → E × E := fun g ↦ (ψ g.1, ψ g.2) with hmp
  set mt : List ℤ × L → List ℤ × E := fun p ↦ (p.1, ψ p.2) with hmt
  set xE := ψ x with hxEd
  set vE := ψ v with hvEd
  have hxE : xE′ = 1 := by rw [hψd, hx, map_one]
  have hvE : vE′ = aeval xE (toPoly En) / aeval xE (toPoly Ed) := by
    change (ψ v)′ = _
    rw [hψd, hv, map_div₀, map_aeval_rat, map_aeval_rat]
  have hvalt : ∀ p : List ℤ × L, ψ (termVal' gs p) = termVal' (gs.map mp) (mt p) := fun p ↦ by
    simp only [termVal', hmt, hmp, map_mul, mono_map]
  have hval : ψ ((terms.map (termVal' gs)).sum) =
      ((terms.map mt).map (termVal' (gs.map mp))).sum := by
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ ↦ hvalt p
  have hlinE : ∀ c : List ℤ, lin (gs.map mp) c = ψ (lin gs c) := fun c ↦ lin_map ψ gs c
  obtain ⟨A, hAdef⟩ : ∃ A : AddSubgroup E, A = (Vsp (gs.map mp)).toAddSubgroup := ⟨_, rfl⟩
  have hAmem : ∀ μ ∈ A, ∃ c : List ℤ, μ = ψ (lin gs c) := by
    intro μ hμ
    rw [hAdef] at hμ
    obtain ⟨c, -, hc⟩ := exists_lin_of_mem_Vsp (gs.map mp) (y := μ) hμ
    exact ⟨c, by rw [← hc, hlinE]⟩
  have hlinP : ∀ c : List ℤ, ψ (lin gs c) ∈ PX xE := fun c ↦
    PX_map ψ hψd x (lin_mem_PX x gs hgs c).1
  have hB : BaseOK xE [vE] A :=
    { closed := by
        have h0 : DerivClosed (Fl xE []) := derivClosed_Fl' xE [] (fun _ h ↦ by cases h) hxE
        change DerivClosed (Fl xE [] ⊔ (constants E)⟮vE⟯)
        refine h0.adjoin vE ?_
        rw [hvE]
        exact (le_sup_left : Fl xE [] ≤ _) (rat_eta_mem_Fl xE En Ed)
      sub := fun μ hμ ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact PX_le_Fl xE [vE] (hlinP c)
      hom := fun μ hμ hμ0 e he heq ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact hom_primBase xE hxE vE En Ed Iη hcη hη0 hvE _ (hlinP c) hμ0 e he heq }
  have hRXV : ∀ a : L, a ∈ RXV x v → ψ a ∈ Fl xE [vE] := by
    intro a ha
    have hle : RXV x v ≤ (Fl xE [vE]).toSubfield.comap ψ := by
      rw [RXV, Subfield.closure_le]
      rintro z (rfl | rfl | hz)
      · exact x_mem_Fl xE _
      · exact mem_Fl_of_mem xE [vE] (List.mem_singleton_self _)
      · exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hgsE : GenB xE [vE] A (gs.map mp) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨h1, h2, -, p, hp, hp'⟩ := hgs g' hg'
    refine ⟨(map_ne_zero_iff _ ψ.injective).mpr h1, ?_, ?_, ψ p,
      PX_le_Fl xE [vE] (PX_map ψ hψd x hp), ?_⟩
    · simp only [hmp]; rw [hψd, h2, map_mul]
    · rw [hAdef]; exact Submodule.subset_span (List.mem_map_of_mem (List.mem_map_of_mem hg'))
    · simp only [hmp]; rw [hψd, hp']
  set Ftop := Fl xE ((gs.map mp).map Prod.fst ++ [vE]) with hFtop
  have hLin : ∀ a : L, ψ a ∈ Ftop := by
    intro a
    have ha := gen a
    have hle : Subfield.closure (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪
        {c : L | c′ = 0}) ≤ Ftop.toSubfield.comap ψ := by
      rw [Subfield.closure_le]
      rintro z (hz | hz)
      · rcases hz with rfl | rfl | hz
        · exact x_mem_Fl xE _
        · exact mem_Fl_of_mem xE _ (List.mem_append_right _ (List.mem_singleton_self _))
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
          exact mem_Fl_of_mem xE _ (List.mem_append_left _
            (List.mem_map.mpr ⟨mp g, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩))
      · exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hcf : ∀ z ∈ Differential.constField L E, z ∈ Ftop := by
    let N : IntermediateField L E := { Ftop.toSubfield with algebraMap_mem' := hLin }
    have : Differential.constField L E ≤ N :=
      adjoin_le_iff.mpr fun z hz ↦ const_mem_Fl xE _ hz
    exact fun z hz ↦ this hz
  have htermsE : ∀ p ∈ terms.map mt, p.2 ∈ Fl xE [vE] := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hRXV _ (hterms q hq)
  have hndE : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1).Nodup := by
    have h1 : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1) =
        (terms.map fun p ↦ lin gs p.1).map ψ := by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun p _ ↦ hlinE p.1
    rw [h1]; exact hnd.map ψ.injective
  obtain ⟨ι, s, c, u, v', hdata, hv', heq⟩ := liouville_strong hE _ G hG
  obtain ⟨y, -, hy⟩ := liou_split_dep hB s c (fun i hi ↦ (hdata i hi).1) (gs.map mp) hgsE
    (terms.map mt) htermsE hndE u v'
    (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩)
    (hcf _ hv') (by rw [← hval]; exact heq) (mt w) (List.mem_map_of_mem hw)
    (by change lin (gs.map mp) w.1 ≠ 0; rw [hlinE]; exact (map_ne_zero_iff _ ψ.injective).mpr hw0)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, hE,
    y * mono (gs.map mp) w.1, ?_⟩
  rw [Derivation.leibniz, mono_deriv' (gs.map mp) w.1
    (fun g hg ↦ ⟨(hgsE g hg).1, (hgsE g hg).2.1⟩)]
  change _ = ψ (termVal' gs w)
  rw [hvalt]
  simp only [termVal', hmt, smul_eq_mul]
  simp only [hmt] at hy
  linear_combination (mono (gs.map mp) w.1) * hy

set_option maxHeartbeats 3200000 in
/-- **Sums of exponentials of polynomials over `C(x)(v)` (`v` a rational primitive): the Risch
equation of a term.** -/
theorem exists_rde_of_sum_primBase (x : L) (hx : x′ = 1) (v : L)
    (En Ed : CPoly ℚ) (Iη : RationalIntegral ℚ)
    (hcη : rationalCheck En Ed Iη = true) (hη0 : isZero Iη.r = false)
    (hv : v′ = aeval x (toPoly En) / aeval x (toPoly Ed))
    (gs : List (L × L)) (hgs : GenP x gs)
    (gen : ∀ z : L, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : L | c′ = 0}))
    (terms : List (List ℤ × L)) (hterms : ∀ p ∈ terms, p.2 ∈ RXV x v)
    (hnd : (terms.map fun p ↦ lin gs p.1).Nodup) (w : List ℤ × L) (hw : w ∈ terms)
    (hw0 : lin gs w.1 ≠ 0)
    (h : HasElementaryIntegral ((terms.map (termVal' gs)).sum)) :
    ∃ (E : Type) (_ : Field E) (_ : Differential E) (_ : CharZero E) (ψ : L →+* E),
      (∀ a : L, (ψ a)′ = ψ a′) ∧
        ∃ y ∈ Fl (ψ x) [ψ v], y′ + ψ (lin gs w.1) * y = ψ w.2 := by
  classical
  obtain ⟨E, _, _, _, _, hE, G, hG⟩ := h
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  set ψ := algebraMap L E with hψ
  have hψd : ∀ a : L, (ψ a)′ = ψ a′ := fun a ↦ deriv_algebraMap a
  have hψc : ∀ a : L, a′ = 0 → (ψ a)′ = 0 := fun a ha ↦ by rw [hψd, ha, map_zero]
  set mp : L × L → E × E := fun g ↦ (ψ g.1, ψ g.2) with hmp
  set mt : List ℤ × L → List ℤ × E := fun p ↦ (p.1, ψ p.2) with hmt
  set xE := ψ x with hxEd
  set vE := ψ v with hvEd
  have hxE : xE′ = 1 := by rw [hψd, hx, map_one]
  have hvE : vE′ = aeval xE (toPoly En) / aeval xE (toPoly Ed) := by
    change (ψ v)′ = _
    rw [hψd, hv, map_div₀, map_aeval_rat, map_aeval_rat]
  have hvalt : ∀ p : List ℤ × L, ψ (termVal' gs p) = termVal' (gs.map mp) (mt p) := fun p ↦ by
    simp only [termVal', hmt, hmp, map_mul, mono_map]
  have hval : ψ ((terms.map (termVal' gs)).sum) =
      ((terms.map mt).map (termVal' (gs.map mp))).sum := by
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ ↦ hvalt p
  have hlinE : ∀ c : List ℤ, lin (gs.map mp) c = ψ (lin gs c) := fun c ↦ lin_map ψ gs c
  obtain ⟨A, hAdef⟩ : ∃ A : AddSubgroup E, A = (Vsp (gs.map mp)).toAddSubgroup := ⟨_, rfl⟩
  have hAmem : ∀ μ ∈ A, ∃ c : List ℤ, μ = ψ (lin gs c) := by
    intro μ hμ
    rw [hAdef] at hμ
    obtain ⟨c, -, hc⟩ := exists_lin_of_mem_Vsp (gs.map mp) (y := μ) hμ
    exact ⟨c, by rw [← hc, hlinE]⟩
  have hlinP : ∀ c : List ℤ, ψ (lin gs c) ∈ PX xE := fun c ↦
    PX_map ψ hψd x (lin_mem_PX x gs hgs c).1
  have hB : BaseOK xE [vE] A :=
    { closed := by
        have h0 : DerivClosed (Fl xE []) := derivClosed_Fl' xE [] (fun _ h ↦ by cases h) hxE
        change DerivClosed (Fl xE [] ⊔ (constants E)⟮vE⟯)
        refine h0.adjoin vE ?_
        rw [hvE]
        exact (le_sup_left : Fl xE [] ≤ _) (rat_eta_mem_Fl xE En Ed)
      sub := fun μ hμ ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact PX_le_Fl xE [vE] (hlinP c)
      hom := fun μ hμ hμ0 e he heq ↦ by
        obtain ⟨c, rfl⟩ := hAmem μ hμ
        exact hom_primBase xE hxE vE En Ed Iη hcη hη0 hvE _ (hlinP c) hμ0 e he heq }
  have hRXV : ∀ a : L, a ∈ RXV x v → ψ a ∈ Fl xE [vE] := by
    intro a ha
    have hle : RXV x v ≤ (Fl xE [vE]).toSubfield.comap ψ := by
      rw [RXV, Subfield.closure_le]
      rintro z (rfl | rfl | hz)
      · exact x_mem_Fl xE _
      · exact mem_Fl_of_mem xE [vE] (List.mem_singleton_self _)
      · exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hgsE : GenB xE [vE] A (gs.map mp) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    obtain ⟨h1, h2, -, p, hp, hp'⟩ := hgs g' hg'
    refine ⟨(map_ne_zero_iff _ ψ.injective).mpr h1, ?_, ?_, ψ p,
      PX_le_Fl xE [vE] (PX_map ψ hψd x hp), ?_⟩
    · simp only [hmp]; rw [hψd, h2, map_mul]
    · rw [hAdef]; exact Submodule.subset_span (List.mem_map_of_mem (List.mem_map_of_mem hg'))
    · simp only [hmp]; rw [hψd, hp']
  set Ftop := Fl xE ((gs.map mp).map Prod.fst ++ [vE]) with hFtop
  have hLin : ∀ a : L, ψ a ∈ Ftop := by
    intro a
    have ha := gen a
    have hle : Subfield.closure (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪
        {c : L | c′ = 0}) ≤ Ftop.toSubfield.comap ψ := by
      rw [Subfield.closure_le]
      rintro z (hz | hz)
      · rcases hz with rfl | rfl | hz
        · exact x_mem_Fl xE _
        · exact mem_Fl_of_mem xE _ (List.mem_append_right _ (List.mem_singleton_self _))
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
          exact mem_Fl_of_mem xE _ (List.mem_append_left _
            (List.mem_map.mpr ⟨mp g, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩))
      · exact const_mem_Fl xE _ (hψc z hz)
    exact hle ha
  have hcf : ∀ z ∈ Differential.constField L E, z ∈ Ftop := by
    let N : IntermediateField L E := { Ftop.toSubfield with algebraMap_mem' := hLin }
    have : Differential.constField L E ≤ N :=
      adjoin_le_iff.mpr fun z hz ↦ const_mem_Fl xE _ hz
    exact fun z hz ↦ this hz
  have htermsE : ∀ p ∈ terms.map mt, p.2 ∈ Fl xE [vE] := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hRXV _ (hterms q hq)
  have hndE : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1).Nodup := by
    have h1 : ((terms.map mt).map fun p ↦ lin (gs.map mp) p.1) =
        (terms.map fun p ↦ lin gs p.1).map ψ := by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun p _ ↦ hlinE p.1
    rw [h1]; exact hnd.map ψ.injective
  obtain ⟨ι, s, c, u, v', hdata, hv', heq⟩ := liouville_strong hE _ G hG
  obtain ⟨y, hy1, hy⟩ := liou_split_dep hB s c (fun i hi ↦ (hdata i hi).1) (gs.map mp) hgsE
    (terms.map mt) htermsE hndE u v'
    (fun i hi ↦ ⟨hcf _ (hdata i hi).2.1, (hdata i hi).2.2⟩)
    (hcf _ hv') (by rw [← hval]; exact heq) (mt w) (List.mem_map_of_mem hw)
    (by change lin (gs.map mp) w.1 ≠ 0; rw [hlinE]; exact (map_ne_zero_iff _ ψ.injective).mpr hw0)
  refine ⟨E, inferInstance, inferInstance, hcharE, ψ, hψd, y, hy1, ?_⟩
  simp only [hmt] at hy
  rw [hlinE] at hy
  exact hy

end Main

end XB

end Differential

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Coefficients and Laurent expansion over `ℚ(i)(x, base)` (`base = log u` or `atan u`) -/

/-- Tree of a coefficient over atoms `0 ↦ x`, `1 ↦ base`, `3 ↦ i` (`base` may be `exp`, `log`, or
`atan`). -/
def toMEpg (base : UE) : UE → Option ME
  | .x => some (ME.atom 0)
  | .cst q => some (ME.cst q)
  | .add a b => (toMEpg base a).bind fun a' ↦ (toMEpg base b).bind fun b' ↦ some (ME.add a' b')
  | .mul a b => (toMEpg base a).bind fun a' ↦ (toMEpg base b).bind fun b' ↦ some (ME.mul a' b')
  | .neg a => (toMEpg base a).bind fun a' ↦ some (ME.neg a')
  | .inv a => (toMEpg base a).bind fun a' ↦ some (ME.inv a')
  | .root n a => if UE.root n a = UT.kap then some (ME.atom 3) else none
  | .exp a => if UE.exp a = base then some (ME.atom 1) else none
  | .log a => if UE.log a = base then some (ME.atom 1) else none
  | .atan a => if UE.atan a = base then some (ME.atom 1) else none

lemma toMEpg_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (base : UE) (g : ℕ → E)
    (h0 : g 0 = x) (h1 : g 1 = ρ base) (h3 : g 3 = ρ UT.kap) :
    ∀ (e : UE) (t : ME), toMEpg base e = some t → t.ev g = UE.val x ρ e
  | .x, t, h => by obtain rfl := Option.some.inj h; exact h0
  | .cst _, t, h => by obtain rfl := Option.some.inj h; rfl
  | .add a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEpg_val x ρ base g h0 h1 h3 a a' h₁,
      toMEpg_val x ρ base g h0 h1 h3 b b' h₂]
  | .mul a b, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEpg_val x ρ base g h0 h1 h3 a a' h₁,
      toMEpg_val x ρ base g h0 h1 h3 b b' h₂]
  | .neg a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEpg_val x ρ base g h0 h1 h3 a a' h₁]
  | .inv a, t, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [ME.ev, UE.val, toMEpg_val x ρ base g h0 h1 h3 a a' h₁]
  | .root n a, t, h => by
    by_cases hr : UE.root n a = UT.kap
    · rw [toMEpg, if_pos hr] at h; obtain rfl := Option.some.inj h; rw [ME.ev, UE.val, hr, h3]
    · rw [toMEpg, if_neg hr] at h; cases h
  | .exp a, t, h => by
    by_cases hr : UE.exp a = base
    · rw [toMEpg, if_pos hr] at h; obtain rfl := Option.some.inj h; rw [ME.ev, UE.val, hr, h1]
    · rw [toMEpg, if_neg hr] at h; cases h
  | .log a, t, h => by
    by_cases hr : UE.log a = base
    · rw [toMEpg, if_pos hr] at h; obtain rfl := Option.some.inj h; rw [ME.ev, UE.val, hr, h1]
    · rw [toMEpg, if_neg hr] at h; cases h
  | .atan a, t, h => by
    by_cases hr : UE.atan a = base
    · rw [toMEpg, if_pos hr] at h; obtain rfl := Option.some.inj h; rw [ME.ev, UE.val, hr, h1]
    · rw [toMEpg, if_neg hr] at h; cases h

lemma toMEpg_RXV {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (base : UE) (hκ : (ρ UT.kap)′ = 0) :
    ∀ (c : UE) (t : ME), toMEpg base c = some t →
      UE.val x ρ c ∈ Differential.XB.RXV x (ρ base)
  | .x, _, _ => Subfield.subset_closure (Set.mem_insert _ _)
  | .cst q, _, _ => SubfieldClass.ratCast_mem (Differential.XB.RXV x (ρ base)) q
  | .add a b, _, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, -⟩ := Option.bind_eq_some_iff.mp h
    exact add_mem (toMEpg_RXV x ρ base hκ a a' h₁) (toMEpg_RXV x ρ base hκ b b' h₂)
  | .mul a b, _, h => by
    obtain ⟨a', h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', h₂, -⟩ := Option.bind_eq_some_iff.mp h
    exact mul_mem (toMEpg_RXV x ρ base hκ a a' h₁) (toMEpg_RXV x ρ base hκ b b' h₂)
  | .neg a, _, h => by
    obtain ⟨a', h₁, -⟩ := Option.bind_eq_some_iff.mp h
    exact neg_mem (toMEpg_RXV x ρ base hκ a a' h₁)
  | .inv a, _, h => by
    obtain ⟨a', h₁, -⟩ := Option.bind_eq_some_iff.mp h
    exact inv_mem (toMEpg_RXV x ρ base hκ a a' h₁)
  | .root n a, _, h => by
    by_cases hr : UE.root n a = UT.kap
    · change ρ (.root n a) ∈ Differential.XB.RXV x (ρ base)
      rw [hr]
      exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hκ))
    · rw [toMEpg, if_neg hr] at h; cases h
  | .exp a, _, h => by
    by_cases hr : UE.exp a = base
    · change ρ (.exp a) ∈ Differential.XB.RXV x (ρ base)
      rw [hr]; exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [toMEpg, if_neg hr] at h; cases h
  | .log a, _, h => by
    by_cases hr : UE.log a = base
    · change ρ (.log a) ∈ Differential.XB.RXV x (ρ base)
      rw [hr]; exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [toMEpg, if_neg hr] at h; cases h
  | .atan a, _, h => by
    by_cases hr : UE.atan a = base
    · change ρ (.atan a) ∈ Differential.XB.RXV x (ρ base)
      rw [hr]; exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [toMEpg, if_neg hr] at h; cases h

/-- Laurent polynomial in the exponential nodes `ns` with coefficients in `ℚ(i)(x, base)`. -/
def xparPG (base : UE) (ns : List UE) : UE → Option (List XT)
  | .x => some [(List.replicate ns.length 0, .x)]
  | .cst q => some [(List.replicate ns.length 0, .cst q)]
  | .add a b =>
    if (toMEpg base (.add a b)).isSome then some [(List.replicate ns.length 0, .add a b)]
    else (xparPG base ns a).bind fun la ↦ (xparPG base ns b).map fun lb ↦ la ++ lb
  | .mul a b =>
    if (toMEpg base (.mul a b)).isSome then some [(List.replicate ns.length 0, .mul a b)]
    else (xparPG base ns a).bind fun la ↦ (xparPG base ns b).map fun lb ↦
      la.flatMap fun s ↦ lb.map fun t ↦ (List.zipWith (· + ·) s.1 t.1, UE.mul s.2 t.2)
  | .neg a =>
    if (toMEpg base (.neg a)).isSome then some [(List.replicate ns.length 0, .neg a)]
    else (xparPG base ns a).map fun l ↦ l.map fun s ↦ (s.1, UE.neg s.2)
  | .inv a =>
    if (toMEpg base (.inv a)).isSome then some [(List.replicate ns.length 0, .inv a)]
    else
      match xparPG base ns a with
      | some [s] => some [(s.1.map Neg.neg, UE.inv s.2)]
      | _ => none
  | .root n a =>
    if UE.root n a = UT.kap then some [(List.replicate ns.length 0, .root n a)] else none
  | .exp a =>
    if UE.exp a = base then some [(List.replicate ns.length 0, .exp a)]
    else (uvec ns (.exp a)).map fun u ↦ [(u, .cst 1)]
  | .log a =>
    if UE.log a = base then some [(List.replicate ns.length 0, .log a)] else none
  | .atan a =>
    if UE.atan a = base then some [(List.replicate ns.length 0, .atan a)] else none

def XOKPG (base : UE) (ns : List UE) (s : XT) : Prop :=
  s.1.length = ns.length ∧ ∃ t, toMEpg base s.2 = some t

section ValPG

variable {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (base : UE)

lemma xcoefPG_spec (ns : List UE) (c : UE) (hc : (toMEpg base c).isSome = true) :
    (∀ s ∈ [((List.replicate ns.length 0, c) : XT)], XOKPG base ns s) ∧
      UE.val x ρ c = (([((List.replicate ns.length 0, c) : XT)]).map (tvx x ρ ns)).sum := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rw [List.mem_singleton.mp hs]; exact ⟨by simp, Option.isSome_iff_exists.mp hc⟩
  · have := monoV_zero (ns.map ρ)
    simp only [List.length_map] at this
    simp [tvx, this]

theorem xparPG_spec (ns : List UE) (hns : ∀ N ∈ ns, ρ N ≠ 0) :
    ∀ (e : UE) (l : List XT), xparPG base ns e = some l →
      (∀ s ∈ l, XOKPG base ns s) ∧ UE.val x ρ e = (l.map (tvx x ρ ns)).sum
  | .x, l, h => by obtain rfl := Option.some.inj h; exact xcoefPG_spec x ρ base ns .x rfl
  | .cst q, l, h => by obtain rfl := Option.some.inj h; exact xcoefPG_spec x ρ base ns (.cst q) rfl
  | .add a b, l, h => by
    rw [xparPG] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h; exact xcoefPG_spec x ρ base ns _ hc
    · obtain ⟨la, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨lb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ia1, ia2⟩ := xparPG_spec ns hns a la ha
      obtain ⟨ib1, ib2⟩ := xparPG_spec ns hns b lb hb
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact ia1 s hs
        · exact ib1 s hs
      · rw [UE.val, ia2, ib2, List.map_append, List.sum_append]
  | .mul a b, l, h => by
    rw [xparPG] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h; exact xcoefPG_spec x ρ base ns _ hc
    · obtain ⟨la, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨lb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ia1, ia2⟩ := xparPG_spec ns hns a la ha
      obtain ⟨ib1, ib2⟩ := xparPG_spec ns hns b lb hb
      have hvs : ∀ v ∈ ns.map ρ, v ≠ 0 := fun v hv ↦ by
        obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hv; exact hns N hN
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · obtain ⟨s₁, hs₁, hs⟩ := List.mem_flatMap.mp hs
        obtain ⟨s₂, hs₂, rfl⟩ := List.mem_map.mp hs
        obtain ⟨h1, t1, h2⟩ := ia1 s₁ hs₁
        obtain ⟨h3, t2, h4⟩ := ib1 s₂ hs₂
        exact ⟨by simp [h1, h3], ME.mul t1 t2, by simp [toMEpg, h2, h4]⟩
      · rw [UE.val, ia2, ib2]
        refine (sum_flatMap_mul' la lb (tvx x ρ ns) _ fun s₁ hs₁ s₂ hs₂ ↦ ?_).symm
        obtain ⟨h1, -⟩ := ia1 s₁ hs₁
        obtain ⟨h3, -⟩ := ib1 s₂ hs₂
        simp only [tvx, UE.val]
        rw [monoV_add _ _ _ (by simpa using h1) (by simpa using h3) hvs]
        ring
  | .neg a, l, h => by
    rw [xparPG] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h; exact xcoefPG_spec x ρ base ns _ hc
    · obtain ⟨la, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ia1, ia2⟩ := xparPG_spec ns hns a la ha
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs
        obtain ⟨h1, t1, h2⟩ := ia1 s₁ hs₁
        exact ⟨h1, ME.neg t1, by simp [toMEpg, h2]⟩
      · rw [UE.val, ia2, List.map_map]
        clear ia1 ia2 ha h
        induction la with
        | nil => simp
        | cons s la ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, neg_add, ih]
          congr 1; simp only [tvx, UE.val]; ring
  | .inv a, l, h => by
    rw [xparPG] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h; exact xcoefPG_spec x ρ base ns _ hc
    · split at h
      · rename_i s ha
        obtain rfl := Option.some.inj h
        obtain ⟨ia1, ia2⟩ := xparPG_spec ns hns a [s] ha
        obtain ⟨h1, t1, h2⟩ := ia1 s (List.mem_singleton_self _)
        refine ⟨fun s' hs' ↦ ?_, ?_⟩
        · rw [List.mem_singleton.mp hs']; exact ⟨by simpa using h1, ME.inv t1, by simp [toMEpg, h2]⟩
        · rw [UE.val, ia2]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tvx,
            monoV_neg, mul_inv, UE.val]
      · cases h
  | .root n a, l, h => by
    rw [xparPG] at h; split_ifs at h with hr
    obtain rfl := Option.some.inj h; exact xcoefPG_spec x ρ base ns _ (by simp [toMEpg, hr])
  | .exp a, l, h => by
    rw [xparPG] at h; split_ifs at h with hb
    · obtain rfl := Option.some.inj h; exact xcoefPG_spec x ρ base ns _ (by simp [toMEpg, hb])
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := uvec_spec ρ ns _ u hu
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [List.mem_singleton.mp hs]; exact ⟨h1, ME.cst 1, rfl⟩
    · simp [tvx, h2, UE.val]
  | .log a, l, h => by
    rw [xparPG] at h; split_ifs at h with hb
    obtain rfl := Option.some.inj h; exact xcoefPG_spec x ρ base ns _ (by simp [toMEpg, hb])
  | .atan a, l, h => by
    rw [xparPG] at h; split_ifs at h with hb
    obtain rfl := Option.some.inj h; exact xcoefPG_spec x ρ base ns _ (by simp [toMEpg, hb])

lemma insXPG_spec (ns : List UE) (s : XT) (hs : XOKPG base ns s) :
    ∀ l : List XT, (∀ t ∈ l, XOKPG base ns t) → (l.map Prod.fst).Nodup →
      (∀ t ∈ insX s l, XOKPG base ns t) ∧ ((insX s l).map Prod.fst).Nodup ∧
      ((insX s l).map (tvx x ρ ns)).sum = tvx x ρ ns s + (l.map (tvx x ρ ns)).sum ∧
      ∀ k ∈ (insX s l).map Prod.fst, k ∈ l.map Prod.fst ∨ k = s.1
  | [], _, _ =>
    ⟨by simpa [insX] using hs, by simp [insX], by simp [insX], by simp [insX]⟩
  | t :: l, hl, hnd => by
    have ht := hl t (List.mem_cons_self ..)
    by_cases hts : t.1 = s.1
    · simp only [insX, if_pos hts]
      refine ⟨fun r hr ↦ ?_, by simpa only [List.map_cons] using hnd, ?_,
        fun k hk ↦ Or.inl (by simpa only [List.map_cons] using hk)⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · obtain ⟨h1, t1, h2⟩ := ht
          obtain ⟨-, t2, h4⟩ := hs
          exact ⟨h1, ME.add t1 t2, by simp [toMEpg, h2, h4]⟩
        · exact hl r (List.mem_cons_of_mem _ hr)
      · simp only [List.map_cons, List.sum_cons, tvx, UE.val, hts]; ring
    · simp only [insX, if_neg hts]
      obtain ⟨i1, i2, i3, i4⟩ := insXPG_spec ns s hs l
        (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr))
        (List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)).2
      have hnd' := List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
      refine ⟨fun r hr ↦ ?_, ?_, ?_, fun k hk ↦ ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ht
        · exact i1 r hr
      · rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, i2⟩
        rcases i4 _ hm with h | h
        · exact hnd'.1 h
        · exact hts h
      · simp only [List.map_cons, List.sum_cons, i3]; ring
      · rw [List.map_cons] at hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl (List.mem_cons_self ..)
        · rcases i4 k hk with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h

lemma grpXPG_spec (ns : List UE) : ∀ l : List XT, (∀ t ∈ l, XOKPG base ns t) →
    (∀ t ∈ grpX l, XOKPG base ns t) ∧ ((grpX l).map Prod.fst).Nodup ∧
      ((grpX l).map (tvx x ρ ns)).sum = (l.map (tvx x ρ ns)).sum
  | [], _ => by simp [grpX]
  | s :: l, hl => by
    obtain ⟨g1, g2, g3⟩ := grpXPG_spec ns l fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
    obtain ⟨i1, i2, i3, -⟩ := insXPG_spec x ρ base ns s (hl s (List.mem_cons_self ..)) (grpX l)
      g1 g2
    refine ⟨i1, i2, ?_⟩
    simp only [grpX, i3, g3, List.map_cons, List.sum_cons]

end ValPG

/-! ### Polynomial-in-`base` over `NFC.NF f(x)` reader (`xpgRdV`) & term deciders -/

section DecPG

variable (f : CPoly ℚ) [Fact (Irreducible (toPoly f))]

/-- Polynomial in `base` (`exp`, `log`, or `atan`) over `(NFC.NF f)(x)`. -/
def xpgRdV (base : UE) : UE → Option (List (CPoly (NFC.NF f)) × CPoly (NFC.NF f))
  | .x => some ([[0, 1]], [1])
  | .cst q => some ([[((q : ℚ) : NFC.NF f)]], [1])
  | .add a b => (xpgRdV base a).bind fun u ↦ (xpgRdV base b).map fun w ↦
      (addV (smulV w.2 u.1) (smulV u.2 w.1), CPoly.mul u.2 w.2)
  | .mul a b => (xpgRdV base a).bind fun u ↦ (xpgRdV base b).map fun w ↦
      (mulV u.1 w.1, CPoly.mul u.2 w.2)
  | .neg a => (xpgRdV base a).map fun u ↦ (negV u.1, u.2)
  | .inv a => (xpgRdV base a).bind fun u ↦
      match u.1 with
      | [n0] => if isZero n0 then none else some ([u.2], n0)
      | _ => none
  | .root n a => if UE.root n a = UT.kap then some ([[NFC.mk f [0, 1]]], [1]) else none
  | .exp a => if UE.exp a = base then some ([[], [1]], [1]) else none
  | .log a => if UE.log a = base then some ([[], [1]], [1]) else none
  | .atan a => if UE.atan a = base then some ([[], [1]], [1]) else none

lemma xpgRdV_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (base : UE) (ι : NFC.NF f →+* E)
    (hι : ι (NFC.mk f [0, 1]) = ρ UT.kap)
    (hinj : ∀ P : (NFC.NF f)[X], eval₂ ι x P = 0 → P = 0) :
    ∀ (e : UE) (w : List (CPoly (NFC.NF f)) × CPoly (NFC.NF f)), xpgRdV f base e = some w →
      toPoly w.2 ≠ 0 ∧ UE.val x ρ e = evV ι x (ρ base) w.1 / eval₂ ι x (toPoly w.2)
  | .x, w, h => by
    obtain rfl := Option.some.inj h
    exact ⟨by simp [CPoly.toPoly], by simp [UE.val, evV, Differential.XB.hsum, CPoly.toPoly]⟩
  | .cst _, w, h => by
    obtain rfl := Option.some.inj h
    exact ⟨by simp [CPoly.toPoly], by simp [UE.val, evV, Differential.XB.hsum, CPoly.toPoly]⟩
  | .add a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hu0, hua⟩ := xpgRdV_val x ρ base ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := xpgRdV_val x ρ base ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, evV_add, evV_smul, evV_smul, toPoly_mul, eval₂_mul]
    field_simp
  | .mul a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hu0, hua⟩ := xpgRdV_val x ρ base ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := xpgRdV_val x ρ base ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, evV_mul, toPoly_mul, eval₂_mul]
    field_simp
  | .neg a, w, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hu0, hua⟩ := xpgRdV_val x ρ base ι hι hinj a u hu
    exact ⟨hu0, by rw [UE.val, hua, evV_neg, neg_div]⟩
  | .inv a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hua⟩ := xpgRdV_val x ρ base ι hι hinj a u hu
    split at h
    · rename_i n0 hn0
      split_ifs at h with hz
      obtain rfl := Option.some.inj h
      have hn : toPoly n0 ≠ 0 := fun h0 ↦ hz ((CPoly.isZero_iff _).mpr h0)
      refine ⟨hn, ?_⟩
      rw [UE.val, hua, hn0]
      simp only [evV_cons, evV_nil, mul_zero, add_zero]
      rw [inv_div]
    · cases h
  | .root n a, w, h => by
    unfold xpgRdV at h; split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [UE.val, hr, ← hι]; simp [evV, Differential.XB.hsum, CPoly.toPoly]
  | .exp a, w, h => by
    unfold xpgRdV at h; split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [UE.val, hr]; simp [evV, Differential.XB.hsum, CPoly.toPoly]
  | .log a, w, h => by
    unfold xpgRdV at h; split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [UE.val, hr]; simp [evV, Differential.XB.hsum, CPoly.toPoly]
  | .atan a, w, h => by
    unfold xpgRdV at h; split_ifs at h with hr
    obtain rfl := Option.some.inj h
    refine ⟨by simp [CPoly.toPoly], ?_⟩
    rw [UE.val, hr]; simp [evV, Differential.XB.hsum, CPoly.toPoly]

def termDecPG (En Ed : CPoly (NFC.NF f)) (base : UE) (ps : List (CPoly (NFC.NF f))) (s : XT) :
    Option Bool :=
  (toMEpg base s.2).bind fun t ↦ gDecL f En Ed ps s.1 (ME.mul t (ME.atom 2))

def zDecPG (En Ed : CPoly (NFC.NF f)) (base : UE) (ps : List (CPoly (NFC.NF f))) (c : UE) :
    Option Bool :=
  (toMEpg base c).bind fun t ↦ (units ps.length).findSome? fun u ↦ gDecL f En Ed ps u t

def decTPG (En Ed : CPoly (NFC.NF f)) (base : UE) (ps : List (CPoly (NFC.NF f))) (s : XT) :
    Option Bool :=
  if zeroCh f ps s then zDecPG f En Ed base ps s.2 else termDecPG f En Ed base ps s

def uncPG (dT : XT → Option Bool) (En Ed : CPoly (NFC.NF f)) (base : UE)
    (ps : List (CPoly (NFC.NF f))) (s t : XT) : Bool :=
  match xpgRdV f base s.2, xpgRdV f base t.2 with
  | some us, some wt =>
    uncLn f dT En Ed (CPoly.deriv (qcomb ps s.1)) s t us wt
      (max us.1.length wt.1.length - 1)
  | _, _ => false

def candPG (k : Bool) (En Ed : CPoly (NFC.NF f)) (base : UE) (ps : List (CPoly (NFC.NF f)))
    (s t : XT) : List (ℚ × ℚ) :=
  if k && decide ((trim (CPoly.sub (qcomb ps t.1) (qcomb ps s.1))).length = 1) then
    candE base s t ++
      match xpgRdV f base s.2, xpgRdV f base t.2 with
      | some us, some wt =>
        (((CPoly.prdeRationalG (CPoly.deriv (qcomb ps s.1)) [1]
          (CPoly.mul (us.1.getD (max us.1.length wt.1.length - 1) []) wt.2)
          (CPoly.mul (wt.1.getD (max us.1.length wt.1.length - 1) []) us.2)
          (CPoly.mul us.2 wt.2)).map fun cy ↦
            (cy.1.1.getD 0 0, cy.1.1.getD 1 0)).toList).filter (fun pq ↦ !decide (pq = (0, 0))) ++
        cand2L f En Ed (CPoly.deriv (qcomb ps s.1)) us wt (max us.1.length wt.1.length - 1)
      | _, _ => []
  else []

end DecPG

/-! ### Main deciders over `ℚ(i)(x)(primNode isA u)` -/

/-- **Sums of exponentials of polynomials over `ℚ(i)(x)(primNode isA u)`, the rational primitive
given** (`isA = false` for `log u`, `isA = true` for `atan u`). -/
def xpgFor (isA : Bool) (u e : UE) : Option Bool :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    let base := primNode isA u
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = base) ||
          decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) && decide (base ∈ e.nodes) then
      (primED isA u).bind fun ED ↦
        let Iη := CPoly.integrateRational ED.1 ED.2
        if primChk isA u ED.1 ED.2 && !isZero ED.2 &&
            CPoly.rationalCheck ED.1 ED.2 Iη && !CPoly.isZero Iη.r then
          (polys fIae (expNodes e)).bind fun ps ↦
            (xparPG base (expNodes e) e).bind fun l ↦
              clsAns fIae ps ((grpX l).map fun s ↦
                (s, decTPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps s))
        else none
    else none
  else none

def xpgDecide (e : UE) : Option Bool :=
  match primNodes e with
  | [(isA, u)] => xpgFor isA u e
  | _ => none

/-- **Two terms of one character over `ℚ(i)(x)(primNode isA u)`.** -/
def xpgPairForG (F : Finder) (k : Bool) (isA : Bool) (u e : UE) : Option (Option UE) :=
  if hf : Kron.irredQ fIae = true then
    haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
    let base := primNode isA u
    if e.nodes.all (fun s ↦ decide (s = UT.kap) || decide (s = base) ||
          decide (s ∈ expNodes e)) &&
        decide (UT.kap ∈ e.nodes) && decide (base ∈ e.nodes) then
      (primED isA u).bind fun ED ↦
        let Iη := CPoly.integrateRational ED.1 ED.2
        if primChk isA u ED.1 ED.2 && !isZero ED.2 &&
            CPoly.rationalCheck ED.1 ED.2 Iη && !CPoly.isZero Iη.r then
          (polys fIae (expNodes e)).bind fun ps ↦
            (xparPG base (expNodes e) e).bind fun l ↦
              F (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
                (fun c c' ↦ !sameCh fIae ps c c')
                (decTPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps)
                (candPG fIae k (castNF fIae ED.1) (castNF fIae ED.2) base ps)
                (uncPG fIae (decTPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps)
                  (castNF fIae ED.1) (castNF fIae ED.2) base ps) (expNodes e) (grpX l)
        else none
    else none
  else none

def xpgPairG (F : Finder) (k : Bool) (e : UE) : Option (Option UE) :=
  match primNodes e with
  | [(isA, u)] => xpgPairForG F k isA u e
  | _ => none

def xpgPair (k : Bool) (e : UE) : Option (Option UE) := xpgPairG pairFind k e

def xpgDecideU (e : UE) : Option Bool :=
  match xpgPair false e with
  | some none => some false
  | _ => none

/-- Combined `UOK` decider (`xpgDecide` + `xpgDecideU`) for exponential sums over general rational
primitives `log(P(x))` and `atan(u(x))`. -/
def xpgAllDecide (e : UE) : Option Bool :=
  (xpgDecide e).orElse fun _ ↦ xpgDecideU e

/-- Real exponential sums over `ℚ(x)(log P(x))` or `ℚ(x)(atan u(x))` (no trig nodes). -/
def xpgDecideR (e : UE) : Option Bool :=
  if xcount e ≤ 256 then runReal xpgAllDecide e else none

/-- Trigonometric & exponential sums over `log(P(x))` or `atan(u(x))` (`TOK`). -/
def tDecideXPG (bs : List UE) (e : UTN) : Option Bool :=
  if xcount (e.read bs) ≤ 256 then runTrigN xpgAllDecide bs e else none

/-- Conditional `runTrigNK` pair witness over `log(P(x))` or `atan(u(x))`. -/
def tDecideXPGK (bs : List UE) (e : UTN) : Option (Option UE) :=
  if xcount (e.read bs) ≤ 256 then runTrigNK (xpgPair true) bs e else none

section SpecPG

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
theorem xpgFor_spec (isA : Bool) (u e : UE) (ans : Bool) (h : xpgFor isA u e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpgFor at h
  dsimp only at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  set base := primNode isA u
  rw [Bool.and_eq_true, Bool.and_eq_true] at hN
  obtain ⟨⟨hnodes0, hκm⟩, hbm⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : base ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨ED, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨hpc, hEd⟩, hcη⟩, hη0⟩ := hchk
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = expNodes e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hps hl
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = base ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, expNodes, List.mem_dedup] at hN
    exact (List.mem_filter.mp hN).1
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; push_cast at hκn; linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ base := ⟨_, rfl⟩
  have hpd : v′ = aeval x (toPoly ED.1) / aeval x (toPoly ED.2) := by
    rw [hvdef]
    exact prim_deriv isA u ED.1 ED.2 hpc hC x ρ hx e hR hbm
  have hvι : v′ = eval₂ ι x (toPoly (castNF fIae ED.1)) /
      eval₂ ι x (toPoly (castNF fIae ED.2)) := by
    rw [eval₂_castNF, eval₂_castNF]; exact hpd
  have hpm := polys_mem fIae x ρ ι hιg ns ps hps
  have hlin := polys_lin fIae x ρ ι hιg hιc hx ns ps hps
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      (ρ N)′ = eval₂ ι x (derivative Q) * ρ N := fun N hN ↦ by
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, toPoly p, by rw [h1, hv, deriv_eval₂_const ι hιc x hx]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by rw [hgsdef, gsOf, List.map_map]; rfl
  have hgsP : Differential.XP.GenP x gs := by
    intro g hg
    rw [hgsdef] at hg
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    refine ⟨h2, h1, ?_, UE.val x ρ a, ?_, rfl⟩
    · show (UE.val x ρ a)′ ∈ _
      rw [hv, deriv_eval₂_const ι hιc x hx]; exact eval₂_mem_PX ι hιc x _
    · rw [hv]; exact eval₂_mem_PX ι hιc x _
  have hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := fun g hg ↦
    ⟨(hgsP g hg).1, (hgsP g hg).2.1⟩
  have gen : ∀ z : E, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : E | c′ = 0}) := by
    intro z
    refine Subfield.closure_le.mpr ?_ (hG z)
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0; rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · exact Subfield.subset_closure (Or.inr hκ')
      · rw [← hvdef]; exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · refine Subfield.subset_closure (Or.inl (Or.inr (Or.inr ?_)))
        rw [hgs1]; exact List.mem_map_of_mem hs'
  have genT : ∀ t : E, ∀ z : E, z ∈ adjoin Kc (({x, v, t} : Set E) ∪ {u | u ∈ ns.map ρ}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]; exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]; exact subset_adjoin Kc _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_map_of_mem hs'))
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      u′ = eval₂ ι x (derivative Q) * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu; exact hnode N hN
  obtain ⟨x1, x2⟩ := xparPG_spec x ρ base ns hns0 e l hl
  obtain ⟨g1, g2, g3⟩ := grpXPG_spec x ρ base ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have htv : ∀ s : XT, Differential.XP.termVal' gs (s.1, UE.val x ρ s.2) = tvx x ρ ns s :=
    fun s ↦ by rw [Differential.XP.termVal', tvx, hgsdef, mono_gsOf]
  have hchar : ∀ c : List ℤ, Differential.lin gs c =
      eval₂ ι x (toPoly (CPoly.deriv (qcomb ps c))) := fun c ↦ by
    rw [hgsdef, hlin c, toPoly_deriv]
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]; exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      eval₂ ι x (derivative (toPoly (qcomb ps c))) * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlin]
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEpg base c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c :=
    fun c t _ ht ↦ by rw [hvdef]; exact toMEpg_val x ρ base _ rfl rfl hιg c t ht
  have hGD : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      gDecL fIae (castNF fIae ED.1) (castNF fIae ED.2) ps c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold gDecL at hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expPrim_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) _ _ _ (qcomb ps c) (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι (hmd c) (hm0 c) (ns.map ρ) hts
      (genT _) t
  have hZ : ∀ (c : UE) (bz : Bool),
      zDecPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecPG at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨w, -, hw⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGD w t bz hw
    rw [hvc c t _ ht] at key; exact key
  have hT : ∀ s ∈ l', ∀ b' : Bool,
      decTPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s _ b' hb'
    unfold decTPG at hb'
    split_ifs at hb' with hz
    · have hz' : derivative (toPoly (qcomb ps s.1)) = 0 := by
        rw [← toPoly_deriv]; exact (CPoly.isZero_iff _).mp hz
      have hK' : (Differential.mono gs s.1)′ = 0 := by rw [hmd, hz', eval₂_zero, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecPG at hb'
      obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
      have key := hGD s.1 (ME.mul t (ME.atom 2)) b' hb'
      have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
          (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
        rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]; rfl
      rw [hv'] at key; exact key
  obtain ⟨dT, hdT⟩ : ∃ dT : XT → Option Bool,
      dT = decTPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps := ⟨_, rfl⟩
  rw [← hdT] at h hT
  have hds : ∀ s ∈ l', (s, dT s) ∈ l'.map fun s ↦ (s, dT s) :=
    fun s hs ↦ List.mem_map.mpr ⟨s, hs, rfl⟩
  unfold clsAns at h
  split_ifs at h with hall hbt hany
  · obtain rfl := Option.some.inj h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rw [hvale]
    refine hei_list_sum _ l' fun s hs ↦ ?_
    have h1 := List.all_eq_true.mp hbt _ (hds s hs)
    rw [beq_iff_eq] at h1
    exact (hT s hs true h1).mpr rfl
  · obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
    exfalso
    obtain ⟨sd, hsd, hs'⟩ := List.any_eq_true.mp hany
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsd
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs'
    obtain ⟨⟨hsd', hsz⟩, hsing⟩ := hs'
    have hsz' : Differential.lin gs s.1 ≠ 0 := by
      rw [hchar]; intro h0
      have h1 := eval₂_x_inj ι hιc x hx _ h0
      rw [zeroCh, (CPoly.isZero_iff _).mpr h1] at hsz; cases hsz
    have hmain := Differential.XB.hei_term_of_class (Differential.XB.RXV x v)
      (fun c hc ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc)))
      gs hgs2
      (fun G c1 c2 w hw hw0 hEG ↦
        Differential.XB.hasElementaryIntegral_term_of_sum_primBase x hx v ED.1 ED.2
          (CPoly.integrateRational ED.1 ED.2) hcη hη0 hpd gs hgsP gen G c2 c1 w hw hw0 hEG)
      (l'.map fun s : XT ↦ (s.1, UE.val x ρ s.2))
      (fun q hq ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        obtain ⟨-, t, ht⟩ := g1 s' hs'
        rw [hvdef]; exact toMEpg_RXV x ρ base hκ' s'.2 t ht)
      (by rw [List.map_map]; exact g2)
      (s.1, UE.val x ρ s.2) (List.mem_map.mpr ⟨s, hs, rfl⟩) hsz'
      (fun q hq hne hc ↦ by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hq
        rw [htv]
        have h1 := List.all_eq_true.mp hsing _ (hds s' hs')
        rw [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with h1 | h1
        · exfalso
          rw [otherCh, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
          rcases h1 with h1 | h1
          · have := List.inj_on_of_nodup_map g2 hs' hs h1
            rw [this] at hne; exact hne rfl
          · simp only at hc
            rw [hchar, hchar] at hc
            have h2 : eval₂ ι x (toPoly (CPoly.sub (CPoly.deriv (qcomb ps s'.1))
                (CPoly.deriv (qcomb ps s.1)))) = 0 := by
              rw [toPoly_sub, eval₂_sub, hc, sub_self]
            have h3 := eval₂_x_inj ι hιc x hx _ h2
            rw [(CPoly.isZero_iff _).mpr h3] at h1; cases h1
        · exact (hT s' hs' true h1).mpr rfl)
      (by
        rw [List.map_map]
        have h1 : (l'.map (Differential.XP.termVal' gs ∘ fun s : XT ↦ (s.1, UE.val x ρ s.2))) =
            l'.map (tvx x ρ ns) := List.map_congr_left fun s' _ ↦ htv s'
        rw [h1, ← hvale]; exact hE)
    rw [htv] at hmain
    have := (hT s hs false hsd').mp hmain
    cases this

theorem xpgDecide_spec (e : UE) (ans : Bool) (h : xpgDecide e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpgDecide at h
  split at h
  · exact xpgFor_spec _ _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem xpgDecide_ok : UOK xpgDecide :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xpgDecide_spec e₀ ans h hC hconst x ρ hx hR hG

set_option maxHeartbeats 6400000 in
theorem xpgPairForG_spec (F : Finder) (hF : FindOK F) (k : Bool) (isA : Bool) (u e : UE)
    (r : Option UE) (h : xpgPairForG F k isA u e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpgPairForG at h
  dsimp only at h
  split_ifs at h with hf hN
  haveI : Fact (Irreducible (toPoly fIae)) := ⟨Kron.irredQ_sound fIae hf⟩
  set base := primNode isA u
  rw [Bool.and_eq_true, Bool.and_eq_true] at hN
  obtain ⟨⟨hnodes0, hκm⟩, hbm⟩ := hN
  have hκm : UT.kap ∈ e.nodes := of_decide_eq_true hκm
  have hbm : base ∈ e.nodes := of_decide_eq_true hbm
  obtain ⟨ED, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨hpc, hEd⟩, hcη⟩, hη0⟩ := hchk
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns, hnsdef⟩ : ∃ ns : List UE, ns = expNodes e := ⟨_, rfl⟩
  rw [← hnsdef] at hnodes0 hps hl
  have hnodes : ∀ s ∈ e.nodes, s = UT.kap ∨ s = base ∨ s ∈ ns := fun s hs ↦ by
    have h1 := List.all_eq_true.mp hnodes0 s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    tauto
  have hnsm : ∀ N ∈ ns, N ∈ e.nodes := fun N hN ↦ by
    rw [hnsdef, expNodes, List.mem_dedup] at hN
    exact (List.mem_filter.mp hN).1
  have hκn : ρ UT.kap ^ 2 = ((-1 : ℚ) : E) := hR.1 2 (.cst (-1)) hκm
  have hκ' : (ρ UT.kap)′ = 0 := kappa_deriv 2 (by norm_num) (-1) _ hκn
  have hroot : aeval (ρ UT.kap) (toPoly fIae) = 0 := by
    simp [fIae, CPoly.toPoly]; push_cast at hκn; linear_combination hκn
  obtain ⟨ι, hιdef⟩ : ∃ ι : NFC.NF fIae →+* E, ι = nfHom fIae (ρ UT.kap) hroot := ⟨_, rfl⟩
  have hιg : ι (NFC.mk fIae [0, 1]) = ρ UT.kap := by rw [hιdef]; exact nfHom_gen fIae _ hroot
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact nfHom_deriv fIae _ hroot hκ' r
  letI : Differential (NFC.NF fIae) := ⟨0⟩
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = ρ base := ⟨_, rfl⟩
  have hpd : v′ = aeval x (toPoly ED.1) / aeval x (toPoly ED.2) := by
    rw [hvdef]; exact prim_deriv isA u ED.1 ED.2 hpc hC x ρ hx e hR hbm
  have hEd0 : P x ED.2 ≠ 0 := P_ne_zero hC x hx _ hEd
  have hvι : v′ = eval₂ ι x (toPoly (castNF fIae ED.1)) /
      eval₂ ι x (toPoly (castNF fIae ED.2)) := by
    rw [eval₂_castNF, eval₂_castNF]; exact hpd
  have hpm := polys_mem fIae x ρ ι hιg ns ps hps
  have hlin := polys_lin fIae x ρ ι hιg hιc hx ns ps hps
  have hnode : ∀ N ∈ ns, ρ N ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      (ρ N)′ = eval₂ ι x (derivative Q) * ρ N := fun N hN ↦ by
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    exact ⟨h2, toPoly p, by rw [h1, hv, deriv_eval₂_const ι hιc x hx]⟩
  have hns0 : ∀ N ∈ ns, ρ N ≠ 0 := fun N hN ↦ (hnode N hN).1
  obtain ⟨gs, hgsdef⟩ : ∃ gs : List (E × E), gs = gsOf x ρ ns := ⟨_, rfl⟩
  have hgs1 : gs.map Prod.fst = ns.map ρ := by rw [hgsdef, gsOf, List.map_map]; rfl
  have hgsP : Differential.XP.GenP x gs := by
    intro g hg
    rw [hgsdef] at hg
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hg
    obtain ⟨a, p, rfl, hv⟩ := hpm N hN
    obtain ⟨h1, h2⟩ := hR.2.1 a (hnsm _ hN)
    refine ⟨h2, h1, ?_, UE.val x ρ a, ?_, rfl⟩
    · show (UE.val x ρ a)′ ∈ _
      rw [hv, deriv_eval₂_const ι hιc x hx]; exact eval₂_mem_PX ι hιc x _
    · rw [hv]; exact eval₂_mem_PX ι hιc x _
  have hgs2 : ∀ g ∈ gs, g.1 ≠ 0 ∧ g.1′ = g.2 * g.1 := fun g hg ↦
    ⟨(hgsP g hg).1, (hgsP g hg).2.1⟩
  have gen : ∀ z : E, z ∈ Subfield.closure
      (insert x (insert v {t | t ∈ gs.map Prod.fst}) ∪ {c : E | c′ = 0}) := by
    intro z
    refine Subfield.closure_le.mpr ?_ (hG z)
    rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      show (algebraMap Kc E k)′ = 0; rw [deriv_algebraMap, hC, map_zero]
    · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · exact Subfield.subset_closure (Or.inr hκ')
      · rw [← hvdef]; exact Subfield.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
      · refine Subfield.subset_closure (Or.inl (Or.inr (Or.inr ?_)))
        rw [hgs1]; exact List.mem_map_of_mem hs'
  have genT : ∀ t : E, ∀ z : E, z ∈ adjoin Kc (({x, v, t} : Set E) ∪ {u | u ∈ ns.map ρ}) := by
    intro t z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨s, hs, rfl⟩)
    · exact subset_adjoin Kc _ (Or.inl (Or.inl rfl))
    · rcases hnodes s hs with rfl | rfl | hs'
      · obtain ⟨k, hk⟩ := hconst _ hκ'
        rw [← hk]; exact IntermediateField.algebraMap_mem _ k
      · rw [← hvdef]; exact subset_adjoin Kc _ (Or.inl (Or.inr (Or.inl rfl)))
      · exact subset_adjoin Kc _ (Or.inr (List.mem_map_of_mem hs'))
  have hts : ∀ u ∈ ns.map ρ, u ≠ 0 ∧ ∃ Q : (NFC.NF fIae)[X],
      u′ = eval₂ ι x (derivative Q) * u := fun u hu ↦ by
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu; exact hnode N hN
  obtain ⟨x1, x2⟩ := xparPG_spec x ρ base ns hns0 e l hl
  obtain ⟨g1, g2, g3⟩ := grpXPG_spec x ρ base ns l x1
  obtain ⟨l', hl'def⟩ : ∃ l' : List XT, l' = grpX l := ⟨_, rfl⟩
  rw [← hl'def] at g1 g2 g3 h
  have hvale : UE.val x ρ e = (l'.map (tvx x ρ ns)).sum := by rw [x2, g3]
  have hchar : ∀ c : List ℤ, Differential.lin gs c =
      eval₂ ι x (toPoly (CPoly.deriv (qcomb ps c))) := fun c ↦ by
    rw [hgsdef, hlin c, toPoly_deriv]
  have hm0 : ∀ c : List ℤ, Differential.mono gs c ≠ 0 := fun c ↦ by
    rw [hgsdef, mono_gsOf]; exact monoV_ne_zero _ _ fun u hu ↦ (hts u hu).1
  have hmd : ∀ c : List ℤ, (Differential.mono gs c)′ =
      eval₂ ι x (derivative (toPoly (qcomb ps c))) * Differential.mono gs c := fun c ↦ by
    rw [Differential.XP.mono_deriv' gs c hgs2, hgsdef, hlin]
  have hvc : ∀ (c : UE) (t : ME) (t₂ : E), toMEpg base c = some t →
      t.ev (Tower.envEE ι x v t₂ (fun _ ↦ NFC.mk fIae [0, 1])) = UE.val x ρ c :=
    fun c t _ ht ↦ by rw [hvdef]; exact toMEpg_val x ρ base _ rfl rfl hιg c t ht
  have hGD : ∀ (c : List ℤ) (t : ME) (b' : Bool),
      gDecL fIae (castNF fIae ED.1) (castNF fIae ED.2) ps c t = some b' →
      (HasElementaryIntegral (t.ev (Tower.envEE ι x v (Differential.mono gs c)
        (fun _ ↦ NFC.mk fIae [0, 1]))) ↔ b' = true) := by
    intro c t b' hb'
    unfold gDecL at hb'
    split_ifs at hb' with hcert
    obtain rfl := Option.some.inj hb'
    exact Tower.decide3_expPrim_exps (R := NFC.NF fIae) (Kc := Kc) (E := E)
      (fun _ ↦ rfl) _ _ _ (qcomb ps c) (fun _ ↦ NFC.mk fIae [0, 1]) hcert
      hC hconst ι x v (Differential.mono gs c) hιc hx hvι (hmd c) (hm0 c) (ns.map ρ) hts
      (genT _) t
  have hZ : ∀ (c : UE) (bz : Bool),
      zDecPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps c = some bz →
      (HasElementaryIntegral (UE.val x ρ c) ↔ bz = true) := by
    intro c bz hbz
    unfold zDecPG at hbz
    obtain ⟨t, ht, hbz⟩ := Option.bind_eq_some_iff.mp hbz
    obtain ⟨w, -, hw⟩ := List.exists_of_findSome?_eq_some hbz
    have key := hGD w t bz hw
    rw [hvc c t _ ht] at key; exact key
  have hT : ∀ (s : XT) (b' : Bool),
      decTPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps s = some b' →
      (HasElementaryIntegral (tvx x ρ ns s) ↔ b' = true) := by
    intro s b' hb'
    unfold decTPG at hb'
    split_ifs at hb' with hz
    · have hz' : derivative (toPoly (qcomb ps s.1)) = 0 := by
        rw [← toPoly_deriv]; exact (CPoly.isZero_iff _).mp hz
      have hK' : (Differential.mono gs s.1)′ = 0 := by rw [hmd, hz', eval₂_zero, zero_mul]
      have hval : tvx x ρ ns s = Differential.mono gs s.1 * UE.val x ρ s.2 := by
        rw [tvx, hgsdef, mono_gsOf, mul_comm]
      rw [hval, ← hZ s.2 b' hb']
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_mul _ hK'⟩
      have h3 := h1.const_mul (Differential.mono gs s.1)⁻¹ (by
        rw [Derivation.leibniz_inv, hK', smul_zero])
      rwa [← mul_assoc, inv_mul_cancel₀ (hm0 s.1), one_mul] at h3
    · unfold termDecPG at hb'
      obtain ⟨t, ht, hb'⟩ := Option.bind_eq_some_iff.mp hb'
      have key := hGD s.1 (ME.mul t (ME.atom 2)) b' hb'
      have hv' : (ME.mul t (ME.atom 2)).ev (Tower.envEE ι x v (Differential.mono gs s.1)
          (fun _ ↦ NFC.mk fIae [0, 1])) = tvx x ρ ns s := by
        rw [ME.ev, hvc s.2 t _ ht, tvx, hgsdef, mono_gsOf]; rfl
      rw [hv'] at key; exact key
  have hinj : ∀ P : (NFC.NF fIae)[X], eval₂ ι x P = 0 → P = 0 := eval₂_x_inj ι hιc x hx
  have hsm : ∀ c c' : List ℤ, sameCh fIae ps c c' = true ↔
      Differential.lin gs c = Differential.lin gs c' := fun c c' ↦ by
    rw [hchar, hchar, sameCh, CPoly.isZero_iff, toPoly_sub]
    constructor
    · intro h1; rw [sub_eq_zero.mp h1]
    · intro h1
      refine sub_eq_zero.mpr (sub_eq_zero.mp (hinj _ ?_))
      rw [eval₂_sub, h1, sub_self]
  have hcoefR : ∀ s ∈ l', UE.val x ρ s.2 ∈ Differential.XB.RXV x v := fun s hs ↦ by
    obtain ⟨-, t, ht⟩ := g1 s hs
    rw [hvdef]; exact toMEpg_RXV x ρ base hκ' s.2 t ht
  have hSc : ∀ c : E, c′ = 0 → c ∈ Differential.XB.RXV x v := fun c hc ↦
    Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc))
  subst hgsdef
  rw [← hnsdef] at h
  refine hF E x ρ ns
    (fun N hN ↦ by obtain ⟨_, _, rfl, -⟩ := hpm N hN; rfl) hκ' hgs2 l' g2
    (Differential.XB.RXV x v) hSc hcoefR
    (fun G c1 c2 w hwG hw0 hEG ↦
      Differential.XB.hasElementaryIntegral_term_of_sum_primBase x hx v ED.1 ED.2
        (CPoly.integrateRational ED.1 ED.2) hcη hη0 hpd _ hgsP gen G c2 c1 w hwG hw0 hEG)
    (fun c ↦ !isZero (CPoly.deriv (qcomb ps c))) (sameCh fIae ps)
    (fun c c' ↦ !sameCh fIae ps c c')
    (fun s _ hnz h0 ↦ by
      rw [hchar] at h0; have h1 := (CPoly.isZero_iff _).mpr (hinj _ h0); simp [h1] at hnz)
    (fun s _ t _ h1 ↦ (hsm _ _).mp h1)
    (fun s _ t _ h1 h2 ↦ by simp [(hsm _ _).mpr h2] at h1)
    (decTPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps) hT
    (candPG fIae k (castNF fIae ED.1) (castNF fIae ED.2) base ps)
    (uncPG fIae (decTPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps)
      (castNF fIae ED.1) (castNF fIae ED.2) base ps) ?_
    e hvale r h hw
  intro s hs t ht hu hs0 K hK hE
  unfold uncPG at hu
  split at hu
  · rename_i us wt hus hwt
    obtain ⟨hu0, hua⟩ := xpgRdV_val fIae x ρ base ι hιg hinj s.2 us hus
    obtain ⟨hw0, hwa⟩ := xpgRdV_val fIae x ρ base ι hιg hinj t.2 wt hwt
    rw [← hvdef] at hua hwa
    obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = max us.1.length wt.1.length - 1 := ⟨_, rfl⟩
    rw [← hndef] at hu
    obtain ⟨E', iF, iD, iC, ψ, hψd, y, hy, heq⟩ :=
      Differential.XB.exists_rde_of_sum_primBase x hx v ED.1 ED.2
        (CPoly.integrateRational ED.1 ED.2) hcη hη0 hpd _ hgsP gen
        [(s.1, UE.val x ρ s.2 + K * UE.val x ρ t.2)]
        (fun p hp ↦ by
          rw [List.mem_singleton.mp hp]
          exact add_mem (hcoefR s hs) (mul_mem (hSc K hK) (hcoefR t ht)))
        (List.nodup_singleton _) (s.1, UE.val x ρ s.2 + K * UE.val x ρ t.2)
        (List.mem_singleton_self _) hs0
        (by
          rw [List.map_singleton, List.sum_singleton, Differential.XP.termVal', mono_gsOf]
          exact hE)
    have hev : ∀ P : (NFC.NF fIae)[X], ψ (eval₂ ι x P) = eval₂ (ψ.comp ι) (ψ x) P :=
      fun P ↦ Polynomial.hom_eval₂ P ι ψ x
    have hιc' : ∀ r, ((ψ.comp ι) r)′ = 0 := fun r ↦ by
      change (ψ (ι r))′ = 0; rw [hψd, hιc, map_zero]
    have hx' : (ψ x)′ = 1 := by rw [hψd, hx, map_one]
    have hinj' : ∀ P : (NFC.NF fIae)[X], eval₂ (ψ.comp ι) (ψ x) P = 0 → P = 0 :=
      eval₂_x_inj (ψ.comp ι) hιc' (ψ x) hx'
    have hu1 : eval₂ (ψ.comp ι) (ψ x) (toPoly us.2) ≠ 0 := fun h0 ↦ hu0 (hinj' _ h0)
    have hw1 : eval₂ (ψ.comp ι) (ψ x) (toPoly wt.2) ≠ 0 := fun h0 ↦ hw0 (hinj' _ h0)
    have hGn0 : toPoly (CPoly.deriv (qcomb ps s.1)) ≠ 0 := fun h0 ↦ hs0 (by
      rw [hchar, h0, eval₂_zero])
    have hK' : (ψ K)′ = 0 := by rw [hψd, hK, map_zero]
    have hPXm : ∀ P : (NFC.NF fIae)[X],
        eval₂ (ψ.comp ι) (ψ x) P ∈ Differential.Fl (ψ x) [] := fun P ↦
      Differential.XP.PX_le_Fl (ψ x) [] (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) P)
    have hvE_rat : (ψ v)′ = aeval (ψ x) (toPoly ED.1) / aeval (ψ x) (toPoly ED.2) := by
      have hma : ∀ Q : ℚ[X], ψ (aeval x Q) = aeval (ψ x) Q := fun Q ↦ by
        rw [aeval_def, Polynomial.hom_eval₂, aeval_def]; congr 1; exact RingHom.ext_rat _ _
      rw [hψd, hpd, map_div₀, hma, hma]
    simp only at heq
    rw [hchar, hua, hwa, map_add, map_mul, map_div₀, map_div₀, hev, hev, hev,
      evV_map, evV_map] at heq
    obtain ⟨cs, hcsdef⟩ : ∃ cs : List E', cs = lcomb (eval₂ (ψ.comp ι) (ψ x) (toPoly us.2))⁻¹
        (ψ K * (eval₂ (ψ.comp ι) (ψ x) (toPoly wt.2))⁻¹)
        (us.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q))
        (wt.1.map fun q ↦ eval₂ (ψ.comp ι) (ψ x) (toPoly q)) := ⟨_, rfl⟩
    have hcs : ∀ c ∈ cs, c ∈ Differential.Fl (ψ x) [] := by
      rw [hcsdef]
      refine mem_lcomb _ _ _ (inv_mem (hPXm _))
        (mul_mem (Differential.const_mem_Fl (ψ x) [] hK') (inv_mem (hPXm _))) _ _ ?_ ?_
      · intro c hc; obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact hPXm _
      · intro c hc; obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact hPXm _
    have hlen : cs.length ≤ n + 1 := by
      rw [hcsdef, length_lcomb, List.length_map, List.length_map, hndef]; omega
    have hsum : y′ + eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) * y =
        Differential.XB.hsum (ψ v) cs := by
      rw [heq, hcsdef, hsum_lcomb]; simp only [evV]; ring
    have hD0 : toPoly (CPoly.mul us.2 wt.2) ≠ 0 := by
      rw [toPoly_mul]; exact mul_ne_zero hu0 hw0
    have hpar : ∀ A₀ A₁ D : CPoly (NFC.NF fIae), toPoly D ≠ 0 →
        parNo fIae (decTPG fIae (castNF fIae ED.1) (castNF fIae ED.2) base ps)
          (CPoly.deriv (qcomb ps s.1)) s t A₀ A₁ D = true →
        ∀ z ∈ Differential.Fl (ψ x) [],
          z′ + eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) * z =
            eval₂ (ψ.comp ι) (ψ x) (toPoly A₀) / eval₂ (ψ.comp ι) (ψ x) (toPoly D) +
              ψ K * (eval₂ (ψ.comp ι) (ψ x) (toPoly A₁) /
                eval₂ (ψ.comp ι) (ψ x) (toPoly D)) → False := by
      intro A₀ A₁ D hD0' hp z hz heqA
      unfold parNo at hp
      split at hp
      · rename_i hnone
        exact Differential.XB.no_rde_of_prde (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hGn0 hD0' hnone
          (ψ K) z hK' hz heqA
      · rename_i cy hcy
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        obtain ⟨⟨hA1, hcrep⟩, hdN⟩ := hp
        have hKc := Differential.XB.prde_const_unique (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hGn0
          hD0' cy.1 cy.2 hcy (Option.isNone_iff_eq_none.mp hA1) (ψ K) z hK' hz heqA
        have hK2 : K = -ι cy.1 := ψ.injective (by rw [hKc, map_neg]; rfl)
        have hιcy : ι cy.1 = UE.val x ρ (cstU (cy.1.1.getD 0 0) (cy.1.1.getD 1 0)) := by
          conv_lhs => rw [hcrep]
          rw [map_add, map_mul, map_ratCast, map_ratCast, hιg]; rfl
        have h1 : tvx x ρ ns
            (s.1, .add s.2 (.neg (.mul (cstU (cy.1.1.getD 0 0) (cy.1.1.getD 1 0)) t.2))) =
            (UE.val x ρ s.2 + K * UE.val x ρ t.2) * monoV (ns.map ρ) s.1 := by
          rw [tvx, hK2, hιcy]; simp only [UE.val]; ring
        have h2 := (hT _ false hdN).mp (by rw [h1]; exact hE)
        cases h2
    unfold uncLn at hu
    rcases Bool.or_eq_true _ _ |>.mp hu with hu | hu
    · obtain ⟨z, hz, hzeq⟩ := Differential.XB.rde_top_primBase (ψ x) hx' (ψ v) ED.1 ED.2
        (CPoly.integrateRational ED.1 ED.2) hcη hη0 hvE_rat
        _ (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _) (fun h0 ↦ hGn0 (hinj' _ h0)) y hy cs hcs n hlen
        hsum
      rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev] at hzeq
      refine hpar _ _ _ hD0 hu z hz ?_
      rw [hzeq, toPoly_mul, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul, eval₂_mul]
      field_simp
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨hn0, hu⟩ := hu
      split at hu
      swap
      · cases hu
      rename_i ys yt hys hyt
      simp only [Bool.and_eq_true] at hu
      obtain ⟨⟨hsol1, hsol2⟩, hp2⟩ := hu
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hp2
      have hz1 := solOK_val (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hsol1 hu1
      have hz2 := solOK_val (ψ.comp ι) hιc' (ψ x) hx' _ _ _ _ hsol2 hw1
      obtain ⟨zs, hzsdef⟩ : ∃ zs : E', zs = eval₂ (ψ.comp ι) (ψ x) (toPoly ys.2) /
          eval₂ (ψ.comp ι) (ψ x) (toPoly us.2) := ⟨_, rfl⟩
      obtain ⟨zt, hztdef⟩ : ∃ zt : E', zt = eval₂ (ψ.comp ι) (ψ x) (toPoly yt.2) /
          eval₂ (ψ.comp ι) (ψ x) (toPoly wt.2) := ⟨_, rfl⟩
      rw [← hzsdef] at hz1
      rw [← hztdef] at hz2
      have hzsm : zs ∈ Differential.Fl (ψ x) [] := by rw [hzsdef]; exact div_mem (hPXm _) (hPXm _)
      have hztm : zt ∈ Differential.Fl (ψ x) [] := by rw [hztdef]; exact div_mem (hPXm _) (hPXm _)
      have hztop : (zs + ψ K * zt)′ +
          eval₂ (ψ.comp ι) (ψ x) (toPoly (CPoly.deriv (qcomb ps s.1))) * (zs + ψ K * zt) =
          cs.getD (m + 1) 0 := by
        rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev, map_add, Derivation.leibniz, hK']
        simp only [smul_eq_mul]
        linear_combination hz1 + ψ K * hz2
      obtain ⟨w, hwm, hweq⟩ := Differential.XB.rde_top2_primBase (ψ x) hx' (ψ v) ED.1 ED.2
        (CPoly.integrateRational ED.1 ED.2) hcη hη0 hvE_rat
        _ (eval₂_mem_PX (ψ.comp ι) hιc' (ψ x) _) (fun h0 ↦ hGn0 (hinj' _ h0)) y hy cs hcs m
        (by omega) hsum (zs + ψ K * zt)
        (add_mem hzsm (mul_mem (Differential.const_mem_Fl (ψ x) [] hK') hztm)) hztop
      have hvE : (ψ v)′ = eval₂ (ψ.comp ι) (ψ x) (toPoly (castNF fIae ED.1)) /
          eval₂ (ψ.comp ι) (ψ x) (toPoly (castNF fIae ED.2)) := by
        rw [hψd, hvι, map_div₀, hev, hev]
      have hEd1 : eval₂ (ψ.comp ι) (ψ x) (toPoly (castNF fIae ED.2)) ≠ 0 := by
        rw [← hev, eval₂_castNF]; exact (map_ne_zero_iff _ ψ.injective).mpr hEd0
      rw [hcsdef, getD_lcomb, getD_map_ev, getD_map_ev, hvE, hzsdef, hztdef] at hweq
      refine hpar _ _ _ (by
        rw [toPoly_mul, toPoly_mul, toPoly_mul]
        refine mul_ne_zero (mul_ne_zero hu0 ?_) (mul_ne_zero hw0 ?_)
        · exact fun h0 ↦ hEd1 (by rw [h0, eval₂_zero])
        · exact fun h0 ↦ hEd1 (by rw [h0, eval₂_zero])) hp2 w hwm ?_
      rw [hweq]
      simp only [toPoly_mul, toPoly_sub, toPoly_smul, eval₂_mul, eval₂_sub, eval₂_C,
        map_natCast, eval₂_natCast, Nat.cast_add, Nat.cast_one, eval₂_add, eval₂_one, map_add,
        map_one]
      field_simp; ring
  · cases hu

theorem xpgPairG_spec (F : Finder) (hF : FindOK F) (k : Bool) (e : UE) (r : Option UE)
    (h : xpgPairG F k e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpgPairG at h
  split at h
  · exact xpgPairForG_spec F hF k _ _ e r h hC hconst x ρ hx hR hG hw
  · cases h

theorem xpgPair_spec (k : Bool) (e : UE) (r : Option UE) (h : xpgPair k e = some r)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hw : ∀ w, r = some w → UE.val x ρ w ≠ 0) :
    ¬ HasElementaryIntegral (UE.val x ρ e) :=
  xpgPairG_spec pairFind pairFind_ok k e r h hC hconst x ρ hx hR hG hw

theorem xpgPair_ok (k : Bool) : UOKN (xpgPair k) :=
  fun e₀ r h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG hw ↦
    xpgPair_spec k e₀ r h hC hconst x ρ hx hR hG hw

theorem xpgDecideU_spec (e : UE) (ans : Bool) (h : xpgDecideU e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpgDecideU at h
  split at h
  · rename_i hp
    obtain rfl := Option.some.inj h
    refine ⟨fun h0 ↦ (by cases h0), fun hE ↦ ?_⟩
    exact absurd hE (xpgPair_spec false e none hp hC hconst x ρ hx hR hG
      (fun w hw' ↦ by cases hw'))
  · cases h

theorem xpgDecideU_ok : UOK xpgDecideU :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG ↦
    xpgDecideU_spec e₀ ans h hC hconst x ρ hx hR hG

theorem xpgAllDecide_ok : UOK xpgAllDecide :=
  xpgDecide_ok.orElse xpgDecideU_ok

theorem xpgDecideR_spec (e : UE) (ans : Bool) (h : xpgDecideR e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold xpgDecideR at h
  split_ifs at h
  exact runReal_spec xpgAllDecide xpgAllDecide_ok e ans h hC x ρ hx hR hG

theorem xpgDecideR_ok : UOK xpgDecideR :=
  fun e₀ ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    xpgDecideR_spec e₀ ans h hC x ρ hx hR hG

theorem tDecideXPG_spec (bs : List UE) (e : UTN) (ans : Bool)
    (h : tDecideXPG bs e = some ans) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXPG at h
  split_ifs at h
  exact runTrigN_spec xpgAllDecide xpgAllDecide_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

theorem tDecideXPGK_spec (bs : List UE) (e : UTN) (r : Option UE)
    (h : tDecideXPGK bs e = some r) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (insert x ((S '' {j | j < bs.length} ∪
      C '' {j | j < bs.length}) ∪ ρ '' {s | s ∈ (e.shadow bs).nodes})))
    (hw : ∀ w, r = some w → ∀ (M : Type) [Field M] (φ : E →+* M) (i : M), i ^ 2 = -1 →
      ∀ ρ' : UE → M, ρ' UT.kap = i →
        (∀ j < bs.length, ρ' (UT.tau (UTN.arg bs j)) = φ (C j) + i * φ (S j)) →
        (∀ s ∈ (e.shadow bs).nodes, ρ' s = φ (ρ s)) → UE.val (φ x) ρ' w ≠ 0) :
    ¬ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideXPGK at h
  split_ifs at h
  exact runTrigNK_spec (xpgPair true) (xpgPair_ok true) bs e r h hC x ρ S C hx hR hS hCd hSC hG hw

end SpecPG

theorem tDecideXPG_tok : TOK tDecideXPG :=
  fun bs e ans h _ _ _ _ _ _ _ _ _ _ hC x ρ S C hx hR hS hCd hSC hG ↦
    tDecideXPG_spec bs e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
