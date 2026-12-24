import RischTragerBronstein.Mixed.NKResFinBr209

/-!
# (a219) The residue criterion at a finite place, for any derivation `x′ = ω(x)`

a209 (`Mixed/NKResFin209.lean`, `Mixed/NKResFinBr209.lean`) reads the criterion
`CurveData.residue_fin` at an unramified constant place of a curve over a *logarithm*
(`x′ = η`). Here the same reading for a general `x′ = ω(x)`, `ω ∈ C[X]`: at a constant place
`x = a + T` (`a′ = 0`) that is *good* (`ω(a) ≠ 0`), a Liouville form of `f = A/B` forces

  `A_{k−1} = ρ · ω(a) · B_k`,  `ρ` a constant of `C`,

(`k` the order of `B` along the branch, `A` without coefficient below `k − 1`). For an
exponential `x = t = exp(u)`: `ω = u′ X`, every constant place `a ≠ 0` is good, and the residue
`A_{k−1}/(u′ a B_k)` must be a constant.

* `Differential.not_const_of_bezoutE`: `A(α) ≠ ρ E(α)` for every constant `ρ`, from a Bezout
  identity `U (A^δ E − A E^δ) + V μ = 1` (`α` a constant root of `μ`).
* `CurveData.residue_quot_gen`, `CurveData.residue_trunc_genD`: the criterion along a branch,
  and from a truncated branch (the denominator a polynomial in `x`).
-/

open Polynomial IntermediateField HahnSeries LaurentSeries Differential

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Differential

section Const

variable {F Kb : Type*} [Field F] [Field Kb] [Differential F] [Differential Kb] [Algebra F Kb]
  [DifferentialAlgebra F Kb]

/-- **A quotient that is not a constant** (the Bezout certificate): if `α′ = 0`, `μ(α) = 0` and
`U (A^δ E − A E^δ) + V μ = 1`, then `A(α) ≠ ρ E(α)` for every constant `ρ` of `F`. -/
theorem not_const_of_bezoutE (μ A E U V : F[X])
    (hUV : U * (mapCoeffs A * E - A * mapCoeffs E) + V * μ = 1)
    (α : Kb) (hα : α′ = 0) (hμ : aeval α μ = 0) (ρ : F) (hρ : ρ′ = 0) :
    aeval α A ≠ algebraMap F Kb ρ * aeval α E := by
  intro heq
  have hA := deriv_aeval_eq α A
  have hD := deriv_aeval_eq α E
  rw [hα, mul_zero, add_zero] at hA hD
  have hd := congrArg (fun z : Kb ↦ z′) heq
  simp only [Derivation.leibniz, smul_eq_mul, deriv_algebraMap, hρ, map_zero, mul_zero,
    add_zero] at hd
  have hG : aeval α (mapCoeffs A * E - A * mapCoeffs E) = 0 := by
    simp only [map_sub, map_mul]
    rw [← hA, ← hD, hd, heq]
    ring
  have h1 := congrArg (aeval α) hUV
  rw [map_add, map_mul, map_mul, hG, hμ, mul_zero, mul_zero, add_zero, map_one] at h1
  exact zero_ne_one h1

end Const

end Differential

namespace Curves

namespace CurveData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K]
variable (S : CurveData C L)

/-- **The residue criterion for a quotient** `f = A(x, y)/B(x, y)` along an unramified branch
`x = a + T` at a constant good place (`a′ = 0`, `ω(a) ≠ 0`, `x′ = ω(x)`): if `B` has order `k`
along the branch and `A` no coefficient below `k − 1`, then any Liouville form of `f` with
constants of `C` forces `A_{k−1} = ρ ω(a) B_k` for a constant `ρ` of `C`. -/
theorem residue_quot_gen (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)
    (ω : C[X]) (hxω : S.x′ = aeval S.x ω)
    (a : K) (ha : a′ = 0) (hω0 : (ω.map (algebraMap C K)).eval a ≠ 0)
    (Y : LaurentSeries K) (hY : (S.F.map (branchSub 1 a)).eval Y = 0)
    (Af Bf : C[X][X]) (f : L) (hf : f ∈ C⟮S.x⟯⟮S.y⟯) (hB0 : S.evXY Bf ≠ 0)
    (hfAB : f * S.evXY Bf = S.evXY Af) (k : ℤ)
    (hBk : ((Bf.map (branchSub 1 a)).eval Y).order = k)
    (hAk : ∀ j < k - 1, ((Af.map (branchSub 1 a)).eval Y).coeff j = 0)
    {ι : Type*} (I : Finset ι) (c : ι → C) (hc : ∀ i ∈ I, (c i)′ = 0) (u : ι → L)
    (hu : ∀ i, u i ∈ C⟮S.x⟯⟮S.y⟯) (hu0 : ∀ i, u i ≠ 0) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : f = v′ + ∑ i ∈ I, algebraMap C L (c i) * ((u i)′ / u i)) :
    ∃ ρ : C, ρ′ = 0 ∧ ((Af.map (branchSub 1 a)).eval Y).coeff (k - 1) =
      algebraMap C K ρ * (ω.map (algebraMap C K)).eval a *
        ((Bf.map (branchSub 1 a)).eval Y).coeff k := by
  classical
  have hgood : a′ ≠ (ω.map (algebraMap C K)).eval a := by
    rw [ha]; exact Ne.symm hω0
  set φ := S.embG (branchSub 1 a) (branchSub_injective 1 one_pos a) Y hY with hφ
  have hBm : S.evXY Bf ∈ C⟮S.x⟯⟮S.y⟯ := S.evXY_mem Bf
  have hAm : S.evXY Af ∈ C⟮S.x⟯⟮S.y⟯ := S.evXY_mem Af
  have hφB : φ ⟨S.evXY Bf, hBm⟩ = (Bf.map (branchSub 1 a)).eval Y := by
    rw [← S.embG_evT (branchSub 1 a) (branchSub_injective 1 one_pos a) Y hY Bf]
    congr 1
    exact Subtype.ext (S.coe_evT Bf).symm
  have hφA : φ ⟨S.evXY Af, hAm⟩ = (Af.map (branchSub 1 a)).eval Y := by
    rw [← S.embG_evT (branchSub 1 a) (branchSub_injective 1 one_pos a) Y hY Af]
    congr 1
    exact Subtype.ext (S.coe_evT Af).symm
  have hBne : (Bf.map (branchSub 1 a)).eval Y ≠ 0 := by
    rw [← hφB]
    exact (map_ne_zero_iff φ φ.injective).mpr (fun h ↦ hB0 (congrArg Subtype.val h))
  have hmul : φ ⟨f, hf⟩ * (Bf.map (branchSub 1 a)).eval Y = (Af.map (branchSub 1 a)).eval Y := by
    rw [← hφB, ← hφA, ← map_mul]
    congr 1
    exact Subtype.ext hfAB
  obtain ⟨hlow, hlead⟩ := LaurentSeries.quot_coeff (φ ⟨f, hf⟩) _ _ hmul k 1 hBne hBk hAk
  obtain ⟨ρ, hρ, hres⟩ := S.residue_fin ω hxω hK a hgood 1 one_pos Y hY I c hc u hu
    hu0 v f hv hf heq (fun j hj ↦ hlow j (by exact_mod_cast hj))
  refine ⟨ρ, hρ, ?_⟩
  rw [← hlead]
  simp only [ha, sub_zero, Nat.cast_one, mul_one] at hres
  rw [hφ, hres]

/-- **The residue criterion on a truncated branch, the denominator a polynomial in `x`**
(unramified constant good place, `x′ = ω(x)`): if `F(a + T, Θ̃) ≡ 0 mod Tᴹ`, `F_y` is a unit
there, `D(a + T)` has its first non-zero coefficient at `T^k` (`1 ≤ k ≤ M`) and `A(a + T, Θ̃)`
none below `T^{k−1}`, then for every Liouville form of `f = A/D` with constants of `C`, the
coefficient of `A` at `T^{k−1}` is `ρ ω(a)` times the coefficient of `D` at `T^k`, `ρ` a
constant. -/
theorem residue_trunc_genD (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)
    (ω : C[X]) (hxω : S.x′ = aeval S.x ω) (a : K) (ha : a′ = 0)
    (hω0 : (ω.map (algebraMap C K)).eval a ≠ 0)
    (Θt : PowerSeries K) (M : ℕ) (hM1 : 1 ≤ M)
    (hM : (PowerSeries.X : PowerSeries K) ^ M ∣ (S.F.map (subPS a)).eval Θt)
    (hu : PowerSeries.constantCoeff ((derivative (S.F.map (subPS a))).eval Θt) ≠ 0)
    (Af : C[X][X]) (Df : C[X]) (f : L) (hf : f ∈ C⟮S.x⟯⟮S.y⟯) (hB0 : S.evXY (Polynomial.C Df) ≠ 0)
    (hfAB : f * S.evXY (Polynomial.C Df) = S.evXY Af) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (hBlow : ∀ j < k, PowerSeries.coeff j (((Polynomial.C Df).map (subPS a)).eval Θt) = 0)
    (hBk : PowerSeries.coeff k (((Polynomial.C Df).map (subPS a)).eval Θt) ≠ 0)
    (hAlow : ∀ j < k - 1, PowerSeries.coeff j ((Af.map (subPS a)).eval Θt) = 0)
    {ι : Type*} (I : Finset ι) (c : ι → C) (hc : ∀ i ∈ I, (c i)′ = 0) (u : ι → L)
    (hu' : ∀ i, u i ∈ C⟮S.x⟯⟮S.y⟯) (hu0 : ∀ i, u i ≠ 0) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : f = v′ + ∑ i ∈ I, algebraMap C L (c i) * ((u i)′ / u i)) :
    ∃ ρ : C, ρ′ = 0 ∧ PowerSeries.coeff (k - 1) ((Af.map (subPS a)).eval Θt) =
      algebraMap C K ρ * (ω.map (algebraMap C K)).eval a *
        PowerSeries.coeff k (((Polynomial.C Df).map (subPS a)).eval Θt) := by
  classical
  obtain ⟨Θ, hΘ, hΘt⟩ := branch_of_trunc a S.F Θt M hM1 hM hu
  set Y := HahnSeries.ofPowerSeries ℤ K Θ with hYdef
  have hY : (S.F.map (Differential.branchSub 1 a)).eval Y = 0 := by
    rw [hYdef, eval_branchSub_one, hΘ, map_zero]
  have hBc : ∀ j, PowerSeries.coeff j (((Polynomial.C Df).map (subPS a)).eval Θ) =
      PowerSeries.coeff j (((Polynomial.C Df).map (subPS a)).eval Θt) := fun j ↦ by
    rw [Polynomial.map_C, eval_C, eval_C]
  have hAc : ∀ j < M, PowerSeries.coeff j ((Af.map (subPS a)).eval Θ) =
      PowerSeries.coeff j ((Af.map (subPS a)).eval Θt) := fun j hj ↦
    coeff_eval_trunc a Af Θ Θt M hΘt j hj
  have hBord : (((Polynomial.C Df).map (Differential.branchSub 1 a)).eval Y).order = (k : ℤ) := by
    rw [hYdef, eval_branchSub_one]
    have hck : ((HahnSeries.ofPowerSeries ℤ K (((Polynomial.C Df).map (subPS a)).eval Θ))).coeff (k : ℤ) ≠ 0 := by
      rw [LaurentSeries.coeff_coe_powerSeries, hBc k]; exact hBk
    have hne : HahnSeries.ofPowerSeries ℤ K (((Polynomial.C Df).map (subPS a)).eval Θ) ≠ 0 :=
      fun h ↦ hck (by rw [h]; rfl)
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hck) (not_lt.mp fun hlt ↦ ?_)
    apply (not_congr HahnSeries.coeff_order_eq_zero).mpr hne
    set o := (HahnSeries.ofPowerSeries ℤ K (((Polynomial.C Df).map (subPS a)).eval Θ)).order
    rcases lt_or_ge o 0 with hneg | hnn
    · exact LaurentSeries.coeff_ofPS_neg _ hneg
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hnn
      rw [hj, LaurentSeries.coeff_coe_powerSeries, hBc j]
      exact hBlow j (by omega)
  have hAlow' : ∀ j < (k : ℤ) - 1,
      ((Af.map (Differential.branchSub 1 a)).eval Y).coeff j = 0 := by
    intro j hj
    rw [hYdef, eval_branchSub_one]
    rcases lt_or_ge j 0 with hneg | hnn
    · exact LaurentSeries.coeff_ofPS_neg _ hneg
    · obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le hnn
      rw [LaurentSeries.coeff_coe_powerSeries, hAc j' (by omega)]
      exact hAlow j' (by omega)
  obtain ⟨ρ, hρ, hres⟩ := S.residue_quot_gen hK ω hxω a ha hω0 Y hY Af (Polynomial.C Df) f hf hB0 hfAB k hBord hAlow' I c hc u hu' hu0 v hv heq
  refine ⟨ρ, hρ, ?_⟩
  have e1 : ((Af.map (Differential.branchSub 1 a)).eval Y).coeff ((k : ℤ) - 1) =
      PowerSeries.coeff (k - 1) ((Af.map (subPS a)).eval Θt) := by
    rw [hYdef, eval_branchSub_one, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
      LaurentSeries.coeff_coe_powerSeries, hAc _ (by omega)]
  have e2 : (((Polynomial.C Df).map (Differential.branchSub 1 a)).eval Y).coeff (k : ℤ) =
      PowerSeries.coeff k (((Polynomial.C Df).map (subPS a)).eval Θt) := by
    rw [hYdef, eval_branchSub_one, LaurentSeries.coeff_coe_powerSeries, hBc k]
  rw [← e1, ← e2, hres]

end CurveData

end Curves
