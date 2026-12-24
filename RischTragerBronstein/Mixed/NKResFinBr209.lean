import RischTragerBronstein.Mixed.NKResFin209
import RischTragerBronstein.Mixed.NKResSplit
import RischTragerBronstein.Curves.Puiseux

/-!
# (a209) The residue criterion from a truncated branch



At an unramified finite place `x = a + T` of `S : CurveData C L` (`a` in a field `Kb ⊇ C`), an
*approximate branch* `Θ̃ ∈ Kb⟦T⟧` (in practice a polynomial computed by untrusted code) with
`F(a + T, Θ̃) ≡ 0 mod Tᴹ` and `F_y(a, Θ̃(0)) ≠ 0` determines a true branch `Θ` (Hensel:
`Puiseux.hensel_simple`) that agrees with `Θ̃` modulo `Tᴹ` (`hensel_trunc`). Every polynomial
`R(a + T, Θ)` then agrees with `R(a + T, Θ̃)` modulo `Tᴹ` (`sub_dvd_eval_sub`), so the order `k`
of `B(a + T, Θ)` and the coefficient at `T^{k−1}` of `A(a + T, Θ)` are read on the truncation
when `k < M`. `residue_trunc_log` is the residue criterion for `f = A/B` with these data only.
-/

open Polynomial IntermediateField HahnSeries LaurentSeries Differential

set_option linter.unusedSectionVars false

namespace Curves

namespace CurveData

variable {C L K : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable [Field K] [CharZero K] [Algebra C K] [Differential K]

/-- The substitution `x ↦ a + T` into power series. -/
noncomputable def subPS (a : K) : C[X] →+* PowerSeries K :=
  (Polynomial.coeToPowerSeries.ringHom (R := K)).comp
    ((Polynomial.compRingHom (Polynomial.C a + X ^ 1)).comp (Polynomial.mapRingHom (algebraMap C K)))

lemma branchSub_one_eq (a : K) :
    Differential.branchSub (C := C) 1 a = (HahnSeries.ofPowerSeries ℤ K).comp (subPS a) := rfl

/-- Evaluation commutes with `ofPowerSeries`. -/
lemma eval_branchSub_one (a : K) (Q : C[X][X]) (Θ : PowerSeries K) :
    (Q.map (Differential.branchSub 1 a)).eval (HahnSeries.ofPowerSeries ℤ K Θ) =
      HahnSeries.ofPowerSeries ℤ K ((Q.map (subPS a)).eval Θ) := by
  rw [branchSub_one_eq, eval_map, eval_map, Polynomial.hom_eval₂]

/-- **A true branch from an approximate one** (Hensel). -/
theorem branch_of_trunc (a : K) (Q : C[X][X]) (Θt : PowerSeries K) (M : ℕ) (hM1 : 1 ≤ M)
    (hM : (PowerSeries.X : PowerSeries K) ^ M ∣ (Q.map (subPS a)).eval Θt)
    (hu : PowerSeries.constantCoeff ((derivative (Q.map (subPS a))).eval Θt) ≠ 0) :
    ∃ Θ : PowerSeries K, (Q.map (subPS a)).eval Θ = 0 ∧
      (PowerSeries.X : PowerSeries K) ^ M ∣ Θ - Θt := by
  have h1 : PowerSeries.constantCoeff ((Q.map (subPS a)).eval Θt) = 0 := by
    obtain ⟨r, hr⟩ := hM
    rw [hr, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
  obtain ⟨Θ, hΘ, hc⟩ := Puiseux.hensel_simple (Q.map (subPS a)) Θt h1 hu
  exact ⟨Θ, hΘ, hensel_trunc _ Θ Θt hΘ hc hu M hM⟩

/-- Polynomials agree on series that agree modulo `Tᴹ`. -/
lemma coeff_eval_trunc (a : K) (R : C[X][X]) (Θ Θt : PowerSeries K) (M : ℕ)
    (hΘ : (PowerSeries.X : PowerSeries K) ^ M ∣ Θ - Θt) (j : ℕ) (hj : j < M) :
    PowerSeries.coeff j ((R.map (subPS a)).eval Θ) =
      PowerSeries.coeff j ((R.map (subPS a)).eval Θt) := by
  have h := hΘ.trans (Polynomial.sub_dvd_eval_sub Θ Θt (R.map (subPS a)))
  rw [PowerSeries.X_pow_dvd_iff] at h
  have := h j hj
  rw [map_sub, sub_eq_zero] at this
  exact this

variable (S : CurveData C L)

/-- **The residue criterion on a truncated branch** (logarithmic case, unramified constant
place). If `F(a + T, Θ̃) ≡ 0 mod Tᴹ`, `F_y` is a unit there, `B(a + T, Θ̃)` has its first non-zero
coefficient at `T^k` (`1 ≤ k < M`) and `A(a + T, Θ̃)` none below `T^{k−1}`, then for every
Liouville form of `f = A/B` with constants of `C`, the coefficient of `A` at `T^{k−1}` is
`ρ η` times the coefficient of `B` at `T^k`, `ρ` a constant. -/
theorem residue_trunc_log (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)
    (η : C) (hxη : S.x′ = algebraMap C L η) (a : K) (ha : a′ = 0) (hη0 : algebraMap C K η ≠ 0)
    (Θt : PowerSeries K) (M : ℕ) (hM1 : 1 ≤ M)
    (hM : (PowerSeries.X : PowerSeries K) ^ M ∣ (S.F.map (subPS a)).eval Θt)
    (hu : PowerSeries.constantCoeff ((derivative (S.F.map (subPS a))).eval Θt) ≠ 0)
    (Af Bf : C[X][X]) (f : L) (hf : f ∈ C⟮S.x⟯⟮S.y⟯) (hB0 : S.evXY Bf ≠ 0)
    (hfAB : f * S.evXY Bf = S.evXY Af) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k < M)
    (hBlow : ∀ j < k, PowerSeries.coeff j ((Bf.map (subPS a)).eval Θt) = 0)
    (hBk : PowerSeries.coeff k ((Bf.map (subPS a)).eval Θt) ≠ 0)
    (hAlow : ∀ j < k - 1, PowerSeries.coeff j ((Af.map (subPS a)).eval Θt) = 0)
    {ι : Type*} (I : Finset ι) (c : ι → C) (hc : ∀ i ∈ I, (c i)′ = 0) (u : ι → L)
    (hu' : ∀ i, u i ∈ C⟮S.x⟯⟮S.y⟯) (hu0 : ∀ i, u i ≠ 0) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : f = v′ + ∑ i ∈ I, algebraMap C L (c i) * ((u i)′ / u i)) :
    ∃ ρ : C, ρ′ = 0 ∧ PowerSeries.coeff (k - 1) ((Af.map (subPS a)).eval Θt) =
      algebraMap C K ρ * algebraMap C K η * PowerSeries.coeff k ((Bf.map (subPS a)).eval Θt) := by
  classical
  obtain ⟨Θ, hΘ, hΘt⟩ := branch_of_trunc a S.F Θt M hM1 hM hu
  set Y := HahnSeries.ofPowerSeries ℤ K Θ with hYdef
  have hY : (S.F.map (Differential.branchSub 1 a)).eval Y = 0 := by
    rw [hYdef, eval_branchSub_one, hΘ, map_zero]
  have hBc : ∀ j < M, PowerSeries.coeff j ((Bf.map (subPS a)).eval Θ) =
      PowerSeries.coeff j ((Bf.map (subPS a)).eval Θt) := fun j hj ↦
    coeff_eval_trunc a Bf Θ Θt M hΘt j hj
  have hAc : ∀ j < M, PowerSeries.coeff j ((Af.map (subPS a)).eval Θ) =
      PowerSeries.coeff j ((Af.map (subPS a)).eval Θt) := fun j hj ↦
    coeff_eval_trunc a Af Θ Θt M hΘt j hj
  -- the order of `B` along the branch
  have hBord : ((Bf.map (Differential.branchSub 1 a)).eval Y).order = (k : ℤ) := by
    rw [hYdef, eval_branchSub_one]
    have hck : ((HahnSeries.ofPowerSeries ℤ K ((Bf.map (subPS a)).eval Θ))).coeff (k : ℤ) ≠ 0 := by
      rw [LaurentSeries.coeff_coe_powerSeries, hBc k hkM]; exact hBk
    have hne : HahnSeries.ofPowerSeries ℤ K ((Bf.map (subPS a)).eval Θ) ≠ 0 :=
      fun h ↦ hck (by rw [h]; rfl)
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hck) (not_lt.mp fun hlt ↦ ?_)
    apply (not_congr HahnSeries.coeff_order_eq_zero).mpr hne
    set o := (HahnSeries.ofPowerSeries ℤ K ((Bf.map (subPS a)).eval Θ)).order
    rcases lt_or_ge o 0 with hneg | hnn
    · exact LaurentSeries.coeff_ofPS_neg _ hneg
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hnn
      rw [hj, LaurentSeries.coeff_coe_powerSeries, hBc j (by omega)]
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
  obtain ⟨ρ, hρ, hres⟩ := S.residue_quot_log hK η hxη a ha hη0 Y hY Af Bf f hf hB0 hfAB k hBord hAlow' I c hc u hu' hu0 v hv heq
  refine ⟨ρ, hρ, ?_⟩
  have e1 : ((Af.map (Differential.branchSub 1 a)).eval Y).coeff ((k : ℤ) - 1) =
      PowerSeries.coeff (k - 1) ((Af.map (subPS a)).eval Θt) := by
    rw [hYdef, eval_branchSub_one, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
      LaurentSeries.coeff_coe_powerSeries, hAc _ (by omega)]
  have e2 : ((Bf.map (Differential.branchSub 1 a)).eval Y).coeff (k : ℤ) =
      PowerSeries.coeff k ((Bf.map (subPS a)).eval Θt) := by
    rw [hYdef, eval_branchSub_one, LaurentSeries.coeff_coe_powerSeries, hBc k hkM]
  rw [← e1, ← e2, hres]

/-- **The residue criterion on a truncated branch, the denominator a polynomial in `x`**
(logarithmic case, unramified constant place): as `residue_trunc_log` for `B = D(x)`, whose
expansion does not depend on the branch, so that `k ≤ M` is enough (`M = k = 1`: only the point
`(a, Θ̃(0))` of the curve is needed). If `F(a + T, Θ̃) ≡ 0 mod Tᴹ`, `F_y` is a unit there, `B(a + T, Θ̃)` has its first non-zero
coefficient at `T^k` (`1 ≤ k < M`) and `A(a + T, Θ̃)` none below `T^{k−1}`, then for every
Liouville form of `f = A/B` with constants of `C`, the coefficient of `A` at `T^{k−1}` is
`ρ η` times the coefficient of `B` at `T^k`, `ρ` a constant. -/
theorem residue_trunc_logD (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)
    (η : C) (hxη : S.x′ = algebraMap C L η) (a : K) (ha : a′ = 0) (hη0 : algebraMap C K η ≠ 0)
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
      algebraMap C K ρ * algebraMap C K η * PowerSeries.coeff k (((Polynomial.C Df).map (subPS a)).eval Θt) := by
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
  -- the order of `B` along the branch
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
  obtain ⟨ρ, hρ, hres⟩ := S.residue_quot_log hK η hxη a ha hη0 Y hY Af (Polynomial.C Df) f hf hB0 hfAB k hBord hAlow' I c hc u hu' hu0 v hv heq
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
