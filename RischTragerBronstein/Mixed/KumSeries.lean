import RischTragerBronstein.Mixed.KumTowerK
import RischTragerBronstein.Mixed.KWMain
import RischTragerBronstein.Mixed.NKExpCurve
import RischTragerBronstein.Mixed.NKExp0Gauge
import RischTragerBronstein.Torsion.ResThm1
import RischTragerBronstein.Algebraic.LocalExpansion

/-!
# A root over an exponential: the coefficients of the expansion at `t = 0` (a190)

`θⁿ = A(t)`, `t′ = η t` an exponential over a differential field `F`, and a place over `t = 0`
rational over `F` (`A(0) = κ βⁿ`, `β ∈ F`, `κ` a constant with an `n`-th root among the
constants). The field `F(t, θ)` embeds in `F((X))` (`t ↦ X`), and the derivation becomes
`δ + η X d/dX`: it acts **diagonally** on the coefficients, `(z′)ₖ = zₖ′ + k η zₖ`.

**The coefficient criterion** (`LaurentSeries.coeff_logDeriv_tw`, `SuperData.coeff_liouville_zero`):
if `f = v′ + ∑ cᵢ uᵢ′/uᵢ` in `F(t, θ)` (constants `cᵢ`), then for every `k ≠ 0` the coefficient
`fₖ` of the expansion of `f` is `V′ + k η V` for some `V ∈ F`. (A logarithmic derivative
`u′/u`, `u = X^r w (1 + E)`, is `r η + w′/w + (log(1 + E))′`: its coefficients of index `k ≠ 0`
are those of the derivative of the series `log(1 + E)`; here a truncated logarithm is enough.)

No condition on `gcd(n, deg A)`, none on the torsion of the divisors over `t = 0`: the kernel
branch of `krDecideC` (`A(0)` a constant times an `n`-th power) is exactly the case where the
place is rational. The criterion is necessary, not sufficient: it proves "not elementary".
-/

open Polynomial HahnSeries LaurentSeries IntermediateField

set_option linter.unusedSectionVars false

namespace Curves

open Differential

section SeriesTw

variable {K : Type*} [Field K] [CharZero K] [Differential K]

/-- **The derivation `δ + c X d/dX` is diagonal**: `(z′)ₖ = zₖ′ + c k zₖ`. -/
lemma coeff_dS_single_one (c : K) (E : LaurentSeries K) (k : ℤ) :
    (dS (single (1 : ℤ) c) E).coeff k = (E.coeff k)′ + c * k * E.coeff k := by
  rw [dS_apply, HahnSeries.coeff_add, coeff_coefDeriv]
  have e := HahnSeries.coeff_single_mul_add (r := c) (b := (1 : ℤ))
    (a := k - 1) (x := derivative K E)
  rw [sub_add_cancel] at e
  rw [e, derivative_coeff, sub_add_cancel]
  ring

lemma lowerBd_dS_single_one (c : K) {E : LaurentSeries K} {m : ℤ} (hE : LowerBd E m) :
    LowerBd (dS (single (1 : ℤ) c) E) m := fun k hk ↦ by
  rw [coeff_dS_single_one, hE k hk, Differential.deriv.map_zero]; ring

/-- A rational multiple of a constant power: the derivative of `(-1)ⁱ/(i + 1)` is `0`. -/
lemma deriv_logCoef (i : ℕ) : ((-1 : K) ^ i * ((i + 1 : ℕ) : K)⁻¹)′ = 0 := by
  have h1 : ((-1 : K) ^ i)′ = 0 := by
    rw [Derivation.leibniz_pow, Derivation.map_neg, Derivation.map_one_eq_zero]; simp
  have h2 : (((i + 1 : ℕ) : K)⁻¹)′ = 0 := by
    rw [Derivation.leibniz_inv, Derivation.map_natCast]; simp
  rw [Derivation.leibniz, h1, h2]; simp

/-- **The logarithmic derivative of `1 + E`**, `E` without coefficient of index `< 1`: its
coefficient of index `k ≠ 0` is `V′ + c k V` (`V` the coefficient of a truncated logarithm). -/
lemma coeff_logDeriv_one_add (c : K) (E : LaurentSeries K) (hE : LowerBd E 1) (k : ℤ)
    (hk : k ≠ 0) :
    ∃ V : K, (dS (single (1 : ℤ) c) (1 + E) / (1 + E)).coeff k = V′ + c * k * V := by
  set D := dS (single (1 : ℤ) c) with hD
  have h1l : LowerBd (1 : LaurentSeries K) 0 := by
    rw [← HahnSeries.single_zero_one]; exact lowerBd_single 0 1
  have hU0 : LowerBd (1 + E) 0 := h1l.add (hE.mono (by omega))
  have hUc : (1 + E).coeff 0 = 1 := by
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one, hE 0 (by omega), add_zero]; simp
  obtain ⟨hUne, -, hUinv, -⟩ := unit_order_zero (1 + E) hU0 (by rw [hUc]; exact one_ne_zero)
  have hDU : D (1 + E) = D E := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have hDE : LowerBd (D E) 1 := lowerBd_dS_single_one c hE
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · refine ⟨0, ?_⟩
    rw [hDU, div_eq_mul_inv]
    have := (hDE.mul hUinv) k (by omega)
    rw [this]; simp
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, k = (N : ℤ) := ⟨k.toNat, by omega⟩
    set Λ : LaurentSeries K := ∑ i ∈ Finset.range N,
      HahnSeries.C ((-1 : K) ^ i * ((i + 1 : ℕ) : K)⁻¹) * E ^ (i + 1) with hΛ
    have hterm : ∀ i : ℕ, D (HahnSeries.C ((-1 : K) ^ i * ((i + 1 : ℕ) : K)⁻¹) * E ^ (i + 1)) =
        (-E) ^ i * D E := by
      intro i
      have hC : (HahnSeries.C ((-1 : K) ^ i * ((i + 1 : ℕ) : K)⁻¹) : LaurentSeries K) *
          ((i + 1 : ℕ) : LaurentSeries K) = (-1) ^ i := by
        have hc1 : ((i + 1 : ℕ) : LaurentSeries K) = HahnSeries.C ((i + 1 : ℕ) : K) := by
          rw [map_natCast]
        have hne : ((i + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
        rw [hc1, ← map_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one, map_pow, map_neg, map_one]
      rw [Derivation.leibniz, Derivation.leibniz_pow, hD, dS_C, deriv_logCoef, map_zero,
        smul_zero, add_zero, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, smul_eq_mul,
        neg_pow E i, ← hC]
      ring
    have hDΛ : D Λ = (∑ i ∈ Finset.range N, (-E) ^ i) * D E := by
      rw [hΛ, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ hterm i
    have hgeo : (1 + E) * ∑ i ∈ Finset.range N, (-E) ^ i = 1 - (-E) ^ N := by
      have := mul_neg_geom_sum (-E) N
      rwa [sub_neg_eq_add] at this
    have hkey : D (1 + E) / (1 + E) = D Λ + D E * (-E) ^ N * (1 + E)⁻¹ := by
      have hinv : (1 + E)⁻¹ * (1 + E) = 1 := inv_mul_cancel₀ hUne
      rw [hDU, hDΛ, div_eq_iff hUne]
      linear_combination (-(D E)) * hgeo - (D E * (-E) ^ N) * hinv
    have hrest : LowerBd (D E * (-E) ^ N * (1 + E)⁻¹) ((1 : ℤ) + N * 1 + 0) :=
      (hDE.mul (hE.neg.pow N)).mul hUinv
    refine ⟨Λ.coeff N, ?_⟩
    rw [hkey, HahnSeries.coeff_add, hrest N (by omega), add_zero, hD, coeff_dS_single_one]

/-- **The logarithmic derivative of a non-zero Laurent series** for `δ + c X d/dX`: its
coefficient of index `k ≠ 0` is `V′ + c k V` for some `V`. -/
theorem coeff_logDeriv_tw (c : K) (U : LaurentSeries K) (hU : U ≠ 0) (k : ℤ) (hk : k ≠ 0) :
    ∃ V : K, (dS (single (1 : ℤ) c) U / U).coeff k = V′ + c * k * V := by
  set D := dS (single (1 : ℤ) c) with hD
  set r := U.order with hr
  set w := U.coeff r with hw
  have hw0 : w ≠ 0 := fun h0 ↦ hU (HahnSeries.coeff_order_eq_zero.mp h0)
  set M : LaurentSeries K := single r w with hM
  set Mi : LaurentSeries K := single (-r) w⁻¹ with hMi
  have hMM : M * Mi = 1 := by
    rw [hM, hMi, HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hw0]; rfl
  have hM0 : M ≠ 0 := left_ne_zero_of_mul_eq_one hMM
  set E := U * Mi - 1 with hE
  have hUE : U = M * (1 + E) := by
    rw [hE, add_sub_cancel, mul_comm U, ← mul_assoc, hMM, one_mul]
  have hEl : LowerBd E 1 := by
    intro i hi
    have e := HahnSeries.coeff_mul_single_add (r := w⁻¹) (x := U) (a := i + r) (b := -r)
    rw [show i + r + -r = i by ring] at e
    rw [hE, HahnSeries.coeff_sub, e, HahnSeries.coeff_one]
    rcases lt_or_eq_of_le (show i ≤ 0 by omega) with h | h
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega)]
      simp [h.ne]
    · subst h
      rw [zero_add, ← hw, mul_inv_cancel₀ hw0]; simp
  obtain ⟨V, hV⟩ := coeff_logDeriv_one_add c E hEl k hk
  have hDM : D M = HahnSeries.C ((w′ + c * r * w) / w) * M := by
    ext i
    rw [hD, coeff_dS_single_one, C_mul_coeff, hM, HahnSeries.coeff_single]
    split_ifs with h
    · subst h; field_simp
    · simp
  have h1E : (1 + E) ≠ 0 := fun h0 ↦ hU (by rw [hUE, h0, mul_zero])
  have hsplit : D U / U = HahnSeries.C ((w′ + c * r * w) / w) + D (1 + E) / (1 + E) := by
    rw [hUE, Derivation.leibniz, hDM, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine ⟨V, ?_⟩
  rw [hsplit, HahnSeries.coeff_add, hV, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hk,
    zero_add]

end SeriesTw

end Curves

namespace Differential

namespace SuperData

open Curves

variable {C L : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable (S : SuperData C L) (b : C) (hx : S.x′ = aeval S.x (Polynomial.C b * X))

include hx in
/-- **The coefficient criterion at `x = 0`** on `yⁿ = p(x)`, `x′ = b x` an exponential over the
differential field `C`, along a branch `Y ∈ C((X))` over `x = 0` (`Yⁿ = p(X)`): if
`f = v′ + ∑ cᵢ uᵢ′/uᵢ` in `C(x, y)` with constants `cᵢ`, then every coefficient of index `k ≠ 0`
of the expansion of `f` is `V′ + k b V` for some `V ∈ C`. -/
theorem coeff_liouville_zero (hconstC : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
    (Y : LaurentSeries C) (hY : Y ^ S.n = branchSub (C := C) 1 (0 : C) S.p)
    {ι : Type*} (I : Finset ι) (c u : ι → L) (hc : ∀ i ∈ I, (c i)′ = 0)
    (hu : ∀ i ∈ I, u i ≠ 0 ∧ u i ∈ C⟮S.x⟯⟮S.y⟯) (v f : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (hf : f ∈ C⟮S.x⟯⟮S.y⟯) (heq : f = v′ + ∑ i ∈ I, c i * logDeriv (u i)) (k : ℤ) (hk : k ≠ 0) :
    ∃ V : C, (S.embG (branchSub 1 0) (branchSub_injective 1 one_pos 0) Y hY ⟨f, hf⟩).coeff k =
      V′ + b * k * V := by
  classical
  set T := C⟮S.x⟯⟮S.y⟯
  set φ := S.embG (branchSub 1 0) (branchSub_injective 1 one_pos 0) Y hY with hφ
  have hdc := S.derivClosedXYW (Polynomial.C b * X) hx
  have hs : zeroSpeedE (K := C) b 1 = single (1 : ℤ) b := by
    simp [zeroSpeedE]
  have hd : ∀ w (hw : w ∈ T), φ ⟨w′, hdc w hw⟩ = dS (single (1 : ℤ) b) (φ ⟨w, hw⟩) := by
    intro w hw
    have := S.embG_dSW (K := C) (Polynomial.C b * X) hx (fun _ ↦ rfl) (zeroSpeedE b 1)
      (HahnSeries.C 0 + single ((1 : ℕ) : ℤ) 1) (dS_zeroSpeedE b 1 one_pos) (branchSub 1 0)
      (branchSub_injective 1 one_pos 0) (fun P ↦ by rw [branchSub_eq_subst]) Y hY w hw
    rw [hs] at this
    exact this
  -- the data for every index
  set u' : ι → L := fun i ↦ if i ∈ I then u i else 1 with hu'
  have hu'm : ∀ i, u' i ∈ T := fun i ↦ by
    simp only [hu']; split_ifs with h
    · exact (hu i h).2
    · exact one_mem _
  have hu'0 : ∀ i, u' i ≠ 0 := fun i ↦ by
    simp only [hu']; split_ifs with h
    · exact (hu i h).1
    · exact one_ne_zero
  have hex : ∀ i, ∃ c0 : C, c0′ = 0 ∧ (i ∈ I → algebraMap C L c0 = c i) := by
    intro i
    by_cases h : i ∈ I
    · obtain ⟨c0, hc0⟩ := hconstC (c i) (hc i h)
      refine ⟨c0, ?_, fun _ ↦ hc0⟩
      apply (algebraMap C L).injective
      rw [← deriv_algebraMap, hc0, hc i h, map_zero]
    · exact ⟨0, by simp, fun h' ↦ absurd h' h⟩
  choose c0 hc0d hc0 using hex
  have heq' : f = v′ + ∑ i ∈ I, algebraMap C L (c0 i) * ((u' i)′ / u' i) := by
    rw [heq]
    refine congrArg (v′ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    simp only [hu', if_pos hi, hc0 i hi, logDeriv]
  have hT : (⟨f, hf⟩ : T) = ⟨v′, hdc v hv⟩ + ∑ i ∈ I,
      (⟨algebraMap C L (c0 i), S.const_mem (c0 i)⟩ : T) *
        ((⟨(u' i)′, hdc _ (hu'm i)⟩ : T) / ⟨u' i, hu'm i⟩) :=
    Subtype.ext (by simp [heq'])
  have hφ0 : ∀ i, φ ⟨u' i, hu'm i⟩ ≠ 0 := fun i ↦
    (map_ne_zero_iff φ φ.injective).mpr (fun h ↦ hu'0 i (congrArg Subtype.val h))
  have hcst : ∀ i, φ ⟨algebraMap C L (c0 i), S.const_mem (c0 i)⟩ = HahnSeries.C (c0 i) := fun i ↦ by
    let _ := algebraAdjoinSimple (F := C) S.x
    have e : (⟨algebraMap C L (c0 i), S.const_mem (c0 i)⟩ : T) =
        algebraMap C⟮S.x⟯ T (algebraMap C[X] C⟮S.x⟯ (Polynomial.C (c0 i))) :=
      Subtype.ext (by
        show algebraMap C L (c0 i) = ((algebraMap C[X] C⟮S.x⟯ (Polynomial.C (c0 i)) : C⟮S.x⟯) : L)
        rw [algebraMap_adjoinSimple, aeval_C])
    rw [e, S.embG_algebraMap, S.embXG_algebraMap, branchSub_eq_subst, substHom_C]
    rfl
  choose Vi hVi using fun i ↦ coeff_logDeriv_tw b (φ ⟨u' i, hu'm i⟩) (hφ0 i) k hk
  refine ⟨(φ ⟨v, hv⟩).coeff k + ∑ i ∈ I, c0 i * Vi i, ?_⟩
  rw [hT, map_add, map_sum, hd v hv, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    coeff_dS_single_one, map_add, map_sum, mul_add, Finset.mul_sum, add_add_add_comm,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_div₀, hd _ (hu'm i), hcst, C_mul_coeff, hVi, Derivation.leibniz, hc0d,
    smul_eq_mul, smul_eq_mul]
  ring

/-- An approximate `n`-th root with the right constant coefficient approximates the root:
`X^N ∣ ρⁿ − qⁿ` and `ρ(0) = q(0) ≠ 0` give `X^N ∣ ρ − q`. -/
lemma ps_root_approx {F : Type*} [Field F] (n : ℕ) (hnF : (n : F) ≠ 0) (N : ℕ)
    (ρ q : PowerSeries F)
    (h0 : PowerSeries.constantCoeff ρ = PowerSeries.constantCoeff q)
    (hq : PowerSeries.constantCoeff q ≠ 0)
    (h : (PowerSeries.X : PowerSeries F) ^ N ∣ ρ ^ n - q ^ n) :
    (PowerSeries.X : PowerSeries F) ^ N ∣ ρ - q := by
  have hgeo := Commute.geom_sum₂_mul (Commute.all ρ q) n
  set H := ∑ i ∈ Finset.range n, ρ ^ i * q ^ (n - 1 - i) with hH
  have hHc : PowerSeries.constantCoeff H = n * PowerSeries.constantCoeff q ^ (n - 1) := by
    rw [hH, map_sum]
    rw [Finset.sum_congr rfl (g := fun _ ↦ PowerSeries.constantCoeff q ^ (n - 1)) fun i hi ↦ by
      rw [map_mul, map_pow, map_pow, h0, ← _root_.pow_add]
      congr 1
      have := Finset.mem_range.mp hi
      omega]
    simp
  have hu : IsUnit H := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [hHc]; exact (mul_ne_zero hnF (pow_ne_zero _ hq)).isUnit)
  rw [← hgeo] at h
  exact hu.dvd_mul_left.mp h

lemma branchSub_one_zero {C : Type*} [Field C] (Q : C[X]) :
    branchSub (C := C) 1 (0 : C) Q = ofPowerSeries ℤ C (Q : PowerSeries C) := by
  rw [branchSub_apply]
  simp

include hx in
/-- **The coefficient criterion from a truncated expansion.** On `yⁿ = p(x)`, `x′ = b x`,
`p ≡ σⁿ Pⁿ` and `R pˡ ≡ B Pʲ` modulo `X^{K+1}` (`σ` a non-zero constant: the branch
`y = σ P + O(X^{K+1})` over `x = 0`), so `B yʲ/(xᵏ pˡ) = σʲ X⁻ᵏ (R + O(X^{K+1}))`: if this
function is `v′ + ∑ cᵢ uᵢ′/uᵢ`, then for `i ≤ K`, `i ≠ k`, the equation
`V′ + (i − k) b V = Rᵢ` has a solution in `C`. -/
theorem coeff_criterion (hconstC : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
    (σ : C) (hσ : σ′ = 0) (Pq R B : C[X]) (kt l j K i : ℕ) (hi : i ≤ K) (hik : i ≠ kt)
    (hp0 : S.p.coeff 0 ≠ 0)
    (h1 : ∀ i' ≤ K, (S.p - Polynomial.C (σ ^ S.n) * Pq ^ S.n).coeff i' = 0)
    (h2 : ∀ i' ≤ K, (R * S.p ^ l - B * Pq ^ j).coeff i' = 0)
    {ι : Type*} (I : Finset ι) (c u : ι → L) (hc : ∀ i ∈ I, (c i)′ = 0)
    (hu : ∀ i ∈ I, u i ≠ 0 ∧ u i ∈ C⟮S.x⟯⟮S.y⟯) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : aeval S.x B / (S.x ^ kt * aeval S.x S.p ^ l) * S.y ^ j =
      v′ + ∑ i ∈ I, c i * logDeriv (u i)) :
    ∃ V : C, V′ + b * (((i : ℤ) - (kt : ℤ) : ℤ) : C) * V = R.coeff i := by
  classical
  set T := C⟮S.x⟯⟮S.y⟯
  have hnC : (S.n : C) ≠ 0 := S.hnC
  -- the constant coefficients
  have hpow0 : (Pq ^ S.n).coeff 0 = Pq.coeff 0 ^ S.n := by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
  have hp0' : S.p.coeff 0 = (σ * Pq.coeff 0) ^ S.n := by
    have h10 := h1 0 (Nat.zero_le _)
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hpow0] at h10
    rw [mul_pow]; exact sub_eq_zero.mp h10
  have hβ : σ * Pq.coeff 0 ≠ 0 := fun h0 ↦ hp0 (by rw [hp0', h0, zero_pow S.hn.ne'])
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul hβ
  -- the branch
  obtain ⟨ρ, hρn, hρ0⟩ := LaurentSeries.exists_pow_eq S.n S.hn hnC (S.p : PowerSeries C)
    (σ * Pq.coeff 0) hβ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hp0'])
  set q : PowerSeries C := PowerSeries.C σ * (Pq : PowerSeries C) with hq
  have hq0 : PowerSeries.constantCoeff q = σ * Pq.coeff 0 := by
    rw [hq, map_mul, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  have hXdvd : ∀ Q : C[X], (∀ i' ≤ K, Q.coeff i' = 0) →
      (PowerSeries.X : PowerSeries C) ^ (K + 1) ∣ (Q : PowerSeries C) := fun Q hQ ↦
    PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ by
      rw [Polynomial.coeff_coe]; exact hQ m (by omega)
  have hρq : (PowerSeries.X : PowerSeries C) ^ (K + 1) ∣ ρ - q := by
    refine ps_root_approx S.n hnC (K + 1) ρ q (by rw [hρ0, hq0]) (by rw [hq0]; exact hβ) ?_
    have := hXdvd _ h1
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C] at this
    rw [hρn, hq, mul_pow, ← map_pow]
    exact this
  set Y : LaurentSeries C := ofPowerSeries ℤ C ρ with hYd
  have hY : Y ^ S.n = branchSub (C := C) 1 (0 : C) S.p := by
    rw [hYd, ← map_pow, hρn, branchSub_one_zero]
  set φ := S.embG (branchSub 1 0) (branchSub_injective 1 one_pos 0) Y hY with hφ
  -- the function and its expansion
  have hx0 : S.x ≠ 0 := S.htr.ne_zero
  have hpx0 : aeval S.x S.p ≠ 0 := fun h0 ↦ S.htr ⟨_, S.hsq.ne_zero, h0⟩
  have hpoly : ∀ Q : C[X], aeval S.x Q ∈ T := fun Q ↦ by
    let _ := algebraAdjoinSimple (F := C) S.x
    exact IntermediateField.algebraMap_mem _
      (⟨aeval S.x Q, by rw [← algebraMap_adjoinSimple (F := C) S.x Q]; exact SetLike.coe_mem _⟩ :
        C⟮S.x⟯)
  have hφpoly : ∀ Q : C[X], φ ⟨aeval S.x Q, hpoly Q⟩ = ofPowerSeries ℤ C (Q : PowerSeries C) := by
    intro Q
    let _ := algebraAdjoinSimple (F := C) S.x
    have e : (⟨aeval S.x Q, hpoly Q⟩ : T) = algebraMap C⟮S.x⟯ T (algebraMap C[X] C⟮S.x⟯ Q) :=
      Subtype.ext (by
        show aeval S.x Q = ((algebraMap C[X] C⟮S.x⟯ Q : C⟮S.x⟯) : L)
        rw [algebraMap_adjoinSimple])
    rw [e, S.embG_algebraMap, S.embXG_algebraMap, branchSub_one_zero]
  have hfm : aeval S.x B / (S.x ^ kt * aeval S.x S.p ^ l) * S.y ^ j ∈ T :=
    mul_mem (div_mem (hpoly B) (mul_mem (pow_mem (by simpa using hpoly X) kt)
      (pow_mem (hpoly S.p) l))) (pow_mem (mem_adjoin_simple_self _ _) j)
  have hk : ((i : ℤ) - (kt : ℤ)) ≠ 0 := by omega
  obtain ⟨V₀, hV₀⟩ := S.coeff_liouville_zero b hx hconstC Y hY I c u hc hu v _ hv hfm heq _ hk
  -- the product formula in `T`, then in the series
  have hprodT : (⟨_, hfm⟩ : T) * (⟨aeval S.x (X : C[X]), hpoly X⟩ ^ kt *
      ⟨aeval S.x S.p, hpoly S.p⟩ ^ l) =
      ⟨aeval S.x B, hpoly B⟩ * AdjoinSimple.gen C⟮S.x⟯ S.y ^ j := by
    apply Subtype.ext
    have hy : ((AdjoinSimple.gen C⟮S.x⟯ S.y : T) : L) = S.y := rfl
    simp only [IntermediateField.coe_mul, IntermediateField.coe_pow, aeval_X, hy]
    field_simp
  have hser := congrArg φ hprodT
  rw [map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, S.embG_gen, hφpoly, hφpoly, hφpoly]
    at hser
  have hV₁ : (φ ⟨_, hfm⟩).coeff ((i : ℤ) - (kt : ℤ)) =
      V₀′ + b * (((i : ℤ) - (kt : ℤ) : ℤ) : C) * V₀ := hV₀
  generalize φ ⟨_, hfm⟩ = Φ at hser hV₁
  -- power series: `B ρʲ = pˡ (σʲ R + X^{K+1} D)`
  have hdvd : (PowerSeries.X : PowerSeries C) ^ (K + 1) ∣
      (B : PowerSeries C) * ρ ^ j - PowerSeries.C (σ ^ j) * (R : PowerSeries C) *
        (S.p : PowerSeries C) ^ l := by
    have e : (B : PowerSeries C) * ρ ^ j - PowerSeries.C (σ ^ j) * (R : PowerSeries C) *
        (S.p : PowerSeries C) ^ l = (B : PowerSeries C) * (ρ ^ j - q ^ j) -
          PowerSeries.C (σ ^ j) * ((R * S.p ^ l - B * Pq ^ j : C[X]) : PowerSeries C) := by
      rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_pow, hq, mul_pow, ← map_pow]
      ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left (dvd_trans hρq (sub_dvd_pow_sub_pow ρ q j)) _)
      (Dvd.dvd.mul_left (hXdvd _ h2) _)
  have hpu : IsUnit ((S.p : PowerSeries C) ^ l) := by
    refine IsUnit.pow l (PowerSeries.isUnit_iff_constantCoeff.mpr ?_)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact hp0.isUnit
  obtain ⟨D, hD⟩ := hdvd
  obtain ⟨uu, huu⟩ := hpu
  set G : PowerSeries C := PowerSeries.C (σ ^ j) * (R : PowerSeries C) +
    PowerSeries.X ^ (K + 1) * ((↑uu⁻¹ : PowerSeries C) * D) with hG
  have hBG : (B : PowerSeries C) * ρ ^ j = G * (S.p : PowerSeries C) ^ l := by
    have h3 : (↑uu⁻¹ : PowerSeries C) * (S.p : PowerSeries C) ^ l = 1 := by
      rw [← huu]; exact Units.inv_mul uu
    rw [hG]
    linear_combination hD - (PowerSeries.X ^ (K + 1) * D) * h3
  have hp0s : ofPowerSeries ℤ C ((S.p : PowerSeries C) ^ l) ≠ 0 := by
    rw [← huu]
    exact (map_ne_zero_iff _ (ofPowerSeries_injective (Γ := ℤ) (R := C))).mpr uu.ne_zero
  have hser2 : Φ * single (kt : ℤ) (1 : C) = ofPowerSeries ℤ C G := by
    have e1 : ofPowerSeries ℤ C ((X : C[X]) : PowerSeries C) ^ kt = single (kt : ℤ) (1 : C) := by
      rw [Polynomial.coe_X, ← map_pow, ofPowerSeries_X_pow]
    rw [e1, ← map_pow, ← map_pow, ← map_mul, hBG, map_mul, ← mul_assoc] at hser
    exact mul_right_cancel₀ hp0s hser
  have hcoef : Φ.coeff ((i : ℤ) - (kt : ℤ)) = σ ^ j * R.coeff i := by
    have e2 := HahnSeries.coeff_mul_single_add (r := (1 : C)) (x := Φ)
      (a := (i : ℤ) - (kt : ℤ)) (b := (kt : ℤ))
    rw [sub_add_cancel, hser2, mul_one, ofPowerSeries_apply_coeff] at e2
    rw [← e2, hG, map_add, PowerSeries.coeff_C_mul, Polynomial.coeff_coe,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]
  rw [hcoef] at hV₁
  have hσj : (σ ^ j)′ = 0 := by rw [Derivation.leibniz_pow, hσ]; simp
  have hσj0 : σ ^ j ≠ 0 := pow_ne_zero _ hσ0
  refine ⟨V₀ * (σ ^ j)⁻¹, ?_⟩
  have hinv : ((σ ^ j)⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, hσj]; simp
  have hR : R.coeff i = (σ ^ j)⁻¹ * (V₀′ + b * (((i : ℤ) - (kt : ℤ) : ℤ) : C) * V₀) := by
    rw [← hV₁, inv_mul_cancel_left₀ hσj0]
  rw [Derivation.leibniz, hinv, smul_zero, zero_add, smul_eq_mul, hR]
  ring

end SuperData

end Differential

open Polynomial Differential IntermediateField

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX IntermediateField

universe u

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- The coefficients of index `≤ K` of a polynomial code vanish. -/
def lowZero (m K : ℕ) (P : GPoly (LC m)) : Bool :=
  (List.range (K + 1)).all fun i ↦ (MO Fc ks m).isZero (P.getD i (MO Fc ks m).zero)

/-- The potential `(i − k) g′` of the equation of the coefficient of index `i − k`. -/
def serFr (m : ℕ) (g : LC m) (i kt : ℕ) : FRep (LC m) :=
  ⟨(MO Fc ks m).mul (mcst Fc ks m ((i : ℚ) - (kt : ℚ))) g, []⟩

/-- **The checker of the coefficient criterion** for `∫ B θʲ/(tᵏ Aˡ)`, `θⁿ = A`, `t = exp g` on
top: a truncated branch over `t = 0` (`A ≡ κ Pⁿ` modulo `t^{K+1}`, `κ` a non-zero rational), the
truncated expansion `R` (`R Aˡ ≡ B Pʲ`), and an index `i ≤ K`, `i ≠ k`, whose coefficient
equation `V′ + (i − k) g′ V = Rᵢ` has no solution one level down. `P`, `R`, `κ`, `K`, `i` are
untrusted; `true` certifies that the integral is not elementary. -/
def krSer (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (κ : ℚ) (K i : ℕ)
    (P R : GPoly (LC m)) : Bool :=
  let O := MO Fc ks m
  decide (0 < n) && decide (κ ≠ 0) && decide (i ≤ K) && decide (i ≠ kt) &&
    !O.isZero (A.getD 0 O.zero) &&
    lowZero Fc ks m K (GPoly.sub O A (GPoly.smul O (mcst Fc ks m κ) (powG O P n))) &&
    lowZero Fc ks m K (GPoly.sub O (GPoly.mul O R (powG O A l)) (GPoly.mul O B (powG O P j))) &&
    !rdeOKFr Fc ks lv m (serFr Fc ks m g i kt) (redL Fc ks m (R.getD i O.zero))

/-- The binomial series `(1 + u)^e` modulo `t^{K+1}` (untrusted), coefficients reduced. -/
def binomSerU (m K : ℕ) (e : ℚ) (u : GPoly (LC m)) : GPoly (LC m) :=
  let O := MO Fc ks m
  ((List.range K).foldl (fun (st : GPoly (LC m) × GPoly (LC m)) (q : ℕ) ↦
      let t := rP Fc ks m ((GPoly.smul O (mcst Fc ks m ((e - (q : ℚ)) / ((q : ℚ) + 1)))
        (GPoly.mul O st.1 u)).take (K + 1))
      (t, rP Fc ks m (GPoly.add O st.2 t))) ([O.one], [O.one])).2

/-- **The proposer of the coefficient criterion** (untrusted): `z` with `zⁿ A(0) = κ` constant
(`krZ`), the branch `P = z⁻¹ (A/A(0))^{1/n}` and the expansion
`R = B z⁻ʲ A(0)⁻ˡ (A/A(0))^{j/n − l}` modulo `t^{K+1}` by the binomial series, and the first
index whose coefficient equation has no solution. -/
def krSerPropose (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l K : ℕ) :
    Option (ℚ × ℕ × GPoly (LC m) × GPoly (LC m)) :=
  let O := MO Fc ks m
  match krZ Fc ks lv m n A with
  | none => none
  | some z =>
    let a0 := A.getD 0 O.zero
    let κ := (ratValC Fc ks m (O.mul (powC O z n) a0)).getD 0
    if κ = 0 then none else
    let β := redL Fc ks m (O.inv z)
    let a0i := redL Fc ks m (O.inv a0)
    let u : GPoly (LC m) := O.zero :: (A.drop 1).map fun c ↦ redL Fc ks m (O.mul c a0i)
    let P := rP Fc ks m (GPoly.smul O β (binomSerU Fc ks m K (1 / (n : ℚ)) u))
    let cR := redL Fc ks m (O.mul (powC O β j) (powC O a0i l))
    let R := rP Fc ks m ((GPoly.smul O cR
      (GPoly.mul O B (binomSerU Fc ks m K ((j : ℚ) / (n : ℚ) - (l : ℚ)) u))).take (K + 1))
    ((List.range (K + 1)).find? fun i ↦
      i != kt && !O.isZero (R.getD i O.zero) &&
        !rdeOKFr Fc ks lv m (serFr Fc ks m g i kt) (redL Fc ks m (R.getD i O.zero))).map
      fun i ↦ (κ, i, P, R)

/-- **The negative decision by the coefficient criterion** on the proposed certificate
(expansion modulo `t^{k+5}`): `some false` (not elementary), or `none`. -/
def krSerAuto (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) : Option Bool :=
  match krSerPropose Fc ks lv m n j g A B kt l (kt + 4) with
  | some c => if krSer Fc ks lv m n j g A B kt l c.1 (kt + 4) c.2.1 c.2.2.1 c.2.2.2 then some false
      else none
  | none => none

namespace MTower

variable {Fc} {ks} {lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

lemma coeff_toPoly_getD (m : ℕ) (h : T.Tr m) (P : GPoly (LC m)) (i : ℕ) :
    (GPoly.toPoly (T.MP m h) P).coeff i = (T.MP m h).sem (P.getD i (MO Fc ks m).zero) := by
  rw [GPoly.coeff_toPoly]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> simp [(T.MP m h).sem_zero]

lemma lowZero_spec (m : ℕ) (h : T.Tr m) (K : ℕ) (P : GPoly (LC m))
    (hz : lowZero Fc ks m K P = true) :
    ∀ i ≤ K, (GPoly.toPoly (T.MP m h) P).coeff i = 0 := by
  intro i hi
  rw [T.coeff_toPoly_getD m h, ← (T.MP m h).isZero_iff]
  exact List.all_eq_true.mp hz i (List.mem_range.mpr (by omega))

lemma serFr_ok (m : ℕ) (h : T.Tr m) (g : LC m) (i kt : ℕ) :
    FRepOK (T.MP m h) (serFr Fc ks m g i kt) := by
  intro cw hcw
  simp [serFr] at hcw

lemma sem_serFr (m : ℕ) (h : T.Tr m) (g : LC m) (i kt : ℕ) :
    (T.MP m h).sem (fCode (MO Fc ks m) (serFr Fc ks m g i kt)) =
      ((((i : ℚ) - (kt : ℚ) : ℚ)) : T.F m) * ((T.MP m h).sem g)′ := by
  rw [sem_fCode, logSumV]
  simp only [serFr, List.map_nil, List.sum_nil, add_zero]
  rw [(T.MP m h).sem_mul, T.sem_mcst, Derivation.leibniz, T.deriv_ratCast]
  simp only [smul_eq_mul, mul_zero, add_zero]

set_option maxHeartbeats 1600000 in
-- the transfer of the coefficient criterion to the tower
/-- **`krSer` is correct, for every certificate**: when it answers `true`, `∫ B θʲ/(tᵏ Aˡ)` is
not elementary, for every realization of the tower and every `n`-th root `θ` of `A` generating
the field. No condition on `gcd(n, deg A)`, on `gcd(j, n)` or on the kernels. -/
theorem krSer_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (κ : ℚ) (K i : ℕ) (P R : GPoly (LC m))
    (hchk : krSer Fc ks lv m n j g A B kt l κ K i P R = true) :
    ¬HasElementaryIntegral (T.evP m B / (T.ts m ^ kt * T.evP m A ^ l) * θ ^ j) := by
  classical
  intro hf
  unfold krSer at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hn0, hκ⟩, hiK⟩, hikt⟩, ha0⟩, hl1⟩, hl2⟩, hrde⟩ := hchk
  obtain ⟨E, _, _, _, TE, θE, s, ζ, ι, sI, c, u, v, hTEn, hθE, hsn, hs', -, -, hcd, hu, hv, heq⟩ :=
    T.kr_lift m hn n hn0 A θ hθ hgen B kt l j hf κ hκ
  have MS := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : TE.Tr (m + 1) := MS.hyp.tr
  have hTm : TE.Tr m := hTr.of_succ
  have hcm : certC Fc ks lv m = true := by
    rw [certX_succ, Bool.and_eq_true] at hc; exact hc.1
  have MSm := TE.mspecs hmon hdeg lv m (by omega) hcm
  have hsq : Squarefree (GPoly.toPoly (TE.MP m hTm) A) :=
    GPoly.squarefreeCheck_sound (TE.MP m hTm) hsqc
  have hdegA : 0 < (GPoly.toPoly (TE.MP m hTm) A).natDegree := by
    rw [← degG_eq (TE.MP m hTm) A]; exact hdegpos
  set S := TE.krS m hTr A hsq hdegA n hn0 θE hθE with hS
  have hx := TE.krS_hx m hTr A hsq hdegA n hn0 θE hθE (by omega) hk
  -- the constant `ⁿ√κ` in `Fₘ`
  obtain ⟨c0, hc0⟩ := TE.hconst s hs'
  set sF : TE.F m := ⟨s, hc0 ▸ TE.const_mem m c0⟩ with hsFd
  have hsF : sF ^ n = ((κ : ℚ) : TE.F m) := Subtype.ext (by simpa using hsn)
  have hsF' : sF′ = 0 := Subtype.ext (by rw [MTower.coe_deriv]; simpa using hs')
  have hκF : (TE.MP m hTm).sem (mcst Fc ks m κ) = sF ^ n := by rw [TE.sem_mcst m hTm, hsF]
  -- the certificates on the polynomials
  have h1 := TE.lowZero_spec m hTm K _ hl1
  have h2 := TE.lowZero_spec m hTm K _ hl2
  simp only [GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_smul, toPoly_powG_XE, hκF] at h1 h2
  have hp0 : (GPoly.toPoly (TE.MP m hTm) A).coeff 0 ≠ 0 := by
    rw [TE.coeff_toPoly_getD m hTm]
    intro h0
    rw [← (TE.MP m hTm).isZero_iff] at h0
    rw [h0] at ha0; exact Bool.noConfusion ha0
  have haev : ∀ q, TE.evP m q = aeval (TE.ts m) (GPoly.toPoly (TE.MP m hTm) q) := fun q ↦
    (TE.aeval_toPoly (TE.MP m hTm) (TE.sem_MP m hTm) q).symm
  have heq' : aeval S.x (GPoly.toPoly (TE.MP m hTm) B) /
      (S.x ^ kt * aeval S.x S.p ^ l) * S.y ^ j = v′ + ∑ i ∈ sI, c i * logDeriv (u i) := by
    rw [← heq, haev B, haev A]; rfl
  obtain ⟨V, hV⟩ := S.coeff_criterion ((TE.val m g)′) hx (TE.keS_constC m) sF hsF'
    (GPoly.toPoly (TE.MP m hTm) P) (GPoly.toPoly (TE.MP m hTm) R)
    (GPoly.toPoly (TE.MP m hTm) B) kt l j K i hiK hikt hp0 h1 h2 sI c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, TE.krS_mem m hTr A hsq hdegA n hn0 θE hθE _ (hu i hi).2⟩) v
    (TE.krS_mem m hTr A hsq hdegA n hn0 θE hθE _ hv) heq'
  have hsol : rdeOKFr Fc ks lv m (serFr Fc ks m g i kt)
      (redL Fc ks m (R.getD i (MO Fc ks m).zero)) = true := by
    refine (TE.rdeOKFr_iff m hTm _ (MSm.rde _ (TE.serFr_ok m hTm g i kt)) _).mp ⟨V, ?_⟩
    rw [TE.sem_serFr m hTm g i kt, TE.sem_redL' m hTm, ← TE.coeff_toPoly_getD m hTm, ← hV]
    have hval : TE.val m g = (TE.MP m hTm).sem g := Subtype.ext (TE.sem_MP m hTm g).symm
    rw [hval]
    push_cast
    ring
  rw [hsol] at hrde
  exact Bool.noConfusion hrde

/-- **`krSerAuto` is correct**: its answer (always `false`) is the decision. -/
theorem krSerAuto_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (b : Bool)
    (hdec : krSerAuto Fc ks lv m n j g A B kt l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ kt * T.evP m A ^ l) * θ ^ j) ↔ b = true := by
  unfold krSerAuto at hdec
  split at hdec
  · split_ifs at hdec with hchk
    obtain rfl := (Option.some.inj hdec).symm
    exact ⟨fun hf ↦ absurd hf (T.krSer_correct hmon hdeg m hn hc hk n j A hsqc hdegpos θ hθ hgen
      B kt l _ _ _ _ _ hchk), fun h ↦ Bool.noConfusion h⟩
  · cases hdec

end MTower

end Curves.MT
