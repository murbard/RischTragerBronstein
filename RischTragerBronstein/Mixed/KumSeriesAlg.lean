import RischTragerBronstein.Mixed.KumSeriesInf
import RischTragerBronstein.Elementary.TraceDeriv

/-!
# The coefficient criterion along a branch over an algebraic extension (a213)

`Mixed/KumSeries.lean` (a190) refutes `∫ B θʲ/(tᵏ Aˡ)`, `θⁿ = A(t)`, `t = exp g` on top of a
tower, along a branch of `θ` over `t = 0` **rational** over the level below `Fₘ`: it needs
`A(0) = κ βⁿ` with `β ∈ Fₘ`. When `A(0)` is not an `n`-th power in `Fₘ`
(`1/(eˣ + log x)^{7/3}`, `(e^{3x} + x)/(e^{2x} + eˣ + log x)^{5/3}`,
`1/(eˣ + log log x)^{4/3}`), the branch still exists over the finite extension `K = Fₘ(β)`,
`βⁿ = a₀ = A(0)`: `θ = β P(t)`, `P = (A/a₀)^{1/n} ∈ Fₘ[[t]]`. The derivation of `K((X))` is still
`δ + g′ X d/dX`, diagonal on the coefficients, so Liouville's theorem gives, for every index
`q ≠ 0`, `V ∈ K` with `V′ + q g′ V = βʲ Rᵢ` (`q = i − k`, `R` the expansion of `B Pʲ/Aˡ`,
coefficients in `Fₘ`). Two steps bring this down to `Fₘ`:

* **untwisting**: `W = V/βʲ` satisfies `W′ + (q g′ + (j/n) a₀′/a₀) W = Rᵢ`, since
  `β′/β = a₀′/(n a₀)` (`untwist`);
* **descent by the trace**: an equation `W′ + p W = r` with `p, r ∈ Fₘ` and a solution in a finite
  extension has one in `Fₘ`, namely `Tr(W)/[K : Fₘ]` (`rde_descent`, from `trace_deriv`).

So a coefficient equation `W′ + (q g′ + (j/n) a₀′/a₀) W = Rᵢ` without solution in `Fₘ` (the
tower's certified Risch solver `rdeOKFr`, with the logarithmic term `(j/n) a₀′/a₀` in its
potential) proves that the integral is not elementary. When `a₀ = κ βⁿ` this is a190's
criterion again (`W = β^{-j} V`), so the new checker subsumes the rational case; it is tried after
it, to keep a190's certificates unchanged.

* `Differential.rde_descent`, `Differential.untwist`;
* `SuperData.coeff_liouville_zeroK`: a190's `coeff_liouville_zero` with the series over any
  differential extension `K` of the base;
* `SuperData.coeff_criterionAlg`: the criterion from truncations `p ≡ p(0) Pⁿ`, `R pˡ ≡ B Pʲ`;
* `MTower.krSerB_correct`, `MTower.krSerAuto3_correct`: the checker on the tower, and the
  combination `krSerAuto2` (a190) then `krSerBAuto` (this file).
-/

open Polynomial HahnSeries LaurentSeries IntermediateField

set_option linter.unusedSectionVars false

namespace Differential

section Descent

variable {K L : Type*} [Field K] [Field L] [Differential K] [Differential L] [Algebra K L]
  [DifferentialAlgebra K L] [CharZero K] [FiniteDimensional K L]

/-- **Descent of a Risch equation through a finite extension**: if `W′ + p W = r`, `p, r ∈ K`,
has a solution in a finite extension `L`, then `Tr(W)/[L : K]` is a solution in `K`. -/
theorem rde_descent (p r : K) (W : L) (hW : W′ + algebraMap K L p * W = algebraMap K L r) :
    ∃ W₀ : K, W₀′ + p * W₀ = r := by
  have hd0 : (Module.finrank K L : K) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  have h := congrArg (Algebra.trace K L) hW
  rw [map_add, trace_deriv, ← Algebra.smul_def, LinearMap.map_smul_of_tower,
    Algebra.trace_algebraMap, smul_eq_mul, nsmul_eq_mul] at h
  set τ := Algebra.trace K L W with hτ
  have hc : ((Module.finrank K L : K)⁻¹)′ = 0 := by
    rw [Derivation.leibniz_inv, Derivation.map_natCast]; simp
  refine ⟨(Module.finrank K L : K)⁻¹ * τ, ?_⟩
  rw [Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul]
  field_simp
  linear_combination h

end Descent

section Untwist

variable {C K : Type*} [Field C] [Field K] [Differential C] [Differential K] [Algebra C K]
  [DifferentialAlgebra C K] [CharZero K]

/-- `β′ n βⁿ = β (βⁿ)′`, in the form used below: from `βⁿ = γ`, `n γ β′ = β γ′`. -/
lemma deriv_root_mul (n : ℕ) (hn : 0 < n) (β γ : K) (hβ : β ^ n = γ) :
    β′ * ((n : K) * γ) = β * γ′ := by
  have hd := congrArg (fun w ↦ w′) hβ
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at hd
  rw [← hd, ← hβ]
  have : β ^ n = β ^ (n - 1) * β := by
    rw [← pow_succ]; congr 1; omega
  rw [this]; ring

/-- `(βʲ)′ n γ = j βʲ γ′` when `βⁿ = γ`. -/
lemma deriv_root_pow_mul (n : ℕ) (hn : 0 < n) (β γ : K) (hβ : β ^ n = γ) :
    ∀ j : ℕ, (β ^ j)′ * ((n : K) * γ) = (j : K) * β ^ j * γ′
  | 0 => by simp
  | j + 1 => by
    have ih := deriv_root_pow_mul n hn β γ hβ j
    have h1 := deriv_root_mul n hn β γ hβ
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination β ^ j * h1 + β * ih

/-- **Untwisting**: `βⁿ = a₀ ≠ 0` in `K ⊇ C`, `V′ + q V = βʲ r` (`q, r ∈ C`) give
`W = V/βʲ` with `W′ + (q + (j/n) a₀′/a₀) W = r`. -/
lemma untwist (n j : ℕ) (hn : 0 < n) (a0 : C) (ha0 : a0 ≠ 0) (β : K)
    (hβ : β ^ n = algebraMap C K a0) (q r : C) (V : K)
    (hV : V′ + algebraMap C K q * V = β ^ j * algebraMap C K r) :
    ∃ W : K, W′ + algebraMap C K (q + ((j : ℚ) / n : ℚ) * (a0′ / a0)) * W = algebraMap C K r := by
  have hγ0 : algebraMap C K a0 ≠ 0 := (map_ne_zero_iff _ (algebraMap C K).injective).mpr ha0
  have hβ0 : β ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hβ; exact hγ0 hβ.symm
  have hP0 : β ^ j ≠ 0 := pow_ne_zero _ hβ0
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast hn.ne'
  have hP := deriv_root_pow_mul n hn β (algebraMap C K a0) hβ j
  rw [deriv_algebraMap] at hP
  set P := β ^ j with hPd
  set γ := algebraMap C K a0 with hγd
  obtain ⟨W, hVW⟩ : ∃ W : K, V = W * P := ⟨V * P⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hP0, mul_one]⟩
  rw [hVW, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hV
  refine ⟨W, ?_⟩
  have hcoef : ((n : K) * γ) * ((((j : ℚ) / n : ℚ) : K) * (algebraMap C K a0′ / γ)) =
      (j : K) * algebraMap C K a0′ := by
    push_cast
    field_simp
  have hsplit : algebraMap C K (q + ((j : ℚ) / n : ℚ) * (a0′ / a0)) =
      algebraMap C K q + (((j : ℚ) / n : ℚ) : K) * (algebraMap C K a0′ / γ) := by
    rw [RingHom.map_add, RingHom.map_mul, map_ratCast, map_div₀]
  have key : (P * ((n : K) * γ)) *
      (W′ + algebraMap C K (q + ((j : ℚ) / n : ℚ) * (a0′ / a0)) * W - algebraMap C K r) = 0 := by
    rw [hsplit]
    linear_combination ((n : K) * γ) * hV - W * hP + (P * W) * hcoef
  have hne : P * ((n : K) * γ) ≠ 0 := mul_ne_zero hP0 (mul_ne_zero hn0 hγ0)
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)

end Untwist

end Differential

namespace Differential

namespace SuperData

open Curves

variable {C L : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable (S : SuperData C L) (b : C) (hx : S.x′ = aeval S.x (Polynomial.C b * X))

lemma branchSub_one_zeroK {K : Type*} [Field K] [Algebra C K] (Q : C[X]) :
    branchSub (C := C) 1 (0 : K) Q =
      ofPowerSeries ℤ K ((Q.map (algebraMap C K) : K[X]) : PowerSeries K) := by
  rw [branchSub_apply]
  simp

include hx in
/-- **a190's coefficient criterion at `x = 0`, with the branch over an extension `K`** of the
base: if `f = v′ + ∑ cᵢ uᵢ′/uᵢ` in `C(x, y)` (constants `cᵢ`), then along a branch
`Y ∈ K((X))` over `x = 0` every coefficient of index `k ≠ 0` of `f` is `V′ + k b V`, `V ∈ K`. -/
theorem coeff_liouville_zeroK {K : Type*} [Field K] [CharZero K] [Algebra C K] [Differential K]
    (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)
    (hconstC : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
    (Y : LaurentSeries K) (hY : Y ^ S.n = branchSub (C := C) 1 (0 : K) S.p)
    {ι : Type*} (I : Finset ι) (c u : ι → L) (hc : ∀ i ∈ I, (c i)′ = 0)
    (hu : ∀ i ∈ I, u i ≠ 0 ∧ u i ∈ C⟮S.x⟯⟮S.y⟯) (v f : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (hf : f ∈ C⟮S.x⟯⟮S.y⟯) (heq : f = v′ + ∑ i ∈ I, c i * logDeriv (u i)) (k : ℤ) (hk : k ≠ 0) :
    ∃ V : K, (S.embG (branchSub 1 0) (branchSub_injective 1 one_pos 0) Y hY ⟨f, hf⟩).coeff k =
      V′ + algebraMap C K b * k * V := by
  classical
  set T := C⟮S.x⟯⟮S.y⟯
  set φ := S.embG (branchSub 1 0) (branchSub_injective 1 one_pos 0) Y hY with hφ
  have hdc := S.derivClosedXYW (Polynomial.C b * X) hx
  have hs : zeroSpeedE (K := K) b 1 = single (1 : ℤ) (algebraMap C K b) := by
    simp [zeroSpeedE]
  have hd : ∀ w (hw : w ∈ T), φ ⟨w′, hdc w hw⟩ =
      dS (single (1 : ℤ) (algebraMap C K b)) (φ ⟨w, hw⟩) := by
    intro w hw
    have := S.embG_dSW (K := K) (Polynomial.C b * X) hx hK (zeroSpeedE b 1)
      (HahnSeries.C 0 + single ((1 : ℕ) : ℤ) 1) (dS_zeroSpeedE b 1 one_pos) (branchSub 1 0)
      (branchSub_injective 1 one_pos 0) (fun P ↦ by rw [branchSub_eq_subst]) Y hY w hw
    rw [hs] at this
    exact this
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
  have hcst : ∀ i, φ ⟨algebraMap C L (c0 i), S.const_mem (c0 i)⟩ =
      HahnSeries.C (algebraMap C K (c0 i)) := fun i ↦ by
    let _ := algebraAdjoinSimple (F := C) S.x
    have e : (⟨algebraMap C L (c0 i), S.const_mem (c0 i)⟩ : T) =
        algebraMap C⟮S.x⟯ T (algebraMap C[X] C⟮S.x⟯ (Polynomial.C (c0 i))) :=
      Subtype.ext (by
        show algebraMap C L (c0 i) = ((algebraMap C[X] C⟮S.x⟯ (Polynomial.C (c0 i)) : C⟮S.x⟯) : L)
        rw [algebraMap_adjoinSimple, aeval_C])
    rw [e, S.embG_algebraMap, S.embXG_algebraMap, branchSub_eq_subst, substHom_C]
  choose Vi hVi using fun i ↦
    coeff_logDeriv_tw (algebraMap C K b) (φ ⟨u' i, hu'm i⟩) (hφ0 i) k hk
  refine ⟨(φ ⟨v, hv⟩).coeff k + ∑ i ∈ I, algebraMap C K (c0 i) * Vi i, ?_⟩
  rw [hT, map_add, map_sum, hd v hv, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    coeff_dS_single_one, map_add, map_sum, mul_add, Finset.mul_sum, add_add_add_comm,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_div₀, hd _ (hu'm i), hcst, C_mul_coeff, hVi, Derivation.leibniz, hK, hc0d,
    map_zero, smul_eq_mul, smul_eq_mul]
  ring

include hx in
/-- **The coefficient criterion along a branch over an extension `K`.** On `yⁿ = p(x)`,
`x′ = b x`, with `βⁿ = p(0)` in a differential extension `K` of `C`, `p ≡ p(0) Pⁿ` and
`R pˡ ≡ B Pʲ` modulo `X^{K+1}` (`P`, `R`, `B` over `C`), so that `y = β P + O(X^{K+1})` along a
branch over `x = 0`: if `B yʲ/(xᵏ pˡ) = v′ + ∑ cᵢ uᵢ′/uᵢ`, then for `i ≤ K`, `i ≠ k`, the equation
`V′ + (i − k) b V = βʲ Rᵢ` has a solution `V ∈ K`. -/
theorem coeff_criterionAlg {K : Type*} [Field K] [CharZero K] [Algebra C K] [Differential K]
    (hK : ∀ c : C, (algebraMap C K c)′ = algebraMap C K c′)
    (hconstC : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
    (β : K) (hβn : β ^ S.n = algebraMap C K (S.p.coeff 0))
    (Pq R B : C[X]) (kt l j Kt i : ℕ) (hi : i ≤ Kt) (hik : i ≠ kt)
    (hp0 : S.p.coeff 0 ≠ 0)
    (h1 : ∀ i' ≤ Kt, (S.p - Polynomial.C (S.p.coeff 0) * Pq ^ S.n).coeff i' = 0)
    (h2 : ∀ i' ≤ Kt, (R * S.p ^ l - B * Pq ^ j).coeff i' = 0)
    {ι : Type*} (I : Finset ι) (c u : ι → L) (hc : ∀ i ∈ I, (c i)′ = 0)
    (hu : ∀ i ∈ I, u i ≠ 0 ∧ u i ∈ C⟮S.x⟯⟮S.y⟯) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : aeval S.x B / (S.x ^ kt * aeval S.x S.p ^ l) * S.y ^ j =
      v′ + ∑ i ∈ I, c i * logDeriv (u i)) :
    ∃ V : K, V′ + algebraMap C K b * (((i : ℤ) - (kt : ℤ) : ℤ) : K) * V =
      β ^ j * algebraMap C K (R.coeff i) := by
  classical
  set T := C⟮S.x⟯⟮S.y⟯
  set ι' := algebraMap C K with hι'
  have hnK : (S.n : K) ≠ 0 := S.hnK K
  -- everything mapped to `K`
  set pK : K[X] := S.p.map ι' with hpK
  set PK : K[X] := Pq.map ι' with hPK
  set RK : K[X] := R.map ι' with hRK
  set BK : K[X] := B.map ι' with hBK
  have h1K : ∀ i' ≤ Kt, (pK - Polynomial.C (ι' (S.p.coeff 0)) * PK ^ S.n).coeff i' = 0 := by
    intro i' hi'
    have e : pK - Polynomial.C (ι' (S.p.coeff 0)) * PK ^ S.n =
        (S.p - Polynomial.C (S.p.coeff 0) * Pq ^ S.n).map ι' := by
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    rw [e, Polynomial.coeff_map, h1 i' hi', map_zero]
  have h2K : ∀ i' ≤ Kt, (RK * pK ^ l - BK * PK ^ j).coeff i' = 0 := by
    intro i' hi'
    have e : RK * pK ^ l - BK * PK ^ j = (R * S.p ^ l - B * Pq ^ j).map ι' := by
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_pow]
    rw [e, Polynomial.coeff_map, h2 i' hi', map_zero]
  have hpK0 : pK.coeff 0 = ι' (S.p.coeff 0) := by rw [hpK, Polynomial.coeff_map]
  have hp0K : pK.coeff 0 ≠ 0 := by
    rw [hpK0]; exact (map_ne_zero_iff _ ι'.injective).mpr hp0
  -- the constant coefficients
  have hpow0 : (PK ^ S.n).coeff 0 = PK.coeff 0 ^ S.n := by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
  have hp0' : pK.coeff 0 = (β * PK.coeff 0) ^ S.n := by
    have h10 := h1K 0 (Nat.zero_le _)
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hpow0, ← hpK0] at h10
    rw [mul_pow, hβn, ← hpK0]; exact sub_eq_zero.mp h10
  have hβ : β * PK.coeff 0 ≠ 0 := fun h0 ↦ hp0K (by rw [hp0', h0, zero_pow S.hn.ne'])
  -- the branch
  obtain ⟨ρ, hρn, hρ0⟩ := LaurentSeries.exists_pow_eq S.n S.hn hnK (pK : PowerSeries K)
    (β * PK.coeff 0) hβ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hp0'])
  set q : PowerSeries K := PowerSeries.C β * (PK : PowerSeries K) with hq
  have hq0 : PowerSeries.constantCoeff q = β * PK.coeff 0 := by
    rw [hq, map_mul, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  have hXdvd : ∀ Q : K[X], (∀ i' ≤ Kt, Q.coeff i' = 0) →
      (PowerSeries.X : PowerSeries K) ^ (Kt + 1) ∣ (Q : PowerSeries K) := fun Q hQ ↦
    PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ by
      rw [Polynomial.coeff_coe]; exact hQ m (by omega)
  have hρq : (PowerSeries.X : PowerSeries K) ^ (Kt + 1) ∣ ρ - q := by
    refine ps_root_approx S.n hnK (Kt + 1) ρ q (by rw [hρ0, hq0]) (by rw [hq0]; exact hβ) ?_
    have := hXdvd _ h1K
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C] at this
    rw [hρn, hq, mul_pow, ← map_pow, hβn]
    exact this
  set Y : LaurentSeries K := ofPowerSeries ℤ K ρ with hYd
  have hY : Y ^ S.n = branchSub (C := C) 1 (0 : K) S.p := by
    rw [hYd, ← map_pow, hρn, branchSub_one_zeroK]
  set φ := S.embG (branchSub 1 0) (branchSub_injective 1 one_pos 0) Y hY with hφ
  -- the function and its expansion
  have hx0 : S.x ≠ 0 := S.htr.ne_zero
  have hpx0 : aeval S.x S.p ≠ 0 := fun h0 ↦ S.htr ⟨_, S.hsq.ne_zero, h0⟩
  have hpoly : ∀ Q : C[X], aeval S.x Q ∈ T := fun Q ↦ by
    let _ := algebraAdjoinSimple (F := C) S.x
    exact IntermediateField.algebraMap_mem _
      (⟨aeval S.x Q, by rw [← algebraMap_adjoinSimple (F := C) S.x Q]; exact SetLike.coe_mem _⟩ :
        C⟮S.x⟯)
  have hφpoly : ∀ Q : C[X], φ ⟨aeval S.x Q, hpoly Q⟩ =
      ofPowerSeries ℤ K ((Q.map ι' : K[X]) : PowerSeries K) := by
    intro Q
    let _ := algebraAdjoinSimple (F := C) S.x
    have e : (⟨aeval S.x Q, hpoly Q⟩ : T) = algebraMap C⟮S.x⟯ T (algebraMap C[X] C⟮S.x⟯ Q) :=
      Subtype.ext (by
        show aeval S.x Q = ((algebraMap C[X] C⟮S.x⟯ Q : C⟮S.x⟯) : L)
        rw [algebraMap_adjoinSimple])
    rw [e, S.embG_algebraMap, S.embXG_algebraMap, branchSub_one_zeroK]
  have hfm : aeval S.x B / (S.x ^ kt * aeval S.x S.p ^ l) * S.y ^ j ∈ T :=
    mul_mem (div_mem (hpoly B) (mul_mem (pow_mem (by simpa using hpoly X) kt)
      (pow_mem (hpoly S.p) l))) (pow_mem (mem_adjoin_simple_self _ _) j)
  have hk : ((i : ℤ) - (kt : ℤ)) ≠ 0 := by omega
  obtain ⟨V₀, hV₀⟩ := S.coeff_liouville_zeroK b hx hK hconstC Y hY I c u hc hu v _ hv hfm heq _ hk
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
      V₀′ + algebraMap C K b * (((i : ℤ) - (kt : ℤ) : ℤ) : K) * V₀ := hV₀
  generalize φ ⟨_, hfm⟩ = Φ at hser hV₁
  rw [show (X : C[X]).map ι' = (X : K[X]) from Polynomial.map_X _] at hser
  -- power series: `B ρʲ = pˡ (βʲ R + X^{K+1} D)`
  have hdvd : (PowerSeries.X : PowerSeries K) ^ (Kt + 1) ∣
      (BK : PowerSeries K) * ρ ^ j - PowerSeries.C (β ^ j) * (RK : PowerSeries K) *
        (pK : PowerSeries K) ^ l := by
    have e : (BK : PowerSeries K) * ρ ^ j - PowerSeries.C (β ^ j) * (RK : PowerSeries K) *
        (pK : PowerSeries K) ^ l = (BK : PowerSeries K) * (ρ ^ j - q ^ j) -
          PowerSeries.C (β ^ j) * ((RK * pK ^ l - BK * PK ^ j : K[X]) : PowerSeries K) := by
      rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_pow, hq, mul_pow, ← map_pow]
      ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left (dvd_trans hρq (sub_dvd_pow_sub_pow ρ q j)) _)
      (Dvd.dvd.mul_left (hXdvd _ h2K) _)
  have hpu : IsUnit ((pK : PowerSeries K) ^ l) := by
    refine IsUnit.pow l (PowerSeries.isUnit_iff_constantCoeff.mpr ?_)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact hp0K.isUnit
  obtain ⟨D, hD⟩ := hdvd
  obtain ⟨uu, huu⟩ := hpu
  set G : PowerSeries K := PowerSeries.C (β ^ j) * (RK : PowerSeries K) +
    PowerSeries.X ^ (Kt + 1) * ((↑uu⁻¹ : PowerSeries K) * D) with hG
  have hBG : (BK : PowerSeries K) * ρ ^ j = G * (pK : PowerSeries K) ^ l := by
    have h3 : (↑uu⁻¹ : PowerSeries K) * (pK : PowerSeries K) ^ l = 1 := by
      rw [← huu]; exact Units.inv_mul uu
    rw [hG]
    linear_combination hD - (PowerSeries.X ^ (Kt + 1) * D) * h3
  have hp0s : ofPowerSeries ℤ K ((pK : PowerSeries K) ^ l) ≠ 0 := by
    rw [← huu]
    exact (map_ne_zero_iff _ (ofPowerSeries_injective (Γ := ℤ) (R := K))).mpr uu.ne_zero
  have hser2 : Φ * single (kt : ℤ) (1 : K) = ofPowerSeries ℤ K G := by
    have e1 : ofPowerSeries ℤ K ((X : K[X]) : PowerSeries K) ^ kt = single (kt : ℤ) (1 : K) := by
      rw [Polynomial.coe_X, ← map_pow, ofPowerSeries_X_pow]
    rw [e1, ← map_pow, ← map_pow, ← map_mul, hBG, map_mul, ← mul_assoc] at hser
    exact mul_right_cancel₀ hp0s hser
  have hcoef : Φ.coeff ((i : ℤ) - (kt : ℤ)) = β ^ j * ι' (R.coeff i) := by
    have e2 := HahnSeries.coeff_mul_single_add (r := (1 : K)) (x := Φ)
      (a := (i : ℤ) - (kt : ℤ)) (b := (kt : ℤ))
    rw [sub_add_cancel, hser2, mul_one, ofPowerSeries_apply_coeff] at e2
    rw [← e2, hG, map_add, PowerSeries.coeff_C_mul, Polynomial.coeff_coe,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero, hRK, Polynomial.coeff_map]
  rw [hcoef] at hV₁
  exact ⟨V₀, hV₁.symm⟩

end SuperData

end Differential

open Polynomial Differential IntermediateField

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX IntermediateField

universe u

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)
  (lv : (m : ℕ) → LC m)

/-- The potential `(i − k) g′ + (j/n) a₀′/a₀` of the untwisted coefficient equation. -/
def serFrB (m : ℕ) (g : LC m) (i kt j n : ℕ) (a0 : LC m) : FRep (LC m) :=
  ⟨(MO Fc ks m).mul (mcst Fc ks m ((i : ℚ) - (kt : ℚ))) g, [(mcst Fc ks m ((j : ℚ) / n), a0)]⟩

/-- **The checker of the coefficient criterion over `Fₘ(ⁿ√A(0))`** for `∫ B θʲ/(tᵏ Aˡ)`,
`θⁿ = A`, `t = exp g` on top: `A(0) ≠ 0`, a truncated branch `A ≡ A(0) Pⁿ` and expansion
`R Aˡ ≡ B Pʲ` modulo `t^{K+1}`, and an index `i ≤ K`, `i ≠ k`, whose untwisted coefficient
equation `W′ + ((i − k) g′ + (j/n) A(0)′/A(0)) W = Rᵢ` has no solution one level down. `P`, `R`,
`K`, `i` are untrusted; `true` certifies that the integral is not elementary. -/
def krSerB (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) (K i : ℕ)
    (P R : GPoly (LC m)) : Bool :=
  let O := MO Fc ks m
  let a0 := A.getD 0 O.zero
  decide (0 < n) && decide (i ≤ K) && decide (i ≠ kt) && !O.isZero a0 &&
    lowZero Fc ks m K (GPoly.sub O A (GPoly.smul O a0 (powG O P n))) &&
    lowZero Fc ks m K (GPoly.sub O (GPoly.mul O R (powG O A l)) (GPoly.mul O B (powG O P j))) &&
    !rdeOKFr Fc ks lv m (serFrB Fc ks m g i kt j n (redL Fc ks m a0))
      (redL Fc ks m (R.getD i O.zero))

/-- **The proposer** (untrusted): `P = (A/A(0))^{1/n}` and `R = B A(0)⁻ˡ (A/A(0))^{j/n − l}`
modulo `t^{K+1}` by the binomial series on reduced codes, and the indices `i ≠ k` with `Rᵢ ≠ 0`,
the candidates for an untwisted coefficient equation without solution (the equation itself is
solved once, by the checker). No `n`-th root of `A(0)` is needed. -/
def krSerBPropose (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l K : ℕ) :
    Option (List ℕ × GPoly (LC m) × GPoly (LC m)) :=
  let O := MO Fc ks m
  let a0 := A.getD 0 O.zero
  if O.isZero a0 || GPoly.isZero O B then none else
  let a0i := redL Fc ks m (O.inv a0)
  let u : GPoly (LC m) := O.zero :: (A.drop 1).map fun c ↦ redL Fc ks m (O.mul c a0i)
  let P := binomSerU Fc ks m K (1 / (n : ℚ)) u
  let cR := redL Fc ks m (powC O a0i l)
  let R := rP Fc ks m ((GPoly.smul O cR
    (GPoly.mul O B (binomSerU Fc ks m K ((j : ℚ) / (n : ℚ) - (l : ℚ)) u))).take (K + 1))
  some ((List.range (K + 1)).filter fun i ↦ i != kt && !O.isZero (R.getD i O.zero), P, R)

/-- **The negative decision over `Fₘ(ⁿ√A(0))`** on the proposed certificate (expansion modulo
`t^{k+5}`, then cut at each candidate index `i` in turn: the checker runs modulo `t^{i+1}`,
where its zero tests on the unreduced powers `Pⁿ`, `Aˡ`, `Pʲ` are light): `some false`, or
`none`. -/
def krSerBAuto (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) : Option Bool :=
  match krSerBPropose Fc ks m n j g A B kt l (kt + 4) with
  | some c =>
    if c.1.any fun i ↦
      krSerB Fc ks lv m n j g A B kt l i i (c.2.1.take (i + 1)) (c.2.2.take (i + 1))
    then some false else none
  | none => none

/-- **The coefficient criterion on proposed certificates**: a190's rational branches (`t = 0`,
then `t = ∞`), then the branch over `Fₘ(ⁿ√A(0))`. -/
def krSerAuto3 (m n j : ℕ) (g : LC m) (A B : GPoly (LC m)) (kt l : ℕ) : Option Bool :=
  if GPoly.isZero (MO Fc ks m) B then none else
  (krSerAuto2 Fc ks lv m n j g A B kt l).orElse fun _ ↦ krSerBAuto Fc ks lv m n j g A B kt l

namespace MTower

variable {Fc} {ks} {lv}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

lemma serFrB_ok (m : ℕ) (h : T.Tr m) (g : LC m) (i kt j n : ℕ) (a0 : LC m) :
    FRepOK (T.MP m h) (serFrB Fc ks m g i kt j n a0) := by
  intro cw hcw
  simp only [serFrB, List.mem_singleton] at hcw
  subst hcw
  rw [T.sem_mcst, T.deriv_ratCast]

lemma sem_serFrB (m : ℕ) (h : T.Tr m) (g : LC m) (i kt j n : ℕ) (a0 : LC m) :
    (T.MP m h).sem (fCode (MO Fc ks m) (serFrB Fc ks m g i kt j n a0)) =
      ((((i : ℚ) - (kt : ℚ) : ℚ)) : T.F m) * ((T.MP m h).sem g)′ +
        (((j : ℚ) / n : ℚ) : T.F m) * logDeriv ((T.MP m h).sem a0) := by
  rw [sem_fCode, logSumV]
  simp only [serFrB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [(T.MP m h).sem_mul, T.sem_mcst, T.sem_mcst, Derivation.leibniz, T.deriv_ratCast]
  simp only [smul_eq_mul, mul_zero, add_zero]

set_option maxHeartbeats 1600000 in
-- the transfer of the criterion over `Fₘ(ⁿ√A(0))` to the tower
/-- **`krSerB` is correct, for every certificate**: when it answers `true`, `∫ B θʲ/(tᵏ Aˡ)` is
not elementary, for every realization of the tower and every `n`-th root `θ` of `A` generating
the field. No condition on `A(0)` beyond `A(0) ≠ 0`, none on `gcd(n, deg A)` or `gcd(j, n)`. -/
theorem krSerB_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (K i : ℕ) (P R : GPoly (LC m))
    (hchk : krSerB Fc ks lv m n j g A B kt l K i P R = true) :
    ¬HasElementaryIntegral (T.evP m B / (T.ts m ^ kt * T.evP m A ^ l) * θ ^ j) := by
  classical
  intro hf
  unfold krSerB at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hn0, hiK⟩, hikt⟩, ha0⟩, hl1⟩, hl2⟩, hrde⟩ := hchk
  obtain ⟨E, _, _, _, TE, θE, -, -, ι, sI, c, u, v, hTEn, hθE, -, -, -, -, hcd, hu, hv, heq⟩ :=
    T.kr_lift m hn n hn0 A θ hθ hgen B kt l j hf 1 one_ne_zero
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
  -- `a₀ = A(0)` and the root `β` of `Xⁿ − a₀` in a finite extension of `Fₘ`
  set a0F : (TE.F m) := (GPoly.toPoly (TE.MP m hTm) A).coeff 0 with ha0F
  have hsemA0 : (TE.MP m hTm).sem (A.getD 0 (MO Fc ks m).zero) = a0F := by
    rw [ha0F, TE.coeff_toPoly_getD m hTm]
  have hp0 : a0F ≠ 0 := by
    rw [← hsemA0]
    intro h0
    rw [← (TE.MP m hTm).isZero_iff] at h0
    rw [h0] at ha0; exact Bool.noConfusion ha0
  set qX : (TE.F m)[X] := X ^ n - Polynomial.C a0F with hqX
  letI : Differential (SplittingField qX) := differentialFiniteDimensional (TE.F m) (SplittingField qX)
  haveI : DifferentialAlgebra (TE.F m) (SplittingField qX) := differentialAlgebraFiniteDimensional
  haveI : CharZero (SplittingField qX) :=
    charZero_of_injective_algebraMap (algebraMap (TE.F m) (SplittingField qX)).injective
  have hq0 : qX ≠ 0 := X_pow_sub_C_ne_zero hn0 _
  obtain ⟨β, hβ⟩ := (SplittingField.splits qX).exists_eval_eq_zero (by
    rw [degree_map, degree_X_pow_sub_C hn0]; exact_mod_cast hn0.ne')
  have hβn : β ^ n = algebraMap (TE.F m) (SplittingField qX) a0F := by
    simp only [hqX, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_pow, eval_X, eval_C] at hβ
    linear_combination hβ
  -- the certificates on the polynomials
  have h1 := TE.lowZero_spec m hTm K _ hl1
  have h2 := TE.lowZero_spec m hTm K _ hl2
  simp only [GPoly.toPoly_sub, GPoly.toPoly_mul, GPoly.toPoly_smul, toPoly_powG_XE,
    hsemA0] at h1 h2
  have haev : ∀ q, TE.evP m q = aeval (TE.ts m) (GPoly.toPoly (TE.MP m hTm) q) := fun q ↦
    (TE.aeval_toPoly (TE.MP m hTm) (TE.sem_MP m hTm) q).symm
  have heq' : aeval S.x (GPoly.toPoly (TE.MP m hTm) B) /
      (S.x ^ kt * aeval S.x S.p ^ l) * S.y ^ j = v′ + ∑ i ∈ sI, c i * logDeriv (u i) := by
    rw [← heq, haev B, haev A]; rfl
  obtain ⟨V, hV⟩ := S.coeff_criterionAlg ((TE.val m g)′) hx (fun c ↦ deriv_algebraMap c)
    (TE.keS_constC m) β hβn
    (GPoly.toPoly (TE.MP m hTm) P) (GPoly.toPoly (TE.MP m hTm) R)
    (GPoly.toPoly (TE.MP m hTm) B) kt l j K i hiK hikt hp0 h1 h2 sI c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, TE.krS_mem m hTr A hsq hdegA n hn0 θE hθE _ (hu i hi).2⟩) v
    (TE.krS_mem m hTr A hsq hdegA n hn0 θE hθE _ hv) heq'
  -- untwist, then descend to `Fₘ`
  have hV' : V′ + algebraMap (TE.F m) (SplittingField qX)
      ((TE.val m g)′ * (((i : ℤ) - (kt : ℤ) : ℤ) : (TE.F m))) * V =
      β ^ j * algebraMap (TE.F m) (SplittingField qX) ((GPoly.toPoly (TE.MP m hTm) R).coeff i) := by
    rw [← hV, map_mul, map_intCast]
  obtain ⟨W, hW⟩ := untwist n j hn0 a0F hp0 β hβn _ _ V hV'
  obtain ⟨W₀, hW₀⟩ := rde_descent _ _ W hW
  have hsol : rdeOKFr Fc ks lv m (serFrB Fc ks m g i kt j n (redL Fc ks m (A.getD 0 (MO Fc ks m).zero)))
      (redL Fc ks m (R.getD i (MO Fc ks m).zero)) = true := by
    refine (TE.rdeOKFr_iff m hTm _ (MSm.rde _ (TE.serFrB_ok m hTm g i kt j n _)) _).mp ⟨W₀, ?_⟩
    rw [TE.sem_serFrB m hTm g i kt j n, TE.sem_redL' m hTm, TE.sem_redL' m hTm, hsemA0,
      ← TE.coeff_toPoly_getD m hTm, ← hW₀]
    have hval : TE.val m g = (TE.MP m hTm).sem g := Subtype.ext (TE.sem_MP m hTm g).symm
    rw [hval, Differential.logDeriv]
    push_cast
    ring
  rw [hsol] at hrde
  exact Bool.noConfusion hrde

/-- **`krSerBAuto` is correct**: its answer (always `false`) is the decision. -/
theorem krSerBAuto_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (b : Bool)
    (hdec : krSerBAuto Fc ks lv m n j g A B kt l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ kt * T.evP m A ^ l) * θ ^ j) ↔ b = true := by
  unfold krSerBAuto at hdec
  split at hdec
  · split_ifs at hdec with hchk
    obtain rfl := (Option.some.inj hdec).symm
    obtain ⟨i, -, hi⟩ := List.any_eq_true.mp hchk
    exact ⟨fun hf ↦ absurd hf (T.krSerB_correct hmon hdeg m hn hc hk n j A hsqc hdegpos θ hθ hgen
      B kt l _ _ _ _ hi), fun h ↦ Bool.noConfusion h⟩
  · cases hdec

/-- **`krSerAuto3` is correct**: its answer (always `false`) is the decision. -/
theorem krSerAuto3_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B : GPoly (LC m)) (kt l : ℕ) (b : Bool)
    (hdec : krSerAuto3 Fc ks lv m n j g A B kt l = some b) :
    HasElementaryIntegral (T.evP m B / (T.ts m ^ kt * T.evP m A ^ l) * θ ^ j) ↔ b = true := by
  unfold krSerAuto3 at hdec
  by_cases hz : GPoly.isZero (MO Fc ks m) B = true
  · rw [if_pos hz] at hdec
    cases hdec
  rw [if_neg hz] at hdec
  cases h0 : krSerAuto2 Fc ks lv m n j g A B kt l with
  | some b' =>
    rw [h0] at hdec
    obtain rfl : b' = b := Option.some.inj hdec
    exact T.krSerAuto2_correct hmon hdeg m hn hc hk n j A hsqc hdegpos θ hθ hgen B kt l _ h0
  | none =>
    rw [h0] at hdec
    exact T.krSerBAuto_correct hmon hdeg m hn hc hk n j A hsqc hdegpos θ hθ hgen B kt l _ hdec

end MTower

end Curves.MT
