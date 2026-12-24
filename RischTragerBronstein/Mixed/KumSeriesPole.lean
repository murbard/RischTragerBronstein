import RischTragerBronstein.Mixed.KumSeriesInf
import RischTragerBronstein.Computable.RatRoots

/-!
# A root over an exponential: the residue at a normal pole with a rational branch (a213)

`θⁿ = A(t)`, `t′ = η t` an exponential over a differential field `F`, and a place over
`t = τ`, `τ ∈ F` with `η τ ≠ τ′` (the pole is not a multiple of `t`: it moves), rational over
`F` and unramified (`A(τ) = βⁿ ≠ 0`, `β ∈ F`). With `X = t − τ` the field `F(t, θ)` embeds in
`F((X))` and the derivation becomes `δ + (a + η X) d/dX`, `a = η τ − τ′`:
`(z′)ₖ = zₖ′ + k η zₖ + (k + 1) a z_{k+1}`, triangular.

**The residue criterion** (`coeff_liouville_pole`): if `f = v′ + ∑ cᵢ uᵢ′/uᵢ` (constants `cᵢ`)
and `f` has at most a simple pole at the place, then `v` is regular there (a pole of order `r`
of `v` gives the non-zero coefficient `−r a v₋ᵣ` of `X^{−r−1}` in `v′`), the coefficient of
`X⁻¹` of `v′` is `0`, and that of `uᵢ′/uᵢ` is `a ord(uᵢ)`: so `f₋₁ = a ∑ cᵢ ord(uᵢ)`, and
**`f₋₁/a` is a constant**. For `f = B θʲ/D`, `D = (t − τ) D₁`:
`B(τ) βʲ/(D₁(τ) (η τ − τ′))` is a constant (`pole_criterion`). A non-constant value refutes the
integral (`MTower.krPole_correct`); no condition on `gcd(n, deg A)` or `gcd(j, n)`, no torsion
test. (For one exponential over `ℚ(x)` this is the residue test of the `ky` deciders; here the
tower below `t` has any height and the criterion is one-sided.)
-/

open Polynomial HahnSeries LaurentSeries IntermediateField

set_option linter.unusedSectionVars false

namespace Curves

open Differential

section SeriesPole

variable {K : Type*} [Field K] [CharZero K] [Differential K]

/-- **The derivation `δ + (a + b X) d/dX` is triangular**:
`(z′)ₖ = zₖ′ + b k zₖ + a (k + 1) z_{k+1}`. -/
lemma coeff_dS_normal (a b : K) (E : LaurentSeries K) (k : ℤ) :
    (dS (HahnSeries.C a + single (1 : ℤ) b) E).coeff k =
      (E.coeff k)′ + b * k * E.coeff k + a * (k + 1) * E.coeff (k + 1) := by
  rw [dS_apply, HahnSeries.coeff_add, coeff_coefDeriv, add_mul, HahnSeries.coeff_add]
  have e := HahnSeries.coeff_single_mul_add (r := b) (b := (1 : ℤ))
    (a := k - 1) (x := derivative K E)
  rw [sub_add_cancel] at e
  rw [e, C_mul_coeff, derivative_coeff, derivative_coeff, sub_add_cancel]
  push_cast
  ring

lemma lowerBd_C_mul (μ : K) {z : LaurentSeries K} {m : ℤ} (hz : LowerBd z m) :
    LowerBd (HahnSeries.C μ * z) m := fun k hk ↦ by
  rw [C_mul_coeff, hz k hk, mul_zero]

/-- **The logarithmic derivative of a non-zero series** for `δ + (a + b X) d/dX`: at most a
simple pole, with residue `a · ord U`. -/
theorem coeff_logDeriv_pole (a b : K) (U : LaurentSeries K) (hU : U ≠ 0) :
    LowerBd (dS (HahnSeries.C a + single (1 : ℤ) b) U / U) (-1) ∧
      (dS (HahnSeries.C a + single (1 : ℤ) b) U / U).coeff (-1) = a * (U.order : K) := by
  set D := dS (HahnSeries.C a + single (1 : ℤ) b) with hD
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
  have h1l : LowerBd (1 : LaurentSeries K) 0 := by
    rw [← HahnSeries.single_zero_one]; exact lowerBd_single 0 1
  have hU0 : LowerBd (1 + E) 0 := h1l.add (hEl.mono (by omega))
  have hUc : (1 + E).coeff 0 = 1 := by
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one, hEl 0 (by omega), add_zero]; simp
  obtain ⟨h1E, -, hUinv, -⟩ := unit_order_zero (1 + E) hU0 (by rw [hUc]; exact one_ne_zero)
  have hDU : D (1 + E) = D E := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have hDE : LowerBd (D E) 0 := fun k hk ↦ by
    rw [hD, coeff_dS_normal, hEl k (by omega), hEl (k + 1) (by omega),
      Differential.deriv.map_zero]
    ring
  have hrest : LowerBd (D (1 + E) / (1 + E)) 0 := by
    rw [hDU, div_eq_mul_inv]
    have := hDE.mul hUinv
    simpa using this
  have hDM : D M = (HahnSeries.C ((w′ + b * r * w) / w) + single (-1 : ℤ) (a * r)) * M := by
    ext i
    rw [hD, coeff_dS_normal, add_mul, HahnSeries.coeff_add, C_mul_coeff, hM,
      HahnSeries.single_mul_single]
    simp only [HahnSeries.coeff_single]
    by_cases h1 : i = r
    · have h2 : ¬ i + 1 = r := by omega
      have h3 : ¬ i = -1 + r := by omega
      rw [if_pos h1, if_neg h2, if_neg h3, h1]
      field_simp
      ring
    · rw [if_neg h1]
      by_cases h2 : i + 1 = r
      · have h3 : i = -1 + r := by omega
        rw [if_pos h2, if_pos h3]
        have : ((i : ℤ) : K) + 1 = (r : K) := by exact_mod_cast congrArg (Int.cast (R := K)) h2
        simp only [Differential.deriv.map_zero, mul_zero, zero_add, add_zero]
        rw [this]
      · have h3 : ¬ i = -1 + r := by omega
        rw [if_neg h2, if_neg h3]
        simp
  have hsplit : D U / U = HahnSeries.C ((w′ + b * r * w) / w) + single (-1 : ℤ) (a * r) +
      D (1 + E) / (1 + E) := by
    rw [hUE, Derivation.leibniz, hDM, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hC : LowerBd (HahnSeries.C ((w′ + b * r * w) / w) : LaurentSeries K) (-1) :=
    (lowerBd_C0 _).mono (by omega)
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    exact (hC.add (lowerBd_single (-1) _)).add (hrest.mono (by omega))
  · rw [hsplit, HahnSeries.coeff_add, HahnSeries.coeff_add, hrest (-1) (by omega),
      HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_single_same]
    ring

/-- **A derivative with at most a simple pole has residue `0`** (for `δ + (a + b X) d/dX`,
`a ≠ 0`): the series itself is regular. -/
theorem coeff_deriv_pole (a b : K) (ha : a ≠ 0) (v : LaurentSeries K)
    (hv : LowerBd (dS (HahnSeries.C a + single (1 : ℤ) b) v) (-1)) :
    (dS (HahnSeries.C a + single (1 : ℤ) b) v).coeff (-1) = 0 := by
  by_cases hv0 : v = 0
  · rw [hv0, map_zero, HahnSeries.coeff_zero]
  have hr0 : v.coeff v.order ≠ 0 := fun h0 ↦ hv0 (HahnSeries.coeff_order_eq_zero.mp h0)
  have hord : 0 ≤ v.order := by
    by_contra hneg
    push Not at hneg
    have h1 := hv (v.order - 1) (by omega)
    rw [coeff_dS_normal, HahnSeries.coeff_eq_zero_of_lt_order (by omega), sub_add_cancel,
      Differential.deriv.map_zero, mul_zero, zero_add, zero_add] at h1
    have hne : (v.order : K) ≠ 0 := by exact_mod_cast hneg.ne
    have h2 : ((v.order - 1 : ℤ) : K) + 1 = (v.order : K) := by push_cast; ring
    rw [h2] at h1
    exact (mul_ne_zero (mul_ne_zero ha hne) hr0) h1
  rw [coeff_dS_normal, HahnSeries.coeff_eq_zero_of_lt_order (by omega),
    Differential.deriv.map_zero]
  push_cast
  ring

/-- **Liouville at a normal pole**: `f = v′ + ∑ cᵢ Uᵢ′/Uᵢ` in `K((X))` for the derivation
`δ + (a + b X) d/dX`, `a ≠ 0`, with `f` of order `≥ −1`: the residue of `f` is
`a ∑ cᵢ ord(Uᵢ)`. -/
theorem coeff_liouville_series_pole (a b : K) (ha : a ≠ 0) {ι : Type*} (I : Finset ι)
    (c0 : ι → K) (U : ι → LaurentSeries K) (hU : ∀ i, U i ≠ 0) (v f : LaurentSeries K)
    (hf : LowerBd f (-1))
    (heq : f = dS (HahnSeries.C a + single (1 : ℤ) b) v + ∑ i ∈ I,
      HahnSeries.C (c0 i) * (dS (HahnSeries.C a + single (1 : ℤ) b) (U i) / U i)) :
    f.coeff (-1) = a * ∑ i ∈ I, c0 i * ((U i).order : K) := by
  set D := dS (HahnSeries.C a + single (1 : ℤ) b) with hD
  have hS : ∀ k : ℤ, (∑ i ∈ I, HahnSeries.C (c0 i) * (D (U i) / U i)).coeff k =
      ∑ i ∈ I, c0 i * (D (U i) / U i).coeff k := fun k ↦ by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_congr rfl fun i _ ↦ C_mul_coeff _ _ _
  have hDv : D v = f - ∑ i ∈ I, HahnSeries.C (c0 i) * (D (U i) / U i) := by
    rw [heq]; ring
  have hvl : LowerBd (D v) (-1) := fun k hk ↦ by
    rw [hDv, HahnSeries.coeff_sub, hf k hk, hS, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [(coeff_logDeriv_pole a b (U i) (hU i)).1 k hk, mul_zero]
  have h0 := coeff_deriv_pole a b ha v hvl
  rw [heq, HahnSeries.coeff_add, h0, zero_add, hS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(coeff_logDeriv_pole a b (U i) (hU i)).2]; ring

end SeriesPole

end Curves

namespace Differential

namespace SuperData

open Curves

variable {C L : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
variable [Differential C] [Differential L] [DifferentialAlgebra C L]
variable (S : SuperData C L) (b : C) (hx : S.x′ = aeval S.x (Polynomial.C b * X))

lemma branchSub_one_pole {C : Type*} [Field C] (τ : C) (Q : C[X]) :
    branchSub (C := C) 1 τ Q =
      ofPowerSeries ℤ C ((Q.comp (Polynomial.C τ + X) : C[X]) : PowerSeries C) := by
  rw [branchSub_apply]
  simp

/-- The speed of the branch `x = τ + X` for `x′ = b x`: `(b τ − τ′) + b X`. -/
lemma dS_poleSpeed {C : Type*} [Field C] [CharZero C] [Differential C] (b τ : C) :
    dS (HahnSeries.C (b * τ - τ′) + single (1 : ℤ) b : LaurentSeries C)
        (HahnSeries.C τ + single ((1 : ℕ) : ℤ) 1) =
      substHom (HahnSeries.C τ + single ((1 : ℕ) : ℤ) (1 : C)) (Polynomial.C b * X) := by
  have hR : substHom (HahnSeries.C τ + single ((1 : ℕ) : ℤ) (1 : C)) (Polynomial.C b * X) =
      HahnSeries.C b * (HahnSeries.C τ + single ((1 : ℕ) : ℤ) (1 : C)) := by
    rw [RingHom.map_mul, SuperData.substHom_C, substHom_apply, Polynomial.map_X, aeval_X]
    rfl
  rw [hR]
  ext k
  rw [coeff_dS_normal, C_mul_coeff, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.C_apply]
  simp only [HahnSeries.coeff_single, Nat.cast_one]
  by_cases h0 : k = 0
  · subst h0
    simp
  · by_cases h1 : k = 1
    · subst h1
      simp
    · by_cases h2 : k + 1 = 0
      · have : (k : C) + 1 = 0 := by exact_mod_cast congrArg (Int.cast (R := C)) h2
        simp [h0, h1, this]
      · have h3 : ¬ k + 1 = 1 := by omega
        simp [h0, h1, h2, h3]

include hx in
/-- **The residue criterion at a normal pole** on `yⁿ = p(x)`, `x′ = b x`, along a branch
`Y ∈ C((X))` over `x = τ` (`τ ∈ C` with `b τ ≠ τ′`: the pole moves): if `f = v′ + ∑ cᵢ uᵢ′/uᵢ` in `C(x, y)`
with constants `cᵢ` and the expansion of `f` has order `≥ −1`, then its coefficient of `X⁻¹` is
`(b τ − τ′) κ` with `κ` a constant. -/
theorem coeff_liouville_pole (hconstC : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
    (τ : C) (hbτ : b * τ - τ′ ≠ 0)
    (Y : LaurentSeries C) (hY : Y ^ S.n = branchSub (C := C) 1 τ S.p)
    {ι : Type*} (I : Finset ι) (c u : ι → L) (hc : ∀ i ∈ I, (c i)′ = 0)
    (hu : ∀ i ∈ I, u i ≠ 0 ∧ u i ∈ C⟮S.x⟯⟮S.y⟯) (v f : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (hf : f ∈ C⟮S.x⟯⟮S.y⟯) (heq : f = v′ + ∑ i ∈ I, c i * logDeriv (u i))
    (hlb : LowerBd (S.embG (branchSub 1 τ) (branchSub_injective 1 one_pos τ) Y hY ⟨f, hf⟩) (-1)) :
    ∃ κ : C, κ′ = 0 ∧
      (S.embG (branchSub 1 τ) (branchSub_injective 1 one_pos τ) Y hY ⟨f, hf⟩).coeff (-1) =
        (b * τ - τ′) * κ := by
  classical
  set T := C⟮S.x⟯⟮S.y⟯
  set φ := S.embG (branchSub 1 τ) (branchSub_injective 1 one_pos τ) Y hY with hφ
  have hdc := S.derivClosedXYW (Polynomial.C b * X) hx
  have hd : ∀ w (hw : w ∈ T), φ ⟨w′, hdc w hw⟩ =
      dS (HahnSeries.C (b * τ - τ′) + single (1 : ℤ) b) (φ ⟨w, hw⟩) := by
    intro w hw
    exact S.embG_dSW (K := C) (Polynomial.C b * X) hx (fun _ ↦ rfl)
      (HahnSeries.C (b * τ - τ′) + single (1 : ℤ) b)
      (HahnSeries.C τ + single ((1 : ℕ) : ℤ) 1) (dS_poleSpeed b τ) (branchSub 1 τ)
      (branchSub_injective 1 one_pos τ) (fun P ↦ by rw [branchSub_eq_subst]) Y hY w hw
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
  have hser : φ ⟨f, hf⟩ = dS (HahnSeries.C (b * τ - τ′) + single (1 : ℤ) b) (φ ⟨v, hv⟩) +
      ∑ i ∈ I, HahnSeries.C (c0 i) *
        (dS (HahnSeries.C (b * τ - τ′) + single (1 : ℤ) b) (φ ⟨u' i, hu'm i⟩) / φ ⟨u' i, hu'm i⟩) := by
    rw [hT, map_add, map_sum, hd v hv]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_mul, map_div₀, hd _ (hu'm i), hcst]
  have hres := coeff_liouville_series_pole (b * τ - τ′) b hbτ I c0 (fun i ↦ φ ⟨u' i, hu'm i⟩) hφ0
    (φ ⟨v, hv⟩) (φ ⟨f, hf⟩) hlb hser
  refine ⟨∑ i ∈ I, c0 i * (((φ ⟨u' i, hu'm i⟩).order : ℤ) : C), ?_, hres⟩
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [Derivation.leibniz, hc0d, Derivation.map_intCast]; simp

include hx in
/-- **The residue criterion from the data.** On `yⁿ = p(x)`, `x′ = b x`, at `x = τ` (`τ ∈ C`,
`b τ ≠ τ′`) with `p(τ) = βⁿ`, `β ≠ 0` in `C`, and `D = (x − τ) D₁`, `D₁(τ) ≠ 0`: if
`B yʲ/D = v′ + ∑ cᵢ uᵢ′/uᵢ`, then `B(τ) βʲ = (b τ − τ′) κ D₁(τ)` with `κ` a constant. -/
theorem pole_criterion (hconstC : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap C L))
    (τ β : C) (hbτ : b * τ - τ′ ≠ 0) (hβ : β ≠ 0) (hβn : S.p.eval τ = β ^ S.n)
    (B Dn D1 : C[X]) (j : ℕ) (hDn : Dn = (X - Polynomial.C τ) * D1) (hD1 : D1.eval τ ≠ 0)
    {ι : Type*} (I : Finset ι) (c u : ι → L) (hc : ∀ i ∈ I, (c i)′ = 0)
    (hu : ∀ i ∈ I, u i ≠ 0 ∧ u i ∈ C⟮S.x⟯⟮S.y⟯) (v : L) (hv : v ∈ C⟮S.x⟯⟮S.y⟯)
    (heq : aeval S.x B / aeval S.x Dn * S.y ^ j = v′ + ∑ i ∈ I, c i * logDeriv (u i)) :
    ∃ κ : C, κ′ = 0 ∧ B.eval τ * β ^ j = (b * τ - τ′) * κ * D1.eval τ := by
  classical
  set T := C⟮S.x⟯⟮S.y⟯
  have hnC : (S.n : C) ≠ 0 := S.hnC
  have hsh : Polynomial.C τ + X = (X : C[X]) + Polynomial.C τ := add_comm _ _
  have hev0 : ∀ Q : C[X], PowerSeries.constantCoeff ((Q.comp (Polynomial.C τ + X) : C[X]) :
      PowerSeries C) = Q.eval τ := fun Q ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_C, eval_X, add_zero]
  -- the branch
  obtain ⟨ρ, hρn, hρ0⟩ := LaurentSeries.exists_pow_eq S.n S.hn hnC
    ((S.p.comp (Polynomial.C τ + X) : C[X]) : PowerSeries C) β hβ (by rw [hev0, hβn])
  set Y : LaurentSeries C := ofPowerSeries ℤ C ρ with hYd
  have hY : Y ^ S.n = branchSub (C := C) 1 τ S.p := by
    rw [hYd, ← map_pow, hρn, branchSub_one_pole]
  set φ := S.embG (branchSub 1 τ) (branchSub_injective 1 one_pos τ) Y hY with hφ
  have hD0 : Dn ≠ 0 := by
    rw [hDn]
    exact mul_ne_zero (X_sub_C_ne_zero τ) (fun h0 ↦ hD1 (by rw [h0, eval_zero]))
  have hDx0 : aeval S.x Dn ≠ 0 := fun h0 ↦ S.htr ⟨_, hD0, h0⟩
  have hpoly : ∀ Q : C[X], aeval S.x Q ∈ T := fun Q ↦ by
    let _ := algebraAdjoinSimple (F := C) S.x
    exact IntermediateField.algebraMap_mem _
      (⟨aeval S.x Q, by rw [← algebraMap_adjoinSimple (F := C) S.x Q]; exact SetLike.coe_mem _⟩ :
        C⟮S.x⟯)
  have hφpoly : ∀ Q : C[X], φ ⟨aeval S.x Q, hpoly Q⟩ =
      ofPowerSeries ℤ C ((Q.comp (Polynomial.C τ + X) : C[X]) : PowerSeries C) := by
    intro Q
    let _ := algebraAdjoinSimple (F := C) S.x
    have e : (⟨aeval S.x Q, hpoly Q⟩ : T) = algebraMap C⟮S.x⟯ T (algebraMap C[X] C⟮S.x⟯ Q) :=
      Subtype.ext (by
        show aeval S.x Q = ((algebraMap C[X] C⟮S.x⟯ Q : C⟮S.x⟯) : L)
        rw [algebraMap_adjoinSimple])
    rw [e, S.embG_algebraMap, S.embXG_algebraMap, branchSub_one_pole]
  have hfm : aeval S.x B / aeval S.x Dn * S.y ^ j ∈ T :=
    mul_mem (div_mem (hpoly B) (hpoly Dn)) (pow_mem (mem_adjoin_simple_self _ _) j)
  have hprodT : (⟨_, hfm⟩ : T) * ⟨aeval S.x Dn, hpoly Dn⟩ =
      ⟨aeval S.x B, hpoly B⟩ * AdjoinSimple.gen C⟮S.x⟯ S.y ^ j := by
    apply Subtype.ext
    have hy : ((AdjoinSimple.gen C⟮S.x⟯ S.y : T) : L) = S.y := rfl
    simp only [IntermediateField.coe_mul, IntermediateField.coe_pow, hy]
    field_simp
  have hser := congrArg φ hprodT
  rw [map_mul, map_mul, map_pow, S.embG_gen, hφpoly, hφpoly] at hser
  -- `D(τ + X) = X D₁(τ + X)`
  have hDc : Dn.comp (Polynomial.C τ + X) = X * D1.comp (Polynomial.C τ + X) := by
    rw [hDn, mul_comp, sub_comp, X_comp, C_comp, add_sub_cancel_left]
  set Q1 : PowerSeries C := ((D1.comp (Polynomial.C τ + X) : C[X]) : PowerSeries C) with hQ1
  set G : PowerSeries C := ((B.comp (Polynomial.C τ + X) : C[X]) : PowerSeries C) * ρ ^ j with hG
  have hQ10 : PowerSeries.constantCoeff Q1 = D1.eval τ := hev0 D1
  have hG0 : PowerSeries.constantCoeff G = B.eval τ * β ^ j := by
    rw [hG, map_mul, map_pow, hev0, hρ0]
  obtain ⟨uu, huu⟩ : IsUnit Q1 := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [hQ10]; exact hD1.isUnit)
  have hQ1s : ofPowerSeries ℤ C Q1 ≠ 0 := by
    rw [← huu]
    exact (map_ne_zero_iff _ (ofPowerSeries_injective (Γ := ℤ) (R := C))).mpr uu.ne_zero
  set H : PowerSeries C := G * (↑uu⁻¹ : PowerSeries C) with hH
  have hHQ : H * Q1 = G := by
    rw [hH, mul_assoc, ← huu, Units.inv_mul, mul_one]
  have hH0 : PowerSeries.constantCoeff H * D1.eval τ = B.eval τ * β ^ j := by
    rw [← hQ10, ← map_mul, hHQ, hG0]
  generalize hΦ : φ ⟨_, hfm⟩ = Φ at hser
  have hser2 : Φ * single (1 : ℤ) (1 : C) = ofPowerSeries ℤ C H := by
    have e1 : ofPowerSeries ℤ C ((X : C[X]) : PowerSeries C) = single (1 : ℤ) (1 : C) := by
      rw [Polynomial.coe_X, ofPowerSeries_X]
    rw [hDc, Polynomial.coe_mul, map_mul, e1, ← mul_assoc] at hser
    have hGs : ofPowerSeries ℤ C ((B.comp (Polynomial.C τ + X) : C[X]) : PowerSeries C) * Y ^ j =
        ofPowerSeries ℤ C H * ofPowerSeries ℤ C Q1 := by
      rw [← map_mul, hHQ, hG, map_mul, map_pow]
    rw [hGs] at hser
    exact mul_right_cancel₀ hQ1s hser
  have hcoef : ∀ k : ℤ, Φ.coeff k = (ofPowerSeries ℤ C H).coeff (k + 1) := fun k ↦ by
    have e2 := HahnSeries.coeff_mul_single_add (r := (1 : C)) (x := Φ) (a := k) (b := (1 : ℤ))
    rw [hser2, mul_one] at e2
    exact e2.symm
  have hlb : LowerBd Φ (-1) := fun k hk ↦ by
    rw [hcoef, LaurentSeries.coeff_ofPS_neg _ (by omega)]
  obtain ⟨κ, hκ, hres⟩ := S.coeff_liouville_pole b hx hconstC τ hbτ Y hY I c u hc hu v _ hv hfm
    heq (by rw [hΦ]; exact hlb)
  rw [hΦ, hcoef] at hres
  have hc0 : (ofPowerSeries ℤ C H).coeff (-1 + 1) = PowerSeries.constantCoeff H := by
    rw [show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by norm_num, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hc0] at hres
  exact ⟨κ, hκ, by rw [← hH0, hres]⟩

end SuperData

end Differential

open Polynomial Differential IntermediateField

namespace Curves.MT

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX IntermediateField

universe u

variable (Fc : BPoly ℚ) [Fact (Irreducible (toPoly (fKc Fc)))] (ks : (m : ℕ) → KindC m)

/-- **The checker of the residue criterion** for `∫ B θʲ/D`, `θⁿ = A`, `t = exp g` on top, at
the pole `t = τ` (`τ` one level down, `g′ τ ≠ τ′`): `A(τ) = βⁿ` (`β ≠ 0` one level down: a
rational, unramified branch), `D = (t − τ) D₁` with `D₁(τ) ≠ 0` (a simple pole), and the residue
divided by the speed, `B(τ) βʲ/(D₁(τ) (g′ τ − τ′))`, is not a constant. `τ`, `β`, `D₁` are
untrusted; `true` certifies that the integral is not elementary. -/
def krPole (m n j : ℕ) (g : LC m) (A B Dn D1 : GPoly (LC m)) (c β : LC m) : Bool :=
  let O := MO Fc ks m
  let d1 := evalGC Fc ks m D1 c
  let a := subC O (O.mul (O.deriv g) c) (O.deriv c)
  decide (0 < n) && !O.isZero β &&
    O.isZero (subC O (evalGC Fc ks m A c) (powC O β n)) &&
    GPoly.isZero O (GPoly.sub O Dn (GPoly.mul O (linG Fc ks m c) D1)) &&
    !O.isZero d1 && !O.isZero a &&
    !O.isZero (O.deriv (O.mul (O.mul (evalGC Fc ks m B c) (powC O β j)) (O.inv (O.mul d1 a))))

/-- An exact `n`-th root of a natural number, if any (bisection; untrusted). -/
def natRootB (n m : ℕ) : Option ℕ :=
  let r := (List.range 200).foldl (fun (st : ℕ × ℕ) _ ↦
    if st.2 ≤ st.1 + 1 then st else
      let mid := (st.1 + st.2) / 2
      if mid ^ n ≤ m then (mid, st.2) else (st.1, mid)) (0, m + 1)
  if r.1 ^ n = m then some r.1 else none

/-- An exact rational `n`-th root of a rational number, if any (untrusted). -/
def ratRootB (n : ℕ) (q : ℚ) : Option ℚ :=
  if q < 0 ∧ n % 2 = 0 then none else
  match natRootB n q.num.natAbs, natRootB n q.den with
  | some a, some b => if b = 0 then none else
      some ((if q < 0 then -1 else 1) * ((a : ℚ) / (b : ℚ)))
  | _, _ => none

/-- The quotient of a polynomial (low degree first) by `t − τ` (synthetic division; untrusted). -/
def synDivQ (P : List ℚ) (τ : ℚ) : List ℚ :=
  ((P.foldr (fun a (st : ℚ × List ℚ) ↦ (a + τ * st.1, (a + τ * st.1) :: st.2)) (0, [])).2).drop 1

/-- The checker on a proposed pole `τ` with quotient `D₁`: `β` a rational `n`-th root of the
rational `A(τ)` (untrusted). -/
def krPoleTry (m n j : ℕ) (g : LC m) (A B Dn D1 : GPoly (LC m)) (c : LC m) : Option Bool :=
  match ratValC Fc ks m (evalGC Fc ks m A c) with
  | none => none
  | some κ =>
    match ratRootB n κ with
    | none => none
    | some β => if krPole Fc ks m n j g A B Dn D1 c (mcst Fc ks m β) then some false else none

/-- **The proposer of the residue criterion** (untrusted). A denominator of degree `1`,
`d₁ t + d₀`: the pole `τ = −d₀/d₁`. Otherwise, when the denominator divided by its leading
coefficient has rational coefficients, its non-zero rational roots `τ`. The first pole with
`A(τ)` the `n`-th power of a rational that the checker accepts answers `some false`. -/
def krPoleAuto (m n j : ℕ) (g : LC m) (A B Dn : GPoly (LC m)) : Option Bool :=
  let O := MO Fc ks m
  if Dn.length < 2 ∨ 12 < Dn.length then none else
  let lc := Dn.getLastD O.zero
  if O.isZero lc then none else
  let lci := O.inv lc
  if Dn.length = 2 then
    krPoleTry Fc ks m n j g A B Dn [lc] (redL Fc ks m (O.neg (O.mul (Dn.getD 0 O.zero) lci)))
  else
  match Dn.mapM (fun a ↦ ratValC Fc ks m (O.mul a lci)) with
  | none => none
  | some dq =>
    ((ratRootsQ dq).dedup.filter fun τ ↦ τ ≠ 0 ∧ (dq.foldr (fun a acc ↦ a + τ * acc) 0) = 0).findSome?
      fun τ ↦ krPoleTry Fc ks m n j g A B Dn
        ((synDivQ dq τ).map fun q ↦ O.mul (mcst Fc ks m q) lc) (mcst Fc ks m τ)

namespace MTower

variable {Fc} {ks} {lv : (m : ℕ) → LC m}
variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]
variable (T : MTower Fc ks Cc L)

/-- **Lifting an elementary integral** of `B θʲ/D` (`kr_lift` with any denominator). -/
theorem kr_liftD (m : ℕ) (hn : T.n = m + 1) (n : ℕ) (A : GPoly (LC m)) (θ : L)
    (hθ : θ ^ n = T.evP m A) (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B Dn : GPoly (LC m)) (j : ℕ)
    (hf : HasElementaryIntegral (T.evP m B / T.evP m Dn * θ ^ j)) :
    ∃ (E : Type u) (_ : Field E) (_ : Differential E) (_ : CharZero E)
      (TE : MTower Fc ks (constants E) E) (θE : E) (ι : Type) (sI : Finset ι) (c u : ι → E)
      (v : E), TE.n = m + 1 ∧ θE ^ n = TE.evP m A ∧
      (∀ i ∈ sI, (c i)′ = 0) ∧
      (∀ i ∈ sI, u i ≠ 0 ∧ u i ∈ IntermediateField.adjoin (TE.F (m + 1)) {θE}) ∧
      v ∈ IntermediateField.adjoin (TE.F (m + 1)) {θE} ∧
      TE.evP m B / TE.evP m Dn * θE ^ j = v′ + ∑ i ∈ sI, c i * logDeriv (u i) := by
  classical
  obtain ⟨E₁, _, _, _, _, hE₁, g, hg⟩ := hf
  haveI : CharZero E₁ := charZero_of_injective_algebraMap (algebraMap L E₁).injective
  obtain ⟨E₂, _, _, _, _, hE₁₂, -, -⟩ :=
    root_zeta_ext E₁ 1 one_pos 1 one_ne_zero
  haveI : CharZero E₂ := charZero_of_injective_algebraMap (algebraMap E₁ E₂).injective
  letI : Algebra L E₂ := ((algebraMap E₁ E₂).comp (algebraMap L E₁)).toAlgebra
  haveI : IsScalarTower L E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI hDA₂ : DifferentialAlgebra L E₂ :=
    ⟨fun z ↦ by
      change (algebraMap E₁ E₂ (algebraMap L E₁ z))′ = algebraMap E₁ E₂ (algebraMap L E₁ z′)
      rw [deriv_algebraMap, deriv_algebraMap]⟩
  have hE₂ : IsElementaryExtension L E₂ := hE₁.trans hE₁₂
  have hg₂ : (algebraMap E₁ E₂ g)′ =
      algebraMap L E₂ (T.evP m B / T.evP m Dn * θ ^ j) := by
    rw [deriv_algebraMap, hg]; rfl
  obtain ⟨ι, sI, c, u, v, hdata, hv, heqL⟩ := liouville_strong hE₂ _ _ hg₂
  obtain ⟨TE, hTEn, hTEts, hTEev, hTEmem⟩ := T.exists_lift E₂
  set ψ := algebraMap L E₂ with hψ
  have hPE : ∀ P : GPoly (LC m), TE.evP m P = ψ (T.evP m P) := fun P ↦ by
    induction P with
    | nil => simp [evP, evPL]
    | cons a P ih =>
      simp only [evP, evPL, List.foldr_cons] at ih ⊢
      rw [ih, map_add, map_mul, hTEts m, ← hTEev m a]
  set θE := ψ θ
  have hT1 : ∀ w ∈ TE.F (m + 1), w ∈ IntermediateField.adjoin (TE.F (m + 1)) {θE} :=
    fun w hw ↦ IntermediateField.algebraMap_mem _ (⟨w, hw⟩ : TE.F (m + 1))
  have hLT : ∀ z : L, ψ z ∈ IntermediateField.adjoin (TE.F (m + 1)) {θE} := by
    intro z
    have hz := hgen z
    induction hz using IntermediateField.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact mem_adjoin_simple_self _ _
    | algebraMap w => exact hT1 _ (hTEmem (m + 1) _ w.2)
    | add w₁ w₂ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | mul w₁ w₂ _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂
    | inv w _ h₁ => rw [map_inv₀]; exact inv_mem h₁
  have hCT : ∀ w ∈ Differential.constField L E₂, w ∈ IntermediateField.adjoin (TE.F (m + 1)) {θE} := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw =>
      obtain ⟨c0, hc0⟩ := TE.hconst w hw
      rw [← hc0]
      exact hT1 _ (TE.const_mem (m + 1) c0)
    | algebraMap z => exact hLT z
    | add w₁ w₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul w₁ w₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂
    | inv w _ h₁ => exact inv_mem h₁
  refine ⟨E₂, inferInstance, inferInstance, inferInstance, TE, θE, ι, sI, c, u, v,
    by rw [hTEn, hn], by rw [hPE, ← map_pow, hθ], fun i hi ↦ (hdata i hi).1,
    fun i hi ↦ ⟨(hdata i hi).2.2, hCT _ (hdata i hi).2.1⟩, hCT _ hv, ?_⟩
  rw [hPE, hPE, add_comm, ← heqL]
  simp only [map_mul, map_div₀, map_pow]
  rfl

set_option maxHeartbeats 1600000 in
-- the transfer of the residue criterion to the tower
/-- **`krPole` is correct, for every certificate**: when it answers `true`, `∫ B θʲ/D` is not
elementary, for every realization of the tower and every `n`-th root `θ` of `A` generating the
field. -/
theorem krPole_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B Dn D1 : GPoly (LC m)) (cτ cβ : LC m)
    (hchk : krPole Fc ks m n j g A B Dn D1 cτ cβ = true) :
    ¬HasElementaryIntegral (T.evP m B / T.evP m Dn * θ ^ j) := by
  classical
  intro hf
  unfold krPole at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hn0, hβ0⟩, hAτ⟩, hDf⟩, hd1⟩, ha⟩, hres⟩ := hchk
  obtain ⟨E, _, _, _, TE, θE, ι, sI, c, u, v, hTEn, hθE, hcd, hu, hv, heq⟩ :=
    T.kr_liftD m hn n A θ hθ hgen B Dn j hf
  have MS := TE.mspecs hmon hdeg lv (m + 1) (by omega) hc
  have hTr : TE.Tr (m + 1) := MS.hyp.tr
  have hTm : TE.Tr m := hTr.of_succ
  have hsq : Squarefree (GPoly.toPoly (TE.MP m hTm) A) :=
    GPoly.squarefreeCheck_sound (TE.MP m hTm) hsqc
  have hdegA : 0 < (GPoly.toPoly (TE.MP m hTm) A).natDegree := by
    rw [← degG_eq (TE.MP m hTm) A]; exact hdegpos
  set S := TE.krS m hTr A hsq hdegA n hn0 θE hθE with hS
  have hx := TE.krS_hx m hTr A hsq hdegA n hn0 θE hθE (by omega) hk
  have hval : TE.val m g = (TE.MP m hTm).sem g := Subtype.ext (TE.sem_MP m hTm g).symm
  -- the data of the checker
  have hβn : (GPoly.toPoly (TE.MP m hTm) A).eval ((TE.MP m hTm).sem cτ) =
      (TE.MP m hTm).sem cβ ^ n := by
    have h0 := ((TE.MP m hTm).isZero_iff _).mp hAτ
    rw [subC, (TE.MP m hTm).sem_add, (TE.MP m hTm).sem_neg, TE.sem_evalGC m hTm,
      sem_powC (TE.MP m hTm)] at h0
    linear_combination h0
  have hDn : GPoly.toPoly (TE.MP m hTm) Dn =
      (X - Polynomial.C ((TE.MP m hTm).sem cτ)) * GPoly.toPoly (TE.MP m hTm) D1 := by
    have h0 := (GPoly.isZero_iff (TE.MP m hTm) _).mp hDf
    rw [GPoly.toPoly_sub, GPoly.toPoly_mul, TE.toPoly_linG m hTm] at h0
    exact sub_eq_zero.mp h0
  have hD1 : (GPoly.toPoly (TE.MP m hTm) D1).eval ((TE.MP m hTm).sem cτ) ≠ 0 := by
    intro h0
    have : (TE.MP m hTm).sem (evalGC Fc ks m D1 cτ) = 0 := by
      rw [TE.sem_evalGC m hTm]; exact h0
    rw [← (TE.MP m hTm).isZero_iff] at this
    rw [this] at hd1; exact Bool.noConfusion hd1
  have ha0 : (TE.val m g)′ * (TE.MP m hTm).sem cτ - ((TE.MP m hTm).sem cτ)′ ≠ 0 := by
    intro h0
    have : (TE.MP m hTm).sem (subC (MO Fc ks m) ((MO Fc ks m).mul ((MO Fc ks m).deriv g) cτ)
        ((MO Fc ks m).deriv cτ)) = 0 := by
      rw [subC, (TE.MP m hTm).sem_add, (TE.MP m hTm).sem_neg, (TE.MP m hTm).sem_mul,
        (TE.MP m hTm).sem_deriv, (TE.MP m hTm).sem_deriv, ← hval]
      linear_combination h0
    rw [← (TE.MP m hTm).isZero_iff] at this
    rw [this] at ha; exact Bool.noConfusion ha
  have hβF : (TE.MP m hTm).sem cβ ≠ 0 := by
    intro h0
    rw [← (TE.MP m hTm).isZero_iff] at h0
    rw [h0] at hβ0; exact Bool.noConfusion hβ0
  have haev : ∀ q, TE.evP m q = aeval (TE.ts m) (GPoly.toPoly (TE.MP m hTm) q) := fun q ↦
    (TE.aeval_toPoly (TE.MP m hTm) (TE.sem_MP m hTm) q).symm
  have heq' : aeval S.x (GPoly.toPoly (TE.MP m hTm) B) /
      aeval S.x (GPoly.toPoly (TE.MP m hTm) Dn) * S.y ^ j =
      v′ + ∑ i ∈ sI, c i * logDeriv (u i) := by
    rw [← heq, haev B, haev Dn]; rfl
  obtain ⟨κ, hκ, hκe⟩ := S.pole_criterion ((TE.val m g)′) hx (TE.keS_constC m)
    ((TE.MP m hTm).sem cτ) ((TE.MP m hTm).sem cβ) ha0 hβF hβn
    (GPoly.toPoly (TE.MP m hTm) B) (GPoly.toPoly (TE.MP m hTm) Dn)
    (GPoly.toPoly (TE.MP m hTm) D1) j hDn hD1 sI c u hcd
    (fun i hi ↦ ⟨(hu i hi).1, TE.krS_mem m hTr A hsq hdegA n hn0 θE hθE _ (hu i hi).2⟩) v
    (TE.krS_mem m hTr A hsq hdegA n hn0 θE hθE _ hv) heq'
  have hsem : (TE.MP m hTm).sem ((MO Fc ks m).mul ((MO Fc ks m).mul (evalGC Fc ks m B cτ)
      (powC (MO Fc ks m) cβ j)) ((MO Fc ks m).inv ((MO Fc ks m).mul (evalGC Fc ks m D1 cτ)
        (subC (MO Fc ks m) ((MO Fc ks m).mul ((MO Fc ks m).deriv g) cτ)
          ((MO Fc ks m).deriv cτ))))) = κ := by
    rw [(TE.MP m hTm).sem_mul, (TE.MP m hTm).sem_mul, (TE.MP m hTm).sem_inv,
      (TE.MP m hTm).sem_mul, subC, (TE.MP m hTm).sem_add, (TE.MP m hTm).sem_neg,
      (TE.MP m hTm).sem_mul, (TE.MP m hTm).sem_deriv, (TE.MP m hTm).sem_deriv,
      TE.sem_evalGC m hTm, TE.sem_evalGC m hTm, sem_powC (TE.MP m hTm), hκe, ← hval,
      ← sub_eq_add_neg]
    field_simp
  have hz : (MO Fc ks m).isZero ((MO Fc ks m).deriv ((MO Fc ks m).mul ((MO Fc ks m).mul
      (evalGC Fc ks m B cτ) (powC (MO Fc ks m) cβ j)) ((MO Fc ks m).inv
        ((MO Fc ks m).mul (evalGC Fc ks m D1 cτ) (subC (MO Fc ks m)
          ((MO Fc ks m).mul ((MO Fc ks m).deriv g) cτ) ((MO Fc ks m).deriv cτ)))))) = true := by
    rw [(TE.MP m hTm).isZero_iff, (TE.MP m hTm).sem_deriv, hsem, hκ]
  rw [hz] at hres
  exact Bool.noConfusion hres

/-- **`krPoleAuto` is correct**: its answer (always `false`) is the decision. -/
theorem krPoleAuto_correct (hmon : (toB Fc).Monic)
    (hdeg : (toB Fc).natDegree = cvN Fc) (m : ℕ) (hn : T.n = m + 1)
    (hc : certC Fc ks lv (m + 1) = true) {g : LC m} (hk : ks m = .exp g) (n j : ℕ)
    (A : GPoly (LC m)) (hsqc : GPoly.squarefreeCheck (MO Fc ks m) A = true)
    (hdegpos : 0 < degG (MO Fc ks m) A)
    (θ : L) (hθ : θ ^ n = T.evP m A)
    (hgen : ∀ z : L, z ∈ IntermediateField.adjoin (T.F (m + 1)) {θ})
    (B Dn : GPoly (LC m)) (b : Bool)
    (hdec : krPoleAuto Fc ks m n j g A B Dn = some b) :
    HasElementaryIntegral (T.evP m B / T.evP m Dn * θ ^ j) ↔ b = true := by
  have key : ∀ (D1 : GPoly (LC m)) (c : LC m),
      krPoleTry Fc ks m n j g A B Dn D1 c = some b →
      (HasElementaryIntegral (T.evP m B / T.evP m Dn * θ ^ j) ↔ b = true) := by
    intro D1 c hτ
    unfold krPoleTry at hτ
    split at hτ
    · cases hτ
    · split at hτ
      · cases hτ
      · split_ifs at hτ with hchk
        obtain rfl := (Option.some.inj hτ).symm
        exact ⟨fun hf ↦ absurd hf (T.krPole_correct hmon hdeg m hn hc hk n j A hsqc hdegpos θ hθ
          hgen B Dn _ _ _ hchk), fun h ↦ Bool.noConfusion h⟩
  unfold krPoleAuto at hdec
  simp only at hdec
  split_ifs at hdec with h1 h2 h3
  · exact key _ _ hdec
  · split at hdec
    · cases hdec
    · obtain ⟨τ, -, hτ⟩ := List.exists_of_findSome?_eq_some hdec
      exact key _ _ hτ

end MTower

end Curves.MT
