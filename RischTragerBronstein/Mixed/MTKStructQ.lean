import RischTragerBronstein.Mixed.MTKCert
import RischTragerBronstein.Mixed.MTKRel

/-!
# The structure theorem with rational coefficients (towards `certQ`)

`MTK.MTower.mix_structure` reads an identity `Z′ = ∑ cᵢ uᵢ′ / uᵢ` (`cᵢ` constants) in a mixed tower
as `Z = ∑ qᵢ genᵢ + κ` with constants `qᵢ`. The certificate `certC` then asks that the exponent
of an exponential level is in no relation **with constant coefficients** with the lower generators.
The certificate `certQ` only excludes the relations **with rational coefficients**; for it the
structure theorem has to give rational coefficients. This file proves that form:

* `Differential.isUnitAt_of_qind`: in `F(t)`, if `Z′ = ∑ cᵢ uᵢ′ / uᵢ` with `cᵢ ∈ F` linearly
  independent over `ℚ` (`Differential.QInd`), every `uᵢ` is a unit at every normal prime
  (the residue `∑ cᵢ ord_p uᵢ` vanishes, hence every `ord_p uᵢ`);
* `MTK.MTower.mix_structure_rat`: in a tower with `MixHyp m`, if `Z′ = ∑ cᵢ uᵢ′ / uᵢ` with the
  `cᵢ` linearly independent over `ℚ`, **each** `uᵢ′ / uᵢ` is a combination with **rational**
  coefficients of the derivatives of the generators `genX j`, `j < m`;
* `MTK.MTower.mix_structure_ratcomb`: the same for rational combinations `Λⱼ = ∑ᵢ λⱼᵢ gᵢ′ / gᵢ`
  in place of the single `uᵢ′ / uᵢ` (the form met in the degree bounds, where the constants of
  the logarithms are split over a `ℚ`-basis);
* `MTK.MTower.hom_of_certQ`: the exponential check of `certQ` (no rational relation) excludes
  `e′ + j aₘ′ e = 0` (`j ≠ 0`), the hypothesis `MixHyp.hom` of the next level;
* `MTK.MTower.pldQ`, `pldQ_spec`, `pldQ_spec_log`, `pldQ_spec_logs`: the logarithmic-derivative bound computed with
  the rational relations, and its correctness under the exponential check of `certQ`;
* `MTK.MTower.mixHyp_succ_certQ`: the level check of `certQ` proves the next level's hypotheses
  (`mixHyp_succ` with `certQ` in place of `certC`).

Not proved here: the specification of the algorithm under `certQ` (see the report of a288).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Differential

/-- `ℚ`-linear independence of a finite family, stated with integer coefficients. -/
def QInd {R ι : Type*} [Ring R] (s : Finset ι) (c : ι → R) : Prop :=
  ∀ n : ι → ℤ, ∑ i ∈ s, c i * (n i : R) = 0 → ∀ i ∈ s, n i = 0

/-- The logarithmic derivative of an integer power. -/
lemma logDeriv_zpowQ {K : Type*} [Field K] [Differential K] (x : K) (hx : x ≠ 0) (n : ℤ) :
    logDeriv (x ^ n) = n * logDeriv x := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, logDeriv_pow]; simp
  · rw [zpow_neg, zpow_natCast, ← one_div, logDeriv_div _ _ one_ne_zero (pow_ne_zero _ hx),
      logDeriv_one, logDeriv_pow]
    simp

/-- The logarithmic derivative of a product of integer powers. -/
lemma logDeriv_prod_zpow {K ι : Type*} [Field K] [Differential K] (s : Finset ι) (g : ι → K)
    (n : ι → ℤ) (hg : ∀ i ∈ s, g i ≠ 0) :
    logDeriv (∏ i ∈ s, g i ^ n i) = ∑ i ∈ s, (n i : K) * logDeriv (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, logDeriv_one]
  | insert a s ha ih =>
    have hga := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, g i ≠ 0 := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      logDeriv_mul _ _ (zpow_ne_zero _ hga)
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero _ (hgs i hi)),
      logDeriv_zpowQ _ hga, ih hgs]

/-- A common denominator of finitely many rational numbers. -/
lemma exists_common_den {α : Type*} (F : Finset α) (f : α → ℚ) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ x ∈ F, ∃ n : ℤ, (D : ℚ) * f x = n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun x hx ↦ by simp at hx⟩
  | insert a F ha ih =>
    obtain ⟨D, hD, h⟩ := ih
    refine ⟨D * (f a).den, mul_ne_zero hD (by exact_mod_cast (f a).den_nz), fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨D * (f x).num, by
        push_cast; linear_combination (D : ℚ) * Rat.mul_den_eq_num (f x)⟩
    · obtain ⟨n, hn⟩ := h x hx
      exact ⟨n * (f a).den, by push_cast; rw [← hn]; ring⟩

variable {F K : Type*} [Field F] [CharZero F] [Differential F] [Differential F[X]]
variable [Field K] [Algebra F[X] K] [IsFractionRing F[X] K] [Differential K]
variable [DifferentialAlgebra F[X] K]

local notation "φ" => algebraMap F[X] K

/-- **Residues with independent coefficients.** If `Z′ = ∑ cᵢ uᵢ′ / uᵢ` with the `cᵢ ∈ F`
linearly independent over `ℚ`, every `uᵢ` is a unit at every normal prime. -/
theorem isUnitAt_of_qind {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → K)
    (hu : ∀ i ∈ s, u i ≠ 0) (Z : K) (h : Z′ = ∑ i ∈ s, φ (C (c i)) * logDeriv (u i))
    (hind : QInd s c) (p : F[X]) (hp : Irreducible p) (hnorm : ¬p ∣ p′) :
    ∀ i ∈ s, IsUnitAt K p (u i) := by
  classical
  have hpp := hp.prime
  have hinj : Function.Injective φ := IsFractionRing.injective F[X] K
  have hp0 : φ p ≠ 0 := (map_ne_zero_iff _ hinj).mpr hp.ne_zero
  have hZ := logsum_regular s c u hu Z h p hp hnorm
  have hZ' : Z′ ∈ regularAt K p hpp := deriv_mem_regularAt hpp hZ
  choose! n g hg hug using fun i (hi : i ∈ s) ↦ exists_zpow_mul_isUnitAt (K := K) hpp (hu i hi)
  have hlog : ∀ i ∈ s, logDeriv (u i) = n i * (φ p′ / φ p) + logDeriv (g i) := by
    intro i hi
    have hg0 : g i ≠ 0 := right_ne_zero_of_mul (by rw [← hug i hi]; exact hu i hi)
    have hz : logDeriv (φ p ^ n i) = n i * (φ p′ / φ p) := by
      rw [logDeriv_zpowQ _ hp0, logDeriv, deriv_algebraMap]
    rw [hug i hi, logDeriv_mul _ _ (zpow_ne_zero _ hp0) hg0, hz]
  set Γ : F := ∑ i ∈ s, c i * (n i : F) with hΓ
  have hreg : φ (C Γ) * (φ p′ / φ p) ∈ regularAt K p hpp := by
    have e : φ (C Γ) * (φ p′ / φ p) = Z′ - ∑ i ∈ s, φ (C (c i)) * logDeriv (g i) := by
      rw [h, hΓ, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hlog i hi]
      simp only [map_mul, map_intCast]
      ring
    rw [e]
    exact sub_mem hZ' (sum_mem fun i hi ↦ mul_mem (algebraMap_mem_regularAt hpp _)
      ((hg i hi).logDeriv_mem_regularAt hpp))
  have hΓ0 : Γ = 0 := by
    by_contra hne
    have hinv : φ p′ / φ p ∈ regularAt K p hpp := by
      have e : φ p′ / φ p = φ (C Γ⁻¹) * (φ (C Γ) * (φ p′ / φ p)) := by
        rw [← mul_assoc, ← map_mul, ← C_mul, inv_mul_cancel₀ hne, C_1, map_one, one_mul]
      rw [e]
      exact mul_mem (algebraMap_mem_regularAt hpp _) hreg
    obtain ⟨a, b, hb, hab⟩ := (mem_regularAt hpp).mp hinv
    have e : a * p = p′ * b := hinj (by
      rw [map_mul, map_mul, ← hab, div_mul_eq_mul_div, div_mul_cancel₀ _ hp0])
    exact (hpp.dvd_or_dvd (Dvd.intro_left a e)).elim hnorm hb
  intro i hi
  have hn0 : n i = 0 := hind n (by rw [← hΓ]; exact hΓ0) i hi
  have e := hug i hi
  rw [hn0, zpow_zero, one_mul] at e
  rw [e]
  exact hg i hi

/-- An element of `F(t)` that is a unit at every monic irreducible polynomial lies in `F`. -/
lemma eq_C_of_isUnitAt_all (v : K)
    (hv : ∀ p : F[X], p.Monic → Irreducible p → IsUnitAt K p v) :
    ∃ e : F, e ≠ 0 ∧ v = φ (C e) := by
  have hinj : Function.Injective φ := IsFractionRing.injective F[X] K
  obtain ⟨P, hP⟩ := exists_polynomial_of_regularAt v fun p hm hp ↦
    (hv p hm hp).mem_regularAt hp.prime
  obtain ⟨Q, hQ⟩ := exists_polynomial_of_regularAt v⁻¹ fun p hm hp ↦
    (hv p hm hp).inv_mem_regularAt hp.prime
  have hv0 : v ≠ 0 := by
    obtain ⟨a, b, ha, -, hab⟩ := hv X monic_X irreducible_X
    rintro rfl
    rw [zero_mul] at hab
    exact ha (by rw [(map_eq_zero_iff _ hinj).mp hab.symm]; exact dvd_zero _)
  have hPQ : P * Q = 1 := hinj (by rw [map_mul, ← hP, ← hQ, map_one, mul_inv_cancel₀ hv0])
  have hunit : IsUnit P := ⟨⟨P, Q, hPQ, by rw [mul_comm]; exact hPQ⟩, rfl⟩
  obtain ⟨e, he, rfl⟩ := Polynomial.isUnit_iff.mp hunit
  exact ⟨e, he.ne_zero, hP⟩

/-- An element of `F(t)` that is a unit at every irreducible polynomial other than `X` is
`e Xᵏ / Xˡ` with `e ∈ F`. -/
lemma eq_C_mul_X_pow_of_isUnitAt (v : K) (hv0 : v ≠ 0)
    (hv : ∀ p : F[X], Irreducible p → ¬X ∣ p → IsUnitAt K p v) :
    ∃ (e : F) (k l : ℕ), e ≠ 0 ∧ v * φ (X ^ l) = φ (C e * X ^ k) := by
  have hinj : Function.Injective φ := IsFractionRing.injective F[X] K
  have hX0 : φ X ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  obtain ⟨n, g, hg, hvg⟩ := exists_zpow_mul_isUnitAt (K := K) (prime_X (R := F)) hv0
  have hgall : ∀ p : F[X], p.Monic → Irreducible p → IsUnitAt K p g := by
    intro p _ hp
    by_cases hXp : X ∣ p
    · obtain ⟨a, b, ha, hb, hab⟩ := hg
      exact ⟨a, b, fun h ↦ ha (hXp.trans h), fun h ↦ hb (hXp.trans h), hab⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := hv p hp hXp
      have hpX : ∀ k : ℕ, ¬p ∣ (X : F[X]) ^ k := fun k hd ↦
        hXp (hp.dvd_symm irreducible_X (hp.prime.dvd_of_dvd_pow hd))
      rw [hvg] at hab
      rcases Int.eq_nat_or_neg n with ⟨m, hm | hm⟩ <;> rw [hm] at hab
      · rw [zpow_natCast] at hab
        exact ⟨a, b * X ^ m, ha, fun h ↦ (hp.prime.dvd_or_dvd h).elim hb (hpX m), by
          rw [map_mul, map_pow, ← hab]; ring⟩
      · rw [zpow_neg, zpow_natCast] at hab
        exact ⟨a * X ^ m, b, fun h ↦ (hp.prime.dvd_or_dvd h).elim ha (hpX m), hb, by
          rw [map_mul, map_pow, ← hab, mul_comm _ (φ X ^ m), ← mul_assoc, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero m hX0), one_mul]⟩
  obtain ⟨e, he, hge⟩ := eq_C_of_isUnitAt_all g hgall
  rcases Int.eq_nat_or_neg n with ⟨m, hm | hm⟩ <;> rw [hm, hge] at hvg
  · rw [zpow_natCast] at hvg
    exact ⟨e, m, 0, he, by rw [hvg, pow_zero, map_one, mul_one, map_mul, map_pow, mul_comm]⟩
  · rw [zpow_neg, zpow_natCast] at hvg
    exact ⟨e, 0, m, he, by
      rw [hvg, pow_zero, mul_one, map_pow, mul_comm _ (φ X ^ m), ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero m hX0), one_mul]⟩

end Differential

namespace MTK

open Tower.PrimN Tower.NestP Tower.NestM Tower.NestX CPoly

open CPoly Sup Curves.LT Tower.PrimN Tower.NestP Tower.NestM Tower.NestX

universe u

namespace MTower

variable {Rk : Type} [Field Rk] [DecidableEq Rk] [CharZero Rk] [CPoly.HasRatRoots Rk] [HasNatTest Rk] {ks : (m : ℕ) → KindC Rk m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L] [Algebra Rk Cc]

variable (T : MTower Rk ks Cc L)

/-- The generator of level `i` lies in `F (i + 1)`. -/
lemma genX_mem (i : ℕ) : T.genX i ∈ T.F (i + 1) := by
  unfold genX
  split
  · exact T.mem_F_succ.mpr (IntermediateField.mem_adjoin_simple_self _ _)
  · exact T.le_succ i (T.ev_mem i _)

set_option maxHeartbeats 1600000 in
/-- **The structure theorem with rational coefficients.** In a tower with `MixHyp m`, if
`Z′ = ∑ cᵢ uᵢ′ / uᵢ` with `Z, uᵢ ∈ F m` and constants `cᵢ` linearly independent over `ℚ`, each
`uᵢ′ / uᵢ` is a combination with rational coefficients of the derivatives of the generators. -/
theorem mix_structure_rat : ∀ (m : ℕ), T.MixHyp m → ∀ (Z : L), Z ∈ T.F m →
    ∀ {ι : Type} (s : Finset ι) (c : ι → Cc) (u : ι → L), (∀ i ∈ s, u i ∈ T.F m ∧ u i ≠ 0) →
    QInd s c → Z′ = ∑ i ∈ s, algebraMap Cc L (c i) * logDeriv (u i) →
    ∃ r : ι → ℕ → ℚ, ∀ i ∈ s,
      logDeriv (u i) = ∑ j ∈ Finset.range m, ((r i j : ℚ) : L) * (T.genX j)′
  | 0, _, Z, hZ, ι, s, c, u, hu, hind, hd => by
    classical
    have hK : ∀ c : Cc, (algebraMap Cc L c)′ = 0 := fun c ↦ by
      rw [deriv_algebraMap, T.hC, map_zero]
    have htr : Transcendental Cc T.x := T.htrx
    have hw : (T.x)′ = aeval T.x (C (1 : Cc)) := by rw [aeval_C, map_one]; exact T.hx
    let _ := algebraAdjoinSimple (F := Cc) T.x
    let _ : Differential Cc[X] := polynomialOfDeriv (C (1 : Cc))
    let _ : Differential Cc⟮T.x⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple T.x _ hw)
    have hFR : IsFractionRing Cc[X] Cc⟮T.x⟯ := isFractionRing_adjoin_simple _ htr
    have hDA : DifferentialAlgebra Cc[X] Cc⟮T.x⟯ := differentialAlgebra_adjoin_simple _ _ hw
    have hcoe : ∀ P, ((algebraMap Cc[X] Cc⟮T.x⟯ P : Cc⟮T.x⟯) : L) = aeval T.x P :=
      algebraMap_adjoinSimple _
    have hdK : ∀ y : Cc⟮T.x⟯, ((y′ : Cc⟮T.x⟯) : L) = (y : L)′ := fun y ↦ rfl
    have hcoeLog : ∀ y : Cc⟮T.x⟯, ((logDeriv y : Cc⟮T.x⟯) : L) = logDeriv (y : L) := by
      intro y; unfold logDeriv; rw [IntermediateField.coe_div]; rfl
    have hconstP : ∀ P : Cc[X], P′ = 0 → ∃ e : Cc, P = C e := fun P hP ↦ by
      refine ⟨P.coeff 0, ?_⟩
      ext k
      rcases k with _ | k
      · simp
      · have h1 : (implicitDeriv (C (1 : Cc)) P).coeff k = 0 := by
          have h2 : implicitDeriv (C (1 : Cc)) P = 0 := hP
          rw [h2, coeff_zero]
        rw [coeff_implicitDeriv_C, T.hC, zero_add, one_mul] at h1
        have hk : ((k : Cc) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        rw [coeff_C, if_neg (Nat.succ_ne_zero k)]
        exact (mul_eq_zero.mp h1).resolve_right hk
    set u'' : ι → Cc⟮T.x⟯ := fun i ↦ if h : u i ∈ Cc⟮T.x⟯ then ⟨u i, h⟩ else 1 with hu''d
    have hu'' : ∀ i ∈ s, ((u'' i : Cc⟮T.x⟯) : L) = u i := fun i hi ↦ by
      simp only [hu''d]; rw [dif_pos (show u i ∈ Cc⟮T.x⟯ from (hu i hi).1)]
    have hu''0 : ∀ i ∈ s, u'' i ≠ 0 := fun i hi h0 ↦ (hu i hi).2 (by rw [← hu'' i hi, h0]; rfl)
    set ZK : Cc⟮T.x⟯ := ⟨Z, hZ⟩ with hZK
    have hdK' : ZK′ = ∑ i ∈ s, algebraMap Cc[X] Cc⟮T.x⟯ (C (c i)) * logDeriv (u'' i) :=
      Subtype.ext (by
        rw [hdK, AddSubmonoidClass.coe_finset_sum]
        change Z′ = _
        rw [hd]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [IntermediateField.coe_mul, hcoe, aeval_C, hcoeLog, hu'' i hi])
    refine ⟨fun _ _ ↦ 0, fun i hi ↦ ?_⟩
    obtain ⟨e, he, hue⟩ := eq_C_of_isUnitAt_all (K := Cc⟮T.x⟯) (u'' i) fun p _ hp ↦
      isUnitAt_of_qind s c u'' hu''0 ZK hdK' hind p hp
        (not_dvd_deriv_of_irreducible_primitive (1 : Cc) (fun _ ↦ rfl) hconstP hp) i hi
    have h1 := congrArg Subtype.val hue
    rw [hcoe, aeval_C, hu'' i hi] at h1
    rw [Finset.range_zero, Finset.sum_empty, h1, logDeriv, hK, zero_div]
  | m + 1, h, Z, hZ, ι, s, c, u, hu, hind, hd => by
    classical
    have hm := h.mono
    have hK : ∀ c : Cc, (algebraMap Cc L c)′ = 0 := fun c ↦ by
      rw [deriv_algebraMap, T.hC, map_zero]
    have hQ : ∀ q : ℚ, ((q : L))′ = 0 := fun q ↦ by
      rw [← map_ratCast (algebraMap Cc L) q]; exact hK _
    have hZc : ∀ k : ℤ, ((k : L))′ = 0 := fun k ↦ by
      rw [← map_intCast (algebraMap Cc L) k]; exact hK _
    have hQmem : ∀ q : ℚ, (q : L) ∈ T.F m := fun q ↦ by
      rw [← map_ratCast (algebraMap Cc L) q]; exact (T.F m).algebraMap_mem _
    have htr : Transcendental (T.F m) (T.ts m) := h.tr m (by omega)
    set t := T.ts m with ht
    have hw := T.deriv_ts_aeval m
    let _ := algebraAdjoinSimple (F := T.F m) t
    let _ : Differential (T.F m)[X] := polynomialOfDeriv (T.wPoly m)
    let _ : Differential (T.F m)⟮t⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple t _ hw)
    have hFR : IsFractionRing (T.F m)[X] (T.F m)⟮t⟯ := isFractionRing_adjoin_simple _ htr
    have hDA : DifferentialAlgebra (T.F m)[X] (T.F m)⟮t⟯ := differentialAlgebra_adjoin_simple _ _ hw
    have hcoe : ∀ P, ((algebraMap (T.F m)[X] (T.F m)⟮t⟯ P : (T.F m)⟮t⟯) : L) = aeval t P :=
      algebraMap_adjoinSimple _
    have hdK : ∀ y : (T.F m)⟮t⟯, ((y′ : (T.F m)⟮t⟯) : L) = (y : L)′ := fun y ↦ rfl
    have hcoeLog : ∀ y : (T.F m)⟮t⟯, ((logDeriv y : (T.F m)⟮t⟯) : L) = logDeriv (y : L) := by
      intro y; unfold logDeriv; rw [IntermediateField.coe_div]; rfl
    set u'' : ι → (T.F m)⟮t⟯ := fun i ↦ if h : u i ∈ (T.F m)⟮t⟯ then ⟨u i, h⟩ else 1 with hu''d
    have hu'' : ∀ i ∈ s, ((u'' i : (T.F m)⟮t⟯) : L) = u i := fun i hi ↦ by
      simp only [hu''d]; rw [dif_pos ((T.mem_F_succ).mp (hu i hi).1)]
    have hu''0 : ∀ i ∈ s, u'' i ≠ 0 := fun i hi h0 ↦ (hu i hi).2 (by rw [← hu'' i hi, h0]; rfl)
    set ZK : (T.F m)⟮t⟯ := ⟨Z, (T.mem_F_succ).mp hZ⟩ with hZK
    have hcK : ∀ i, ((algebraMap (T.F m)[X] (T.F m)⟮t⟯ (C (algebraMap Cc (T.F m) (c i))) :
        (T.F m)⟮t⟯) : L) = algebraMap Cc L (c i) := fun i ↦ by
      rw [hcoe, aeval_C]; rfl
    have hdK' : ZK′ = ∑ i ∈ s, algebraMap (T.F m)[X] (T.F m)⟮t⟯ (C (algebraMap Cc (T.F m) (c i))) *
        logDeriv (u'' i) := Subtype.ext (by
      rw [hdK, AddSubmonoidClass.coe_finset_sum]
      change Z′ = _
      rw [hd]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [IntermediateField.coe_mul, hcK, hcoeLog, hu'' i hi])
    have hsumE : ∀ (z0 : T.F m), ((algebraMap (T.F m)[X] (T.F m)⟮t⟯ (C z0) : (T.F m)⟮t⟯) : L) =
        (z0 : L) := fun z0 ↦ by rw [hcoe, aeval_C]; rfl
    have hind' : QInd s (fun i ↦ algebraMap Cc (T.F m) (c i)) := fun n hn ↦ hind n (by
      apply (algebraMap Cc (T.F m)).injective
      rw [map_sum, map_zero, ← hn]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_intCast])
    have ht0 : t ≠ 0 := fun h0 ↦ htr (by rw [h0]; exact isAlgebraic_zero)
    cases hk : ks m with
    | exp a =>
      have hDe : ∀ P : (T.F m)[X], P′ = implicitDeriv (C (T.val m a)′ * X) P := fun P ↦ by
        change implicitDeriv (T.wPoly m) P = _
        rw [T.wPoly_exp (T.lt_of_transcendental htr) hk]
      obtain ⟨z0, -, -, -, hZz, -⟩ := exp_logsum_structure (K := (T.F m)⟮t⟯) hDe
        (fun p hp hXp ↦ T.normal_exp m htr hk p hp hXp) (h.hom m (by omega) a hk) s
        (fun i ↦ algebraMap Cc (T.F m) (c i)) u'' hu''0 ZK hdK'
      have hZv : Z = (z0 : L) := by
        have h1 := congrArg Subtype.val hZz
        rw [hsumE] at h1
        exact h1
      have hun : ∀ i, ∃ (e : T.F m) (k l : ℕ), i ∈ s → (e ≠ 0 ∧
          u'' i * algebraMap (T.F m)[X] (T.F m)⟮t⟯ (X ^ l) =
            algebraMap (T.F m)[X] (T.F m)⟮t⟯ (C e * X ^ k)) := fun i ↦ by
        by_cases hi : i ∈ s
        · obtain ⟨e, k, l, he, hel⟩ := eq_C_mul_X_pow_of_isUnitAt (K := (T.F m)⟮t⟯) (u'' i)
            (hu''0 i hi) fun p hp hXp ↦
            isUnitAt_of_qind s _ u'' hu''0 ZK hdK' hind' p hp (T.normal_exp m htr hk p hp hXp) i hi
          exact ⟨e, k, l, fun _ ↦ ⟨he, hel⟩⟩
        · exact ⟨1, 0, 0, fun h ↦ absurd h hi⟩
      choose e k l hekl using hun
      have hta : t′ = (T.ev m a)′ * t := by
        rw [hw, T.wPoly_exp (T.lt_of_transcendental htr) hk, map_mul, aeval_C, aeval_X]; rfl
      have hlt : logDeriv t = (T.ev m a)′ := by
        unfold logDeriv; rw [hta, mul_div_assoc, div_self ht0, mul_one]
      have heL : ∀ i ∈ s, ((e i : T.F m) : L) ≠ 0 := fun i hi h0 ↦ (hekl i hi).1 (Subtype.ext h0)
      have hlu : ∀ i ∈ s, logDeriv (u i) =
          logDeriv ((e i : T.F m) : L) + ((k i : L) - (l i : L)) * (T.ev m a)′ := by
        intro i hi
        have h1 := congrArg Subtype.val (hekl i hi).2
        rw [IntermediateField.coe_mul, hcoe, hcoe, hu'' i hi, map_pow, aeval_X, map_mul, aeval_C,
          map_pow, aeval_X] at h1
        have h1' : u i * t ^ l i = ((e i : T.F m) : L) * t ^ k i := h1
        have h2 := congrArg logDeriv h1'
        rw [logDeriv_mul _ _ (hu i hi).2 (pow_ne_zero _ ht0),
          logDeriv_mul _ _ (heL i hi) (pow_ne_zero _ ht0), logDeriv_pow, logDeriv_pow, hlt] at h2
        linear_combination h2
      set N : Cc := ∑ i ∈ s, c i * ((k i : Cc) - (l i : Cc)) with hN
      have hmem : Z - algebraMap Cc L N * T.ev m a ∈ T.F m := by
        rw [hZv]; exact sub_mem z0.2 (mul_mem ((T.F m).algebraMap_mem N) (T.ev_mem m a))
      have hrec : (Z - algebraMap Cc L N * T.ev m a)′ =
          ∑ i ∈ s, algebraMap Cc L (c i) * logDeriv ((e i : T.F m) : L) := by
        rw [map_sub, Derivation.leibniz, hK, smul_zero, add_zero, smul_eq_mul, hd, hN, map_sum,
          Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hlu i hi]
        simp only [map_mul, map_sub, map_natCast]
        ring
      obtain ⟨r, hr⟩ := mix_structure_rat m hm _ hmem s c (fun i ↦ ((e i : T.F m) : L))
        (fun i hi ↦ ⟨(e i).2, heL i hi⟩) hind hrec
      refine ⟨fun i j ↦ if j = m then ((k i : ℚ) - (l i : ℚ)) else r i j, fun i hi ↦ ?_⟩
      show logDeriv (u i) = ∑ j ∈ Finset.range (m + 1),
        (((if j = m then ((k i : ℚ) - (l i : ℚ)) else r i j : ℚ)) : L) * (T.genX j)′
      have hsum : ∑ j ∈ Finset.range m,
          (((if j = m then ((k i : ℚ) - (l i : ℚ)) else r i j : ℚ)) : L) * (T.genX j)′ =
          ∑ j ∈ Finset.range m, ((r i j : ℚ) : L) * (T.genX j)′ :=
        Finset.sum_congr rfl fun j hj ↦ by rw [if_neg (Finset.mem_range.mp hj).ne]
      have hg : T.genX m = T.ev m a := by simp only [genX, hk]
      rw [Finset.sum_range_succ, if_pos rfl, hsum, ← hr i hi, hlu i hi, hg]
      push_cast
      ring
    | prim η =>
      have hD : ∀ P : (T.F m)[X], P′ = implicitDeriv (C (T.val m η)) P := fun P ↦ by
        change implicitDeriv (T.wPoly m) P = _
        rw [T.wPoly_prim (T.lt_of_transcendental htr) hk]
      obtain ⟨d, z0, -, hd0, -, hZz, -⟩ := prim_logsum_structure (K := (T.F m)⟮t⟯) hD
        (fun p hp ↦ T.normal_prim m htr hk p hp) (h.nd m (by omega) η hk) s
        (fun i ↦ algebraMap Cc (T.F m) (c i)) u'' hu''0 ZK hdK'
      obtain ⟨κd, rfl⟩ := T.const_F d hd0
      obtain ⟨v, hv0, hv⟩ := h.log m (by omega) η hk
      have hZv : Z = algebraMap Cc L κd * t + (z0 : L) := by
        have h1 := congrArg Subtype.val hZz
        rw [hcoe] at h1
        change Z = _ at h1
        rw [h1, map_add, map_mul, aeval_C, aeval_C, aeval_X]
        rfl
      have hun : ∀ i, ∃ e : T.F m, i ∈ s → (e ≠ 0 ∧
          u'' i = algebraMap (T.F m)[X] (T.F m)⟮t⟯ (C e)) := fun i ↦ by
        by_cases hi : i ∈ s
        · obtain ⟨e, he, hel⟩ := eq_C_of_isUnitAt_all (K := (T.F m)⟮t⟯) (u'' i) fun p _ hp ↦
            isUnitAt_of_qind s _ u'' hu''0 ZK hdK' hind' p hp (T.normal_prim m htr hk p hp) i hi
          exact ⟨e, fun _ ↦ ⟨he, hel⟩⟩
        · exact ⟨1, fun h ↦ absurd h hi⟩
      choose e he using hun
      have heL : ∀ i ∈ s, ((e i : T.F m) : L) ≠ 0 := fun i hi h0 ↦ (he i hi).1 (Subtype.ext h0)
      have hue : ∀ i ∈ s, u i = ((e i : T.F m) : L) := fun i hi ↦ by
        have h1 := congrArg Subtype.val (he i hi).2
        rw [hsumE, hu'' i hi] at h1
        exact h1
      have hvL : ((v : T.F m) : L) ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
      have hηL : T.ev m η = logDeriv ((v : T.F m) : L) := by
        have h1 := congrArg Subtype.val hv
        rw [T.coe_logDeriv_FX] at h1
        exact h1
      have htv : t′ = logDeriv ((v : T.F m) : L) := by
        rw [hw, T.wPoly_prim (T.lt_of_transcendental htr) hk, aeval_C, ← hηL]; rfl
      have hz0 : ((z0 : T.F m) : L)′ =
          ∑ i ∈ s, algebraMap Cc L (c i) * logDeriv ((e i : T.F m) : L) -
            algebraMap Cc L κd * logDeriv ((v : T.F m) : L) := by
        have h1 : Z′ = algebraMap Cc L κd * t′ + ((z0 : T.F m) : L)′ := by
          rw [hZv, map_add, Derivation.leibniz, hK, smul_zero, add_zero, smul_eq_mul]
        have h2 : Z′ = ∑ i ∈ s, algebraMap Cc L (c i) * logDeriv ((e i : T.F m) : L) := by
          rw [hd]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hue i hi]
        rw [← h2, h1, htv]; ring
      have hg : T.genX m = t := by simp only [genX, hk, ht]
      set c' : Option ι → Cc := fun o ↦ o.elim (-κd) c with hc'
      by_cases hdep : QInd (Finset.insertNone s) c'
      · -- `κd` independent of the `cᵢ`: then `v′ / v` is a derivative in `F m`
        exfalso
        obtain ⟨u', hu'n, hu's⟩ : ∃ u' : Option ι → L, u' none = ((v : T.F m) : L) ∧
            ∀ i, u' (some i) = ((e i : T.F m) : L) :=
          ⟨fun o ↦ o.elim ((v : T.F m) : L) fun i ↦ ((e i : T.F m) : L), rfl, fun _ ↦ rfl⟩
        have hrec : ((z0 : T.F m) : L)′ = ∑ o ∈ Finset.insertNone s,
            algebraMap Cc L (c' o) * logDeriv (u' o) := by
          rw [Finset.sum_insertNone, hz0, hu'n]
          simp only [hc', Option.elim, hu's]
          rw [map_neg]; ring
        obtain ⟨r, hr⟩ := mix_structure_rat m hm _ z0.2 (Finset.insertNone s) c' u' (by
          intro o ho
          cases o with
          | none => rw [hu'n]; exact ⟨v.2, hvL⟩
          | some i =>
            have hi : i ∈ s := by simpa using ho
            rw [hu's]; exact ⟨(e i).2, heL i hi⟩) hdep hrec
        have hrn := hr none (by simp)
        rw [hu'n] at hrn
        refine h.nd m (by omega) η hk ⟨∑ j ∈ Finset.range m, ((r none j : ℚ) : L) * T.genX j,
          sum_mem fun j hj ↦ mul_mem (hQmem _)
            (T.F_mono (by have := Finset.mem_range.mp hj; omega) (T.genX_mem j))⟩ (Subtype.ext ?_)
        rw [coe_deriv]
        change (∑ j ∈ Finset.range m, ((r none j : ℚ) : L) * T.genX j)′ = T.ev m η
        rw [hηL, hrn, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Derivation.leibniz, hQ, smul_zero, add_zero, smul_eq_mul]
      · -- `κd` is a rational combination of the `cᵢ`
        unfold QInd at hdep
        push_neg at hdep
        obtain ⟨n, hn0, o, ho, hno⟩ := hdep
        rw [Finset.sum_insertNone] at hn0
        simp only [hc', Option.elim] at hn0
        have hnn : n none ≠ 0 := by
          intro h0
          rw [h0, Int.cast_zero, mul_zero, zero_add] at hn0
          have hall := hind (fun i ↦ n (some i)) hn0
          cases o with
          | none => exact hno h0
          | some i => exact hno (hall i (by simpa using ho))
        obtain ⟨D, hD'⟩ : ∃ D : ℤ, D = n none := ⟨_, rfl⟩
        rw [← hD'] at hn0 hnn
        have hDL : (D : L) ≠ 0 := Int.cast_ne_zero.mpr hnn
        have hκ : algebraMap Cc L κd * (D : L) =
            ∑ i ∈ s, algebraMap Cc L (c i) * (n (some i) : L) := by
          have h1 := congrArg (algebraMap Cc L) hn0
          simp only [map_add, map_neg, map_mul, map_sum, map_intCast, map_zero] at h1
          linear_combination -h1
        obtain ⟨w, hwdef⟩ : ∃ w : ι → L, ∀ i,
            w i = ((e i : T.F m) : L) ^ D * ((v : T.F m) : L) ^ (-(n (some i))) :=
          ⟨_, fun _ ↦ rfl⟩
        have hlw : ∀ i ∈ s, logDeriv (w i) = (D : L) * logDeriv ((e i : T.F m) : L) +
            ((-(n (some i)) : ℤ) : L) * logDeriv ((v : T.F m) : L) := fun i hi ↦ by
          rw [hwdef, logDeriv_mul _ _ (zpow_ne_zero _ (heL i hi)) (zpow_ne_zero _ hvL),
            logDeriv_zpowQ _ (heL i hi), logDeriv_zpowQ _ hvL]
        have hrec : ((D : L) * ((z0 : T.F m) : L))′ =
            ∑ i ∈ s, algebraMap Cc L (c i) * logDeriv (w i) := by
          have e1 : ∑ i ∈ s, algebraMap Cc L (c i) * logDeriv (w i) =
              ∑ i ∈ s, (D : L) * (algebraMap Cc L (c i) * logDeriv ((e i : T.F m) : L)) -
                (∑ i ∈ s, algebraMap Cc L (c i) * (n (some i) : L)) *
                  logDeriv ((v : T.F m) : L) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [hlw i hi]; push_cast; ring
          rw [Derivation.leibniz, hZc, smul_zero, add_zero, smul_eq_mul, hz0, mul_sub,
            Finset.mul_sum, e1, ← hκ]
          ring
        obtain ⟨r, hr⟩ := mix_structure_rat m hm _ (mul_mem ((T.F m).intCast_mem D) z0.2) s c w
          (fun i hi ↦ ⟨by rw [hwdef]; exact mul_mem (zpow_mem (e i).2 _) (zpow_mem v.2 _),
            by rw [hwdef]; exact mul_ne_zero (zpow_ne_zero _ (heL i hi)) (zpow_ne_zero _ hvL)⟩)
          hind hrec
        refine ⟨fun i j ↦ if j = m then (n (some i) : ℚ) / (D : ℚ) else r i j / (D : ℚ),
          fun i hi ↦ ?_⟩
        show logDeriv (u i) = ∑ j ∈ Finset.range (m + 1),
          (((if j = m then (n (some i) : ℚ) / (D : ℚ) else r i j / (D : ℚ) : ℚ)) : L) *
            (T.genX j)′
        have hsum : ∑ j ∈ Finset.range m,
            (((if j = m then (n (some i) : ℚ) / (D : ℚ) else r i j / (D : ℚ) : ℚ)) : L) *
              (T.genX j)′ =
            (∑ j ∈ Finset.range m, ((r i j : ℚ) : L) * (T.genX j)′) / (D : L) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [if_neg (Finset.mem_range.mp hj).ne]; push_cast; ring
        have h3 := hr i hi
        rw [hlw i hi] at h3
        rw [Finset.sum_range_succ, if_pos rfl, hsum, hue i hi, hg, htv, ← h3]
        push_cast
        field_simp
        ring

/-- **The structure theorem for rational combinations.** If `Z′ = ∑ⱼ cⱼ Λⱼ` where the constants
`cⱼ` are linearly independent over `ℚ` and each `Λⱼ = ∑ᵢ λⱼᵢ gᵢ′ / gᵢ` is a combination with
rational coefficients of logarithmic derivatives in `F m`, then each `Λⱼ` is a combination with
rational coefficients of the derivatives of the generators. -/
theorem mix_structure_ratcomb (m : ℕ) (hM : T.MixHyp m) (Z : L) (hZ : Z ∈ T.F m) {ι J : Type}
    (s : Finset ι) (S : Finset J) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ T.F m ∧ g i ≠ 0)
    (c : J → Cc) (hind : QInd S c) (lam : J → ι → ℚ)
    (hd : Z′ = ∑ j ∈ S, algebraMap Cc L (c j) *
      ∑ i ∈ s, ((lam j i : ℚ) : L) * logDeriv (g i)) :
    ∃ r : J → ℕ → ℚ, ∀ j ∈ S, ∑ i ∈ s, ((lam j i : ℚ) : L) * logDeriv (g i) =
      ∑ k ∈ Finset.range m, ((r j k : ℚ) : L) * (T.genX k)′ := by
  classical
  have hK : ∀ c : Cc, (algebraMap Cc L c)′ = 0 := fun c ↦ by
    rw [deriv_algebraMap, T.hC, map_zero]
  have hZc : ∀ k : ℤ, ((k : L))′ = 0 := fun k ↦ by
    rw [← map_intCast (algebraMap Cc L) k]; exact hK _
  obtain ⟨D, hD, hDn⟩ := exists_common_den (S ×ˢ s) (fun p ↦ lam p.1 p.2)
  choose! n hn using hDn
  have hDL : (D : L) ≠ 0 := Int.cast_ne_zero.mpr hD
  obtain ⟨w, hw⟩ : ∃ w : J → L, ∀ j, w j = ∏ i ∈ s, g i ^ n (j, i) := ⟨_, fun _ ↦ rfl⟩
  have hlw : ∀ j ∈ S, logDeriv (w j) =
      (D : L) * ∑ i ∈ s, ((lam j i : ℚ) : L) * logDeriv (g i) := by
    intro j hj
    rw [hw, logDeriv_prod_zpow s g _ (fun i hi ↦ (hg i hi).2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 : (D : ℚ) * lam j i = n (j, i) := hn (j, i) (Finset.mk_mem_product hj hi)
    have h2 : ((n (j, i) : ℤ) : L) = (D : L) * ((lam j i : ℚ) : L) := by
      have h3 := congrArg (fun q : ℚ ↦ (q : L)) h1
      push_cast at h3
      exact h3.symm
    rw [h2]; ring
  have hrec : ((D : L) * Z)′ = ∑ j ∈ S, algebraMap Cc L (c j) * logDeriv (w j) := by
    rw [Derivation.leibniz, hZc, smul_zero, add_zero, smul_eq_mul, hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hlw j hj]; ring
  obtain ⟨r, hr⟩ := T.mix_structure_rat m hM _ (mul_mem ((T.F m).intCast_mem D) hZ) S c w
    (fun j hj ↦ ⟨by rw [hw]; exact prod_mem fun i hi ↦ zpow_mem (hg i hi).1 _,
      by rw [hw]; exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero _ (hg i hi).2⟩)
    hind hrec
  refine ⟨fun j k ↦ r j k / (D : ℚ), fun j hj ↦ ?_⟩
  show _ = ∑ k ∈ Finset.range m, ((r j k / (D : ℚ) : ℚ) : L) * (T.genX k)′
  have h3 := hr j hj
  rw [hlw j hj] at h3
  have h4 : ∑ i ∈ s, ((lam j i : ℚ) : L) * logDeriv (g i) =
      (∑ k ∈ Finset.range m, ((r j k : ℚ) : L) * (T.genX k)′) / (D : L) := by
    rw [← h3, mul_div_cancel_left₀ _ hDL]
  rw [h4, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-! ### The exponential check with rational relations -/

section CertQ

variable [HasQRel Rk]

/-- Under the exponential check of `certQ`, `aₘ′` is not a rational combination of the
`genX i′`. -/
lemma no_ratrel_gensD (m : ℕ) (h : T.Tr m) {a : LC Rk m}
    (hc2 : ∀ u ∈ mrelQ Rk ks m ((MO Rk ks m).deriv a :: gensDC Rk ks m), u.getD 0 0 = 0) (c0 : ℚ)
    (q : ℕ → ℚ)
    (hrel : (c0 : L) * (T.ev m a)′ =
      ∑ i ∈ Finset.range m, ((q i : ℚ) : L) * (T.genX i)′) : c0 = 0 := by
  set vs : List (LC Rk m) := (MO Rk ks m).deriv a :: gensDC Rk ks m with hvs
  obtain ⟨hl, hv⟩ := T.gensD_spec m h
  have hlen : vs.length = m + 1 := by simp [hvs, hl]
  set f : ℕ → ℚ := fun j ↦ if j = 0 then c0 else -q (j - 1) with hf
  have hcast : ∀ r : ℚ, algebraMap Cc L (algebraMap ℚ Cc r) = (r : L) := fun r ↦ by
    rw [eq_ratCast (algebraMap ℚ Cc) r, map_ratCast]
  have h0 := T.mrelQ_coeff0 m h vs hc2 ((List.range vs.length).map f) (by simp)
    (Subtype.ext (by
      rw [List.map_map, T.rel_val m h vs (algebraMap ℚ Cc ∘ f), ZeroMemClass.coe_zero, hlen,
        Finset.sum_range_succ']
      have e : ∀ j ∈ Finset.range m, algebraMap Cc L ((algebraMap ℚ Cc ∘ f) (j + 1)) *
          (((T.MP m h).sem (vs.getD (j + 1) (MO Rk ks m).zero) : T.F m) : L) =
          -(((q j : ℚ) : L) * (T.genX j)′) := fun j hj ↦ by
        rw [hvs, List.getD_cons_succ, hv j (Finset.mem_range.mp hj), Function.comp_apply, hcast]
        simp [hf]
      rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
      have e0 : (((T.MP m h).sem (vs.getD 0 (MO Rk ks m).zero) : T.F m) : L) =
          (T.ev m a)′ := by
        rw [hvs, List.getD_cons_zero, (T.MP m h).sem_deriv, coe_deriv, T.sem_MP]
      rw [e0, Function.comp_apply, hcast]
      simp only [hf, if_pos rfl]
      rw [hrel]
      ring))
  rw [NestTower.getD_range_map _ _ (by rw [hlen]; omega)] at h0
  simpa [hf] using h0

/-- **At an exponential level certified by `certQ` there is no `e′ + j aₘ′ e = 0`.** -/
theorem hom_of_certQ (m : ℕ) (hM : T.MixHyp m) {a : LC Rk m}
    (hc2 : ∀ u ∈ mrelQ Rk ks m ((MO Rk ks m).deriv a :: gensDC Rk ks m), u.getD 0 0 = 0)
    (j : ℤ) (hj : j ≠ 0) (e : T.F m) (he : e ≠ 0) :
    e′ + (j : T.F m) * (T.val m a)′ * e ≠ 0 := by
  intro h0
  have heE : (e : L) ≠ 0 := fun h ↦ he (Subtype.ext h)
  have hjE : ((j : L))′ = 0 := by simpa using T.deriv_ratCast_E (j : Rk)
  have h0E : (e : L)′ + (j : L) * (T.ev m a)′ * (e : L) = 0 := by
    have := congrArg Subtype.val h0
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, coe_deriv,
      ZeroMemClass.coe_zero] at this
    rw [← this]
    push_cast
    rfl
  have hmem : -(j : L) * T.ev m a ∈ T.F m :=
    mul_mem (by simpa using neg_mem ((T.F m).intCast_mem j)) (T.ev_mem m a)
  have hd : (-(j : L) * T.ev m a)′ =
      ∑ i ∈ ({()} : Finset Unit), algebraMap Cc L ((fun _ ↦ (1 : Cc)) i) *
        logDeriv ((fun _ ↦ (e : L)) i) := by
    simp only [Finset.sum_singleton, map_one, one_mul]
    unfold logDeriv
    rw [Derivation.leibniz, map_neg, hjE]
    simp only [smul_eq_mul, neg_zero, mul_zero, add_zero]
    field_simp
    linear_combination -h0E
  have hind : QInd ({()} : Finset Unit) (fun _ ↦ (1 : Cc)) := fun n hn i _ ↦ by
    cases i
    simpa using hn
  obtain ⟨r, hr⟩ := T.mix_structure_rat m hM _ hmem {()} (fun _ ↦ 1) (fun _ ↦ (e : L))
    (fun _ _ ↦ ⟨e.2, heE⟩) hind hd
  have hr1 : logDeriv (e : L) = ∑ i ∈ Finset.range m, ((r () i : ℚ) : L) * (T.genX i)′ :=
    hr () (by simp)
  have hle : logDeriv (e : L) = -(j : L) * (T.ev m a)′ := by
    unfold logDeriv
    field_simp
    linear_combination h0E
  have h1 := T.no_ratrel_gensD m hM.tr hc2 (-(j : ℚ)) (fun i ↦ r () i) (by
    rw [← hr1, hle]; push_cast; ring)
  exact hj (by exact_mod_cast neg_eq_zero.mp h1)

/-! ### The logarithmic-derivative bound with rational relations -/

/-- **The logarithmic-derivative bound for `certQ`**: the rational `μ` for which `R + μ aₘ′` is
a rational combination of the derivatives of the lower generators (`R` is the whole remaining
term, not a derivative `V′` as in `pldC`). -/
def pldQ (Rk : Type) [Field Rk] [DecidableEq Rk] [CharZero Rk] [CPoly.HasRatRoots Rk]
    [HasNatTest Rk] [HasQRel Rk] (ks : (m : ℕ) → KindC Rk m) (m : ℕ) (R a : LC Rk m) : Option ℚ :=
  match (mrelQ Rk ks m (R :: (MO Rk ks m).deriv a :: gensDC Rk ks m)).find?
      (fun u ↦ u.getD 0 0 ≠ 0) with
  | some u => some (u.getD 1 0 / u.getD 0 0)
  | none => none

set_option maxHeartbeats 1600000 in
/-- **`pldQ` is correct under the exponential check of `certQ`**: if `R + μ aₘ′` is a rational
combination of the `genX i′` with `μ` rational, `pldQ` returns `μ` (so `μ` is unique). -/
theorem pldQ_spec (m : ℕ) (h : T.Tr m) {a : LC Rk m}
    (hc2 : ∀ u ∈ mrelQ Rk ks m ((MO Rk ks m).deriv a :: gensDC Rk ks m), u.getD 0 0 = 0)
    (R : LC Rk m) (μ : ℚ) (q : ℕ → ℚ)
    (hrel : T.ev m R + (μ : L) * (T.ev m a)′ =
      ∑ i ∈ Finset.range m, ((q i : ℚ) : L) * (T.genX i)′) :
    pldQ Rk ks m R a = some μ := by
  classical
  set O := MO Rk ks m with hO
  set vs : List (LC Rk m) := R :: O.deriv a :: gensDC Rk ks m with hvs
  obtain ⟨hlD, hvD⟩ := T.gensD_spec m h
  have hlen : vs.length = m + 2 := by simp [hvs, hlD]
  have hcast : ∀ r : ℚ, algebraMap Cc L (algebraMap ℚ Cc r) = (r : L) := fun r ↦ by
    rw [eq_ratCast (algebraMap ℚ Cc) r, map_ratCast]
  have hsum : ∀ g : ℕ → ℚ, ∑ j ∈ Finset.range vs.length, algebraMap Cc L (algebraMap ℚ Cc (g j)) *
      (((T.MP m h).sem (vs.getD j O.zero) : T.F m) : L) =
      ((g 0 : ℚ) : L) * T.ev m R + ((g 1 : ℚ) : L) * (T.ev m a)′ +
        ∑ j ∈ Finset.range m, ((g (j + 2) : ℚ) : L) * (T.genX j)′ := by
    intro g
    rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ', zero_add]
    have e : ∀ j ∈ Finset.range m, algebraMap Cc L (algebraMap ℚ Cc (g (j + 1 + 1))) *
        (((T.MP m h).sem (vs.getD (j + 1 + 1) O.zero) : T.F m) : L) =
        ((g (j + 2) : ℚ) : L) * (T.genX j)′ := fun j hj ↦ by
      rw [hvs, List.getD_cons_succ, List.getD_cons_succ, hvD j (Finset.mem_range.mp hj), hcast]
    rw [Finset.sum_congr rfl e]
    have e0 : (((T.MP m h).sem (vs.getD 0 O.zero) : T.F m) : L) = T.ev m R := by
      rw [hvs, List.getD_cons_zero, T.sem_MP]
    have e1 : (((T.MP m h).sem (vs.getD 1 O.zero) : T.F m) : L) = (T.ev m a)′ := by
      rw [hvs, List.getD_cons_succ, List.getD_cons_zero, (T.MP m h).sem_deriv, coe_deriv,
        T.sem_MP]
    rw [e0, e1, hcast, hcast]
    ring
  -- the relation `(1, μ, -q)`
  set fc : ℕ → ℚ := fun j ↦ if j = 0 then 1 else if j = 1 then μ else -q (j - 2) with hfc
  have h0c : (List.zipWith (fun c v ↦ algebraMap Cc (T.F m) c * (T.MP m h).sem v)
      (((List.range vs.length).map fc).map (algebraMap ℚ Cc)) vs).sum = 0 := Subtype.ext (by
    rw [List.map_map, T.rel_val m h vs (algebraMap ℚ Cc ∘ fc), ZeroMemClass.coe_zero]
    simp only [Function.comp_apply]
    rw [hsum fc]
    have e : ∀ j ∈ Finset.range m, ((fc (j + 2) : ℚ) : L) * (T.genX j)′ =
        -(((q j : ℚ) : L) * (T.genX j)′) := fun j _ ↦ by
      simp [hfc]
    rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
    simp only [hfc, ↓reduceIte, one_ne_zero, Rat.cast_one, one_mul]
    linear_combination hrel)
  obtain ⟨u0, hu0U, hu00⟩ : ∃ u ∈ mrelQ Rk ks m vs, u.getD 0 0 ≠ 0 := by
    by_contra hall
    push_neg at hall
    obtain ⟨β, hβ⟩ := T.mrelQ_complete m h vs ((List.range vs.length).map fc) (by simp) h0c
    have h1 := hβ 0
    rw [NestTower.getD_range_map _ _ (by rw [hlen]; omega)] at h1
    have hz : ∑ k ∈ Finset.range (mrelQ Rk ks m vs).length,
        β.getD k 0 * ((mrelQ Rk ks m vs).getD k []).getD 0 0 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hall _ (by
          rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hk)]; exact List.getElem_mem _),
          mul_zero]
    rw [hz] at h1
    simp [hfc] at h1
  obtain ⟨u1, hfind⟩ : ∃ u1, (mrelQ Rk ks m vs).find? (fun u ↦ u.getD 0 0 ≠ 0) = some u1 := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨u0, hu0U, by simpa using hu00⟩
  have hu1U : u1 ∈ mrelQ Rk ks m vs := List.mem_of_find?_eq_some hfind
  have hu10 : u1.getD 0 0 ≠ 0 := by simpa using List.find?_some hfind
  have hpld : pldQ Rk ks m R a = some (u1.getD 1 0 / u1.getD 0 0) := by
    simp only [pldQ]
    rw [show (R :: (MO Rk ks m).deriv a :: gensDC Rk ks m) = vs from rfl, hfind]
  rw [hpld]
  -- the relation of `u₁`
  have hs1 := T.mrelQ_sound m h vs u1 hu1U
  have hs1E : ∑ j ∈ Finset.range vs.length,
      algebraMap Cc L (algebraMap ℚ Cc ((fun j ↦ u1.getD j 0) j)) *
      (((T.MP m h).sem (vs.getD j O.zero) : T.F m) : L) = 0 := by
    have e := T.rel_val m h vs (fun j ↦ algebraMap ℚ Cc (u1.getD j 0))
    rw [hs1, ZeroMemClass.coe_zero] at e
    exact e.symm
  rw [hsum] at hs1E
  have hkey := T.no_ratrel_gensD m h hc2 (u1.getD 0 0 * μ - u1.getD 1 0)
    (fun j ↦ u1.getD 0 0 * q j + u1.getD (j + 2) 0) (by
      push_cast
      simp only [add_mul, Finset.sum_add_distrib]
      have e1 : ∑ i ∈ Finset.range m, ((u1.getD 0 0 : ℚ) : L) * ((q i : ℚ) : L) *
          (T.genX i)′ = ((u1.getD 0 0 : ℚ) : L) *
            ∑ i ∈ Finset.range m, ((q i : ℚ) : L) * (T.genX i)′ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [e1, ← hrel]
      linear_combination -hs1E)
  rw [Option.some.injEq, div_eq_iff hu10]
  linear_combination -hkey

/-- The case of one logarithmic derivative: if `Z′ = e′ / e` with `Z, e ∈ F m`, then `e′ / e` is
a rational combination of the derivatives of the generators. -/
theorem logDeriv_rat_of_deriv (m : ℕ) (hM : T.MixHyp m) (Z e : L) (hZ : Z ∈ T.F m)
    (he : e ∈ T.F m) (he0 : e ≠ 0) (hd : Z′ = logDeriv e) :
    ∃ r : ℕ → ℚ, logDeriv e = ∑ j ∈ Finset.range m, ((r j : ℚ) : L) * (T.genX j)′ := by
  have hind : QInd ({()} : Finset Unit) (fun _ ↦ (1 : Cc)) := fun n hn i _ ↦ by
    cases i
    simpa using hn
  obtain ⟨r, hr⟩ := T.mix_structure_rat m hM Z hZ {()} (fun _ ↦ 1) (fun _ ↦ e)
    (fun _ _ ↦ ⟨he, he0⟩) hind (by simp [hd])
  exact ⟨r (), hr () (by simp)⟩

/-- **The exponent of the cancellation case is found by `pldQ`**: under the exponential check of
`certQ`, if `(Z + μ aₘ)′ = R + μ aₘ′` is a logarithmic derivative `e′ / e` (`Z, e ∈ F m`, `μ`
rational, `R` the value of a code with `Z′ = R`), then `pldQ R aₘ = some μ`. -/
theorem pldQ_spec_log (m : ℕ) (hM : T.MixHyp m) {a : LC Rk m}
    (hc2 : ∀ u ∈ mrelQ Rk ks m ((MO Rk ks m).deriv a :: gensDC Rk ks m), u.getD 0 0 = 0)
    (R : LC Rk m) (μ : ℚ) (e : L) (he : e ∈ T.F m) (he0 : e ≠ 0)
    (Z : L) (hZ : Z ∈ T.F m) (hZR : Z′ = T.ev m R)
    (hd : T.ev m R + (μ : L) * (T.ev m a)′ = logDeriv e) :
    pldQ Rk ks m R a = some μ := by
  have hQ : ((μ : L))′ = 0 := by
    rw [← map_ratCast (algebraMap Cc L) μ, deriv_algebraMap, T.hC, map_zero]
  obtain ⟨r, hr⟩ := T.logDeriv_rat_of_deriv m hM (Z + (μ : L) * T.ev m a) e
    (add_mem hZ (mul_mem (by
      rw [← map_ratCast (algebraMap Cc L) μ]; exact (T.F m).algebraMap_mem _) (T.ev_mem m a)))
    he he0 (by
      rw [map_add, Derivation.leibniz, hQ, smul_zero, add_zero, smul_eq_mul, hZR, hd])
  exact T.pldQ_spec m hM.tr hc2 R μ r (by rw [hd, hr])

/-- **The exponent of the cancellation case with logarithms.** The identity met in the degree
bounds of the exponential case is `Z′ = e′ / e + ∑ᵢ κᵢ gᵢ′ / gᵢ` with constants `κᵢ` (`Z`, `e`,
`gᵢ ∈ F m`). Split `κᵢ = ρᵢ + ∑ⱼ σᵢⱼ bⱼ` with `ρᵢ, σᵢⱼ` rational and `1, bⱼ` linearly independent
over `ℚ`. If `R + μ aₘ′ = Z′ - ∑ᵢ (κᵢ - ρᵢ) gᵢ′ / gᵢ` with `μ` rational, then, under the exponential
check of `certQ`, `pldQ R aₘ = some μ`. (Only the rational parts `ρᵢ` enter `R`.) -/
theorem pldQ_spec_logs (m : ℕ) (hM : T.MixHyp m) {a : LC Rk m}
    (hc2 : ∀ u ∈ mrelQ Rk ks m ((MO Rk ks m).deriv a :: gensDC Rk ks m), u.getD 0 0 = 0)
    (R : LC Rk m) (μ : ℚ) (Z e : L) (hZ : Z ∈ T.F m) (he : e ∈ T.F m) (he0 : e ≠ 0)
    {ι J : Type} (s : Finset ι) (S : Finset J) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ T.F m ∧ g i ≠ 0)
    (κ : ι → Cc) (ρ : ι → ℚ) (b : J → Cc) (σ : ι → J → ℚ)
    (hκ : ∀ i ∈ s, κ i = (ρ i : Cc) + ∑ j ∈ S, (σ i j : Cc) * b j)
    (hind : QInd (Finset.insertNone S) (fun o : Option J ↦ o.elim 1 b))
    (hd : Z′ = logDeriv e + ∑ i ∈ s, algebraMap Cc L (κ i) * logDeriv (g i))
    (hR : T.ev m R + (μ : L) * (T.ev m a)′ =
      Z′ - ∑ i ∈ s, algebraMap Cc L (κ i - (ρ i : Cc)) * logDeriv (g i)) :
    pldQ Rk ks m R a = some μ := by
  classical
  obtain ⟨g', hg'n, hg's⟩ : ∃ g' : Option ι → L, g' none = e ∧ ∀ i, g' (some i) = g i :=
    ⟨fun o ↦ o.elim e g, rfl, fun _ ↦ rfl⟩
  obtain ⟨lam, h00, h0s, hs0, hss⟩ : ∃ lam : Option J → Option ι → ℚ, lam none none = 1 ∧
      (∀ i, lam none (some i) = ρ i) ∧ (∀ j, lam (some j) none = 0) ∧
      ∀ j i, lam (some j) (some i) = σ i j :=
    ⟨fun oj oi ↦ oj.elim (oi.elim 1 ρ) (fun j ↦ oi.elim 0 (fun i ↦ σ i j)), rfl, fun _ ↦ rfl,
      fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  have e1 : ∀ i ∈ s, algebraMap Cc L (κ i) * logDeriv (g i) =
      ((ρ i : ℚ) : L) * logDeriv (g i) +
        ∑ j ∈ S, algebraMap Cc L (b j) * (((σ i j : ℚ) : L) * logDeriv (g i)) := fun i hi ↦ by
    rw [hκ i hi, map_add, map_sum, map_ratCast, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_ratCast]; ring
  have hd' : Z′ = ∑ oj ∈ Finset.insertNone S,
      algebraMap Cc L ((fun o : Option J ↦ o.elim 1 b) oj) *
        ∑ oi ∈ Finset.insertNone s, ((lam oj oi : ℚ) : L) * logDeriv (g' oi) := by
    simp only [Finset.sum_insertNone, Option.elim, h00, h0s, hs0, hss, hg'n, hg's, map_one,
      one_mul, Rat.cast_one, Rat.cast_zero, zero_mul, zero_add]
    rw [hd, Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.mul_sum]
    ring
  obtain ⟨r, hr⟩ := T.mix_structure_ratcomb m hM Z hZ (Finset.insertNone s) (Finset.insertNone S)
    g' (by
      intro o ho
      cases o with
      | none => rw [hg'n]; exact ⟨he, he0⟩
      | some i => rw [hg's]; exact hg i (by simpa using ho)) _ hind lam hd'
  have h1 := hr none (by simp)
  simp only [Finset.sum_insertNone, h00, h0s, hg'n, hg's, Rat.cast_one, one_mul] at h1
  refine T.pldQ_spec m hM.tr hc2 R μ (r none) ?_
  rw [hR, hd, ← h1, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, map_ratCast]; ring

/-- The check of `certQ` at level `m`. -/
def certLevelQ (Rk : Type) [Field Rk] [DecidableEq Rk] [CharZero Rk] [CPoly.HasRatRoots Rk]
    [HasNatTest Rk] [HasQRel Rk] (ks : (m : ℕ) → KindC Rk m) (lv : (m : ℕ) → LC Rk m) (m : ℕ) :
    Bool :=
  let O := MO Rk ks m
  match ks m with
  | .prim η => !O.isZero (lv m) &&
      O.isZero (O.add η (O.neg (O.mul (O.deriv (lv m)) (O.inv (lv m))))) &&
      (paramLimC Rk ks lv m [η]).all fun r ↦ r.1.getD 0 0 == 0
  | .exp a => (mrelQ Rk ks m (O.deriv a :: gensDC Rk ks m)).all fun u ↦ u.getD 0 0 == 0

lemma certQ_eq (lv : (m : ℕ) → LC Rk m) (n : ℕ) :
    certQ Rk ks lv n = (List.range n).all (certLevelQ Rk ks lv) := rfl

/-- At a logarithmic level the checks of `certQ` and `certC` are the same. -/
lemma certLevelQ_prim {lv : (m : ℕ) → LC Rk m} {m : ℕ} {η : LC Rk m} (hk : ks m = .prim η) :
    certLevelQ Rk ks lv m = certLevel Rk ks lv m := by
  simp only [certLevelQ, certLevel, hk]

lemma certLevelQ_exp {lv : (m : ℕ) → LC Rk m} {m : ℕ} {a : LC Rk m}
    (hk : ks m = .exp a) (hc : certLevelQ Rk ks lv m = true) :
    ∀ u ∈ mrelQ Rk ks m ((MO Rk ks m).deriv a :: gensDC Rk ks m), u.getD 0 0 = 0 := by
  simp only [certLevelQ, hk] at hc
  intro u hu
  simpa using List.all_eq_true.mp hc u hu

/-- **The level check of `certQ` proves the next level's hypotheses.** -/
theorem mixHyp_succ_certQ (lv : (m : ℕ) → LC Rk m) (m : ℕ) (hM : T.MixHyp m) (hmn : m < T.n)
    (hlim : LimSpec (algebraMap Cc (T.F m)) (T.MP m hM.tr) (paramLimC Rk ks lv m))
    (hc : certLevelQ Rk ks lv m = true) : T.MixHyp (m + 1) := by
  classical
  have h := hM.tr
  have hnd : ∀ η, ks m = .prim η → ∀ y : T.F m, y′ ≠ T.val m η := by
    intro η hk y hy
    have hl0 := certLevel_lim hk ((certLevelQ_prim hk).symm.trans hc)
    obtain ⟨β, hβ, -⟩ := hlim.complete [η] [1] (fun k hk ↦ by
      rcases k with _ | k
      · simp at hk
      · rfl) y (by
        rw [hy]
        simp [sC, T.sem_MP_F])
    have h0 := hβ 0
    rw [Finset.sum_eq_zero fun k hk ↦ ?_] at h0
    · simp at h0
    · rw [hl0 _ (getD_memC _ _ (Finset.mem_range.mp hk)), map_zero, mul_zero]
  have hhom : ∀ a, ks m = .exp a → ∀ j : ℤ, j ≠ 0 → ∀ e : T.F m, e ≠ 0 →
      e′ + (j : T.F m) * (T.val m a)′ * e ≠ 0 := fun a hk ↦
    T.hom_of_certQ m hM (certLevelQ_exp hk hc)
  have htr : Transcendental (T.F m) (T.ts m) := by
    rcases hk : ks m with η | a
    · exact transcendental_primitive (T.val m η) (by rw [T.ht m hmn, hk]; rfl) (hnd η hk)
    · refine transcendental_exponential (T.val m a)′ (T.hts0 m hmn a hk) (by rw [T.ht m hmn, hk]; rfl) ?_
      intro n hn b hb
      by_contra hb0
      refine hhom a hk (-(n : ℤ)) (by omega) b hb0 ?_
      rw [hb]
      push_cast
      ring
  refine ⟨fun i hi ↦ ?_, fun i hi η hk ↦ ?_, fun i hi η hk ↦ ?_, fun i hi a hk ↦ ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h i hi
    · exact htr
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hM.log i hi η hk
    · obtain ⟨hv, hη⟩ := T.certLevel_prim hk h ((certLevelQ_prim hk).symm.trans hc)
      refine ⟨(T.MP i h).sem (lv i), hv, ?_⟩
      rw [← T.sem_MP_F i h, hη]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hM.nd i hi η hk
    · exact hnd η hk
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hM.hom i hi a hk
    · exact hhom a hk

end CertQ

end MTower

end MTK
