import RischTragerBronstein.Mixed.ResAlgPrim
import RischTragerBronstein.Mixed.KumBiquad
import RischTragerBronstein.Elementary.QuadSplit
import RischTragerBronstein.Liouville.SecondPrimitive

/-!
# Two primitives over a hyperelliptic curve: the leading coefficient

`F = C(w, y)`, `y² = p(w)` (`p` squarefree, not constant), and two primitives over `F`: `θ_e`
with `θ_e′ = η_e ∈ C(w)` and `θ_o` with `θ_o′ = η_o ∈ C(w) y`. For an integrand
`R = ∑ c_{ij} θ_b^i θ_t^j` (`{θ_b, θ_t} = {θ_e, θ_o}`, `c_{ij} ∈ F`) with leading coefficient `a`
at `(i₀, j₀) ≠ (0, 0)` (largest `j`, then largest `i`), a Liouville form of `R` forces
`a = d′ + k_b η_b + k_t η_t` with `d ∈ F`, constants `k_b`, `k_t`, and `k_t = 0` when `i₀ > 0`
(`lead_cond`, the coefficient equations of Liouville's theorem at `θ_t`, then at `θ_b`).

Such a relation is refuted by its even or its odd part in `y` (`σ : y ↦ −y`):

* even (`even_cert`): `a₀ − k_e η_e = d₀′`, `d₀ ∈ C(w)`, with `a₀ = P′ + A/L`, `η_e = N/L`, `L`
  squarefree, `A ≠ k N` for every constant `k` (a proper fraction with squarefree denominator is a
  derivative only if it is `0`);
* odd (`odd_cert`): `a₁ p − k_o q = d₁′ p + d₁ p′/2`, `d₁ ∈ C(w)`, where the left side has a
  simple pole along a factor `m` prime to `p`: `d₁′ p + d₁ p′/2` never has a simple pole there
  (`no_simple_pole`: a pole of `d₁` of order `k` gives one of order `k + 1`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni.TPC

/-! ### Simple poles -/

section Pi

variable {Cf K : Type*} [Field Cf] [CharZero Cf] [Differential Cf[X]] [Field K] [CharZero K]
  [Algebra Cf[X] K] [IsFractionRing Cf[X] K] [Differential K] [DifferentialAlgebra Cf[X] K]

local notation "φ" => algebraMap Cf[X] K

lemma isUnitAt_mul {p : Cf[X]} (hp : Prime p) {g h : K} (hg : IsUnitAt K p g)
    (hh : IsUnitAt K p h) : IsUnitAt K p (g * h) := by
  obtain ⟨a, b, ha, hb, h1⟩ := hg
  obtain ⟨c, d, hc, hd, h2⟩ := hh
  refine ⟨a * c, b * d, fun h0 ↦ (hp.dvd_or_dvd h0).elim ha hc,
    fun h0 ↦ (hp.dvd_or_dvd h0).elim hb hd, ?_⟩
  rw [map_mul, map_mul, ← h1, ← h2]
  ring

lemma normal_of_irreducible (hD : ∀ P : Cf[X], P′ = derivative P) {π : Cf[X]}
    (hπ : Irreducible π) : ¬π ∣ π′ := by
  rw [hD]
  intro hdvd
  have hpos : π.natDegree ≠ 0 := hπ.natDegree_pos.ne'
  have hne : derivative π ≠ 0 := fun h0 ↦ hpos (derivative_eq_zero.mp h0)
  exact absurd (natDegree_derivative_lt hpos) (not_lt.mpr (natDegree_le_of_dvd hdvd hne))

/-- **`d′ p + d p′/2` has no simple pole** at a prime `π ∤ p`. -/
theorem no_simple_pole (hD : ∀ P : Cf[X], P′ = derivative P) {π : Cf[X]} (hπ : Irreducible π)
    (Pc : Cf[X]) (hPc : ¬π ∣ Pc) (z : K) (hz1 : z ∉ regularAt K π hπ.prime)
    (hz2 : z * φ π ∈ regularAt K π hπ.prime) (d : K) :
    z ≠ d′ * φ Pc + d * φ (derivative Pc) / 2 := by
  intro heq
  have hp := hπ.prime
  have hnorm := normal_of_irreducible hD hπ
  have h2 : ¬π ∣ ((2 : ℕ) : Cf[X]) := not_dvd_natCast_polynomial hp 2 (by norm_num)
  have hhalf : (2 : K)⁻¹ ∈ regularAt K π hp := by
    refine ⟨1, ((2 : ℕ) : Cf[X]), h2, ?_⟩
    rw [map_natCast, map_one]
    norm_num
  have hpm : φ π ∈ regularAt K π hp := algebraMap_mem_regularAt hp π
  have hPm : φ Pc ∈ regularAt K π hp := algebraMap_mem_regularAt hp Pc
  have hP'm : φ (derivative Pc) ∈ regularAt K π hp := algebraMap_mem_regularAt hp _
  by_cases hd : d ∈ regularAt K π hp
  · apply hz1
    rw [heq, div_eq_mul_inv]
    exact add_mem (mul_mem (deriv_mem_regularAt hp hd) hPm) (mul_mem (mul_mem hd hP'm) hhalf)
  · have hd0 : d ≠ 0 := fun h0 ↦ hd (h0 ▸ zero_mem _)
    obtain ⟨n, u, hu, hdu⟩ := exists_zpow_mul_isUnitAt hp hd0
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact hd (by rw [hdu, zpow_natCast]; exact mul_mem (pow_mem hpm m) (hu.mem_regularAt hp))
    obtain ⟨k, hk1, rfl⟩ : ∃ k : ℕ, k ≠ 0 ∧ n = -(k : ℤ) := ⟨n.natAbs, by omega, by omega⟩
    have hp0 : φ π ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective Cf[X] K)]; exact hp.ne_zero
    have hdk : d = u / φ π ^ k := by rw [hdu, zpow_neg, zpow_natCast]; field_simp
    have hunit := isUnitAt_deriv_pole hp hnorm hu k (not_dvd_natCast_polynomial hp k hk1)
    rw [← hdk] at hunit
    have hPu : IsUnitAt K π (φ Pc) := ⟨Pc, 1, hPc, hp.not_dvd_one, by simp⟩
    have hX := isUnitAt_mul hp hunit hPu
    have hud : u = d * φ π ^ k := by rw [hdk]; field_simp
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine hX.ne_mul hp (f := (z * φ π) * φ π ^ j - u * φ (derivative Pc) * (2 : K)⁻¹)
      (sub_mem (mul_mem hz2 (pow_mem hpm j)) (mul_mem (mul_mem (hu.mem_regularAt hp) hP'm) hhalf))
      ?_
    rw [heq, hud]
    ring

/-- A fraction `N/(m M₁)` with `m` squarefree, prime to `M₁` and to `N`, minus a fraction regular
along `π ∣ m`, has a simple pole at `π`. -/
lemma simple_pole_data {π m M1 N qn qd : Cf[X]} (hπ : Irreducible π) (hπm : π ∣ m)
    (hmsq : Squarefree m) (hcop1 : IsCoprime m M1) (hcop2 : IsCoprime m N) (hcop4 : IsCoprime m qd)
    (hM1 : M1 ≠ 0) (hqd : qd ≠ 0) (κ : Cf) :
    φ N / φ (m * M1) - φ (C κ) * (φ qn / φ qd) ∉ regularAt K π hπ.prime ∧
      (φ N / φ (m * M1) - φ (C κ) * (φ qn / φ qd)) * φ π ∈ regularAt K π hπ.prime := by
  have hp := hπ.prime
  have hinj : Function.Injective φ := IsFractionRing.injective Cf[X] K
  have hm0 : m ≠ 0 := hmsq.ne_zero
  obtain ⟨m2, rfl⟩ := hπm
  have hπm2 : ¬π ∣ m2 := fun ⟨q, hq⟩ ↦ hp.not_isUnit (hmsq π ⟨q, by rw [hq]; ring⟩)
  have hndvd : ∀ {X : Cf[X]}, IsCoprime (π * m2) X → ¬π ∣ X := fun hc hdx ↦
    hp.not_isUnit (hc.isUnit_of_dvd' (dvd_mul_right π m2) hdx)
  have hπM1 := hndvd hcop1
  have hπN := hndvd hcop2
  have hπqd := hndvd hcop4
  have hφπ : φ π ≠ 0 := (map_ne_zero_iff _ hinj).mpr hp.ne_zero
  have hφm2 : φ m2 ≠ 0 := (map_ne_zero_iff _ hinj).mpr (right_ne_zero_of_mul hm0)
  have hφM1 : φ M1 ≠ 0 := (map_ne_zero_iff _ hinj).mpr hM1
  have hφqd : φ qd ≠ 0 := (map_ne_zero_iff _ hinj).mpr hqd
  have hreg2 : φ (C κ) * (φ qn / φ qd) ∈ regularAt K π hp :=
    ⟨C κ * qn, qd, hπqd, by rw [map_mul]; field_simp⟩
  have hreg2' : φ (C κ) * (φ qn / φ qd) * φ π ∈ regularAt K π hp :=
    mul_mem hreg2 (algebraMap_mem_regularAt hp π)
  have hreg1 : φ N / φ (π * m2 * M1) * φ π ∈ regularAt K π hp := by
    refine ⟨N, m2 * M1, fun h ↦ (hp.dvd_or_dvd h).elim hπm2 hπM1, ?_⟩
    rw [map_mul, map_mul, map_mul]
    field_simp
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have h1 : φ N / φ (π * m2 * M1) ∈ regularAt K π hp := by
      have := add_mem hz hreg2
      rwa [sub_add_cancel] at this
    obtain ⟨a, b, hb, hab⟩ := h1
    have h3 : φ (N * b) = φ (a * (π * m2 * M1)) := by
      have hden : φ (π * m2 * M1) ≠ 0 := by
        rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hφπ hφm2) hφM1
      rw [map_mul, map_mul, ← hab]
      field_simp
    have h4 := hinj h3
    have h5 : π ∣ N * b := ⟨a * m2 * M1, by rw [h4]; ring⟩
    exact (hp.dvd_or_dvd h5).elim hπN hb
  · rw [sub_mul]
    exact sub_mem hreg1 hreg2'

end Pi

/-! ### The certificates in `C(w)` -/

section Cert

variable {Cf L : Type*} [Field Cf] [CharZero Cf] [Field L] [CharZero L] [Algebra Cf L]
  [Differential Cf] [Differential L] [DifferentialAlgebra Cf L]

/-- **The odd certificate**: `N/(m M₁) − κ qn/qd ≠ d′ p + d p′/2` for `d ∈ C(w)`. -/
theorem odd_cert (hC : ∀ c : Cf, c′ = 0) (w : L) (hw : w′ = 1) (p N m M1 qn qd : Cf[X])
    (hm : 0 < m.natDegree) (hmsq : Squarefree m) (hc1 : IsCoprime m M1) (hc2 : IsCoprime m N)
    (hc3 : IsCoprime m p) (hc4 : IsCoprime m qd) (hM1 : M1 ≠ 0) (hqd : qd ≠ 0) (κ : Cf) (d : L)
    (hd : d ∈ Cf⟮w⟯) :
    aeval w N / aeval w (m * M1) - algebraMap Cf L κ * (aeval w qn / aeval w qd) ≠
      d′ * aeval w p + d * aeval w (derivative p) / 2 := by
  classical
  intro heq
  have htr : Transcendental Cf w := transcendental_of_deriv_ne_zero hC (by rw [hw]; exact one_ne_zero)
  have hw1 : w′ = aeval w (1 : Cf[X]) := by rw [hw, map_one]
  let _ := algebraAdjoinSimple (F := Cf) w
  let _ : Differential Cf[X] := polynomialOfDeriv 1
  let _ : Differential Cf⟮w⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple w 1 hw1)
  have hFR : IsFractionRing Cf[X] Cf⟮w⟯ := isFractionRing_adjoin_simple w htr
  have hDA : DifferentialAlgebra Cf[X] Cf⟮w⟯ := differentialAlgebra_adjoin_simple w 1 hw1
  have hD : ∀ P : Cf[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hC P
  have hchar : CharZero Cf⟮w⟯ := charZero_of_injective_algebraMap (algebraMap Cf Cf⟮w⟯).injective
  have hm0 : m ≠ 0 := hmsq.ne_zero
  have hmu : ¬IsUnit m := fun hu ↦ by
    rw [Polynomial.isUnit_iff] at hu
    obtain ⟨r, -, rfl⟩ := hu
    simp at hm
  obtain ⟨π, hπ, hπm⟩ := WfDvdMonoid.exists_irreducible_factor hmu hm0
  have hπp : ¬π ∣ p := fun hdx ↦ hπ.not_isUnit (hc3.isUnit_of_dvd' hπm hdx)
  obtain ⟨hz1, hz2⟩ := simple_pole_data (K := Cf⟮w⟯) (qn := qn) hπ hπm hmsq hc1 hc2 hc4 hM1 hqd κ
  refine no_simple_pole (K := Cf⟮w⟯) hD hπ p hπp _ hz1 hz2 ⟨d, hd⟩ (Subtype.ext ?_)
  have e1 : ∀ P : Cf[X], ((algebraMap Cf[X] Cf⟮w⟯ P : Cf⟮w⟯) : L) = aeval w P :=
    fun P ↦ algebraMap_adjoinSimple w P
  simp only [AddSubgroupClass.coe_sub, IntermediateField.coe_mul, IntermediateField.coe_div,
    IntermediateField.coe_add, e1]
  rw [aeval_C, heq]
  push_cast
  rfl

/-- **The even certificate**: `P′ + A/L ≠ d′ + k N/L` for `d ∈ C(w)`, when `A ≠ k N`. -/
theorem even_cert (hC : ∀ c : Cf, c′ = 0) (w : L) (hw : w′ = 1) (Q A Lq N : Cf[X])
    (hL : Squarefree Lq) (hA : A.degree < Lq.degree) (hN : N.degree < Lq.degree) (k : Cf)
    (hind : A ≠ C k * N) (d : L) (hd : d ∈ Cf⟮w⟯) :
    aeval w (derivative Q) + aeval w A / aeval w Lq ≠
      d′ + algebraMap Cf L k * (aeval w N / aeval w Lq) := by
  classical
  intro heq
  have htr : Transcendental Cf w := transcendental_of_deriv_ne_zero hC (by rw [hw]; exact one_ne_zero)
  have hw1 : w′ = aeval w (1 : Cf[X]) := by rw [hw, map_one]
  let _ := algebraAdjoinSimple (F := Cf) w
  let _ : Differential Cf[X] := polynomialOfDeriv 1
  let _ : Differential Cf⟮w⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple w 1 hw1)
  have hFR : IsFractionRing Cf[X] Cf⟮w⟯ := isFractionRing_adjoin_simple w htr
  have hDA : DifferentialAlgebra Cf[X] Cf⟮w⟯ := differentialAlgebra_adjoin_simple w 1 hw1
  have hD : ∀ P : Cf[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial hC P
  have hchar : CharZero Cf⟮w⟯ := charZero_of_injective_algebraMap (algebraMap Cf Cf⟮w⟯).injective
  have e1 : ∀ P : Cf[X], ((algebraMap Cf[X] Cf⟮w⟯ P : Cf⟮w⟯) : L) = aeval w P :=
    fun P ↦ algebraMap_adjoinSimple w P
  have hdeg : (A - C k * N).degree < Lq.degree := by
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hA (lt_of_le_of_lt (degree_mul_le _ _) ?_))
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [map_zero, degree_zero, WithBot.bot_add]
      exact WithBot.bot_lt_iff_ne_bot.mpr (fun h ↦ by
        rw [degree_eq_bot] at h; exact hL.ne_zero h)
    · rw [degree_C hk, zero_add]; exact hN
  refine hind (sub_eq_zero.mp (eq_zero_of_deriv_eq_proper_fraction (K := Cf⟮w⟯) hD (A - C k * N) Lq
    hL hdeg (⟨d, hd⟩ - algebraMap Cf[X] Cf⟮w⟯ Q) (Subtype.ext ?_)))
  have hDQ : ((algebraMap Cf[X] Cf⟮w⟯ Q)′ : Cf⟮w⟯) = algebraMap Cf[X] Cf⟮w⟯ (derivative Q) := by
    rw [deriv_algebraMap, hD]
  simp only [Derivation.map_sub, AddSubgroupClass.coe_sub, IntermediateField.coe_div, e1]
  rw [hDQ, e1, map_sub, map_mul, aeval_C]
  change d′ - aeval w (derivative Q) = (aeval w A - algebraMap Cf L k * aeval w N) / aeval w Lq
  have hLne : aeval w Lq ≠ 0 := by
    intro h0
    exact hL.ne_zero (transcendental_iff_injective.mp htr (by rw [h0, map_zero]))
  rw [sub_div]
  linear_combination -heq

end Cert

/-! ### The leading coefficient of a polynomial in two primitives -/

section Lead

variable {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  [Differential F] [Differential K] [DifferentialAlgebra F K]

lemma natCast_deriv (n : ℕ) : ((n : F))′ = 0 := by
  have h1 := Derivation.map_natCast (Differential.deriv : Derivation ℤ F F) n
  simpa using h1

/-- The part of degree `j₀` in `t`, as a polynomial in `b`. -/
noncomputable def partJ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (j0 : ℕ) : F[X] :=
  ∑ k ∈ S, if k.2 = j0 then C (c k) * X ^ k.1 else 0

lemma partJ_coeff (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (i0 j0 : ℕ) (hS : (i0, j0) ∈ S) :
    (partJ S c j0).coeff i0 = c (i0, j0) := by
  classical
  simp only [partJ, finsetSum_coeff]
  rw [Finset.sum_eq_single (i0, j0)]
  · simp
  · intro k _ hk
    split_ifs with h1
    · rw [coeff_C_mul_X_pow]
      rw [if_neg]
      intro h2
      exact hk (Prod.ext h2.symm h1)
    · rfl
  · intro h; exact absurd hS h

lemma partJ_natDegree (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (i0 j0 : ℕ)
    (hlead : ∀ k ∈ S, k.2 < j0 ∨ (k.2 = j0 ∧ k.1 ≤ i0)) : (partJ S c j0).natDegree ≤ i0 := by
  classical
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  split_ifs with h1
  · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    rcases hlead k hk with h | h
    · omega
    · exact h.2
  · simp

lemma partJ_aeval (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (j0 : ℕ) (b : K) :
    aeval b (partJ S c j0) =
      ∑ k ∈ S, if k.2 = j0 then algebraMap F K (c k) * b ^ k.1 else 0 := by
  simp only [partJ, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- **The leading coefficient** of a polynomial in two primitives with a Liouville form over
`F(b)(t)`: `a = d′ + k_b η_b + k_t η_t`, `k_t = 0` when the degree in `b` is positive. -/
theorem lead_cond (hcK : ∀ z : K, z′ = 0 → z ∈ Set.range (algebraMap F K))
    (b t : K) (ηb ηt : F) (hb : b′ = algebraMap F K ηb) (ht : t′ = algebraMap F K ηt)
    (htrb : Transcendental F b) (htrt : Transcendental F⟮b⟯ t)
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (i0 j0 : ℕ) (hS : (i0, j0) ∈ S)
    (hlead : ∀ k ∈ S, k.2 < j0 ∨ (k.2 = j0 ∧ k.1 ≤ i0)) (h00 : (i0, j0) ≠ (0, 0))
    {ι : Type*} (s : Finset ι) (cc : ι → K) (u : ι → K) (v : K)
    (hd : ∀ i ∈ s, (cc i)′ = 0 ∧ u i ∈ (F⟮b⟯)⟮t⟯ ∧ u i ≠ 0) (hv : v ∈ (F⟮b⟯)⟮t⟯)
    (heq : ∑ k ∈ S, algebraMap F K (c k) * b ^ k.1 * t ^ k.2 =
      ∑ i ∈ s, cc i * logDeriv (u i) + v′) :
    ∃ d k1 k2 : F, k1′ = 0 ∧ k2′ = 0 ∧ (0 < i0 → k2 = 0) ∧
      c (i0, j0) = d′ + k1 * ηb + k2 * ηt := by
  classical
  have hinjF : Function.Injective (algebraMap F K) := (algebraMap F K).injective
  have hcF : ∀ z : K, z′ = 0 → ∃ f : F, f′ = 0 ∧ algebraMap F K f = z := fun z hz ↦ by
    obtain ⟨f, rfl⟩ := hcK z hz
    refine ⟨f, hinjF ?_, rfl⟩
    rw [← deriv_algebraMap, hz, map_zero]
  -- `F(b)`
  have hw1 : b′ = aeval b (C ηb : F[X]) := by rw [aeval_C, hb]
  let _ := algebraAdjoinSimple (F := F) b
  let _ : Differential F[X] := polynomialOfDeriv (C ηb)
  let _ : Differential F⟮b⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple b (C ηb) hw1)
  have hDA2E : DifferentialAlgebra F⟮b⟯ K :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple b (C ηb) hw1)
  have hchar2 : CharZero F⟮b⟯ :=
    charZero_of_injective_algebraMap (algebraMap F F⟮b⟯).injective
  have hconst1 : ∀ z ∈ F⟮b⟯, z′ = 0 → z ∈ Set.range (algebraMap F K) := fun z _ hz ↦ hcK z hz
  have hconst2 : ∀ z ∈ (F⟮b⟯)⟮t⟯, z′ = 0 → z ∈ Set.range (algebraMap F⟮b⟯ K) := fun z _ hz ↦ by
    obtain ⟨f, rfl⟩ := hcK z hz
    exact ⟨algebraMap F F⟮b⟯ f, rfl⟩
  set ηt2 : F⟮b⟯ := algebraMap F F⟮b⟯ ηt with hηt2
  have ht2 : t′ = algebraMap F⟮b⟯ K ηt2 := ht
  have hbF : b ∈ F⟮b⟯ := mem_adjoin_simple_self F b
  set bb : F⟮b⟯ := ⟨b, hbF⟩ with hbb
  -- the constants of the Liouville form, from `F`
  have hex : ∀ i, ∃ f : F, i ∈ s → algebraMap F K f = cc i := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨f, -, hf⟩ := hcF (cc i) (hd i hi).1
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose cf hcf using hex
  have hlogc : ∀ z : F⟮b⟯, ((logDeriv z : F⟮b⟯) : K) = logDeriv (z : K) := fun z ↦ by
    simp only [logDeriv, IntermediateField.coe_div]
    rfl
  have hA := partJ_coeff S c i0 j0 hS
  have hAdeg := partJ_natDegree S c i0 j0 hlead
  rcases Nat.eq_zero_or_pos j0 with hj0 | hj0
  · -- no `t`: `R ∈ F(b)`
    subst hj0
    have hi0 : 0 < i0 := by
      rcases Nat.eq_zero_or_pos i0 with h | h
      · exact absurd (by rw [h]) h00
      · exact h
    have hS0 : ∀ k ∈ S, k.2 = 0 := fun k hk ↦ by
      rcases hlead k hk with h | h
      · omega
      · exact h.1
    set α : F⟮b⟯ := algebraMap F[X] F⟮b⟯ (partJ S c 0) with hα
    have hαK : (α : K) = ∑ k ∈ S, algebraMap F K (c k) * b ^ k.1 * t ^ k.2 := by
      rw [hα, algebraMap_adjoinSimple, partJ_aeval]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [if_pos (hS0 k hk), hS0 k hk, pow_zero, mul_one]
    obtain ⟨e, c0, d, he, hc0, hrel⟩ := liouville_step_primitive (F := F⟮b⟯) t htrt ηt2 ht2
      hconst2 s (fun i ↦ algebraMap F F⟮b⟯ (cf i)) u (fun i hi ↦ ⟨(hd i hi).2.1, (hd i hi).2.2⟩)
      v hv α (by
        change (α : K) = _
        rw [hαK, heq]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← hcf i hi]
        rfl)
    have hc0K : ((c0 : F⟮b⟯) : K)′ = 0 := congrArg Subtype.val hc0
    obtain ⟨f0, hf0, hf0K⟩ := hcF _ hc0K
    have hrelK := congrArg (fun z : F⟮b⟯ ↦ (z : K)) hrel
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul,
      AddSubmonoidClass.coe_finsetSum] at hrelK
    obtain ⟨q, hqe, hqd⟩ := coeffs_step_primitive (F := F) b htrb ηb hb hconst1 s cf
      (fun i ↦ (e i : K)) (fun i hi ↦ ⟨(e i).2, fun h0 ↦ he i hi (Subtype.ext h0)⟩) (d : K) d.2
      (partJ S c 0 - C (f0 * ηt)) (by
        rw [map_sub, aeval_C, ← algebraMap_adjoinSimple (F := F) b, ← hα, hrelK]
        have h1 : ((ηt2 : F⟮b⟯) : K) = algebraMap F K ηt := rfl
        rw [h1, ← hf0K, ← map_mul]
        have h2 : ∀ i ∈ s, ((algebraMap F F⟮b⟯ (cf i) : F⟮b⟯) : K) * ((logDeriv (e i) : F⟮b⟯) : K) =
            algebraMap F K (cf i) * logDeriv ((e i : K)) := fun i _ ↦ by
          rw [hlogc]
          rfl
        rw [Finset.sum_congr rfl h2]
        have h3 : ((d′ : F⟮b⟯) : K) = (d : K)′ := rfl
        rw [h3]
        ring)
    have hdeg' : (partJ S c 0 - C (f0 * ηt)).natDegree ≤ i0 :=
      (natDegree_sub_le _ _).trans (max_le hAdeg (by rw [natDegree_C]; exact Nat.zero_le _))
    have hcoef : (partJ S c 0 - C (f0 * ηt)).coeff i0 = c (i0, 0) := by
      rw [coeff_sub, coeff_C, if_neg (by omega), sub_zero, hA]
    have h1 := hqe i0 hi0
    rw [hcoef] at h1
    have h2 := hqd i0 hdeg'
    refine ⟨q i0, ((i0 + 1 : ℕ) : F) * q (i0 + 1), 0, ?_, by simp, fun _ ↦ rfl, ?_⟩
    · rw [Derivation.leibniz, h2, natCast_deriv]
      simp
    · rw [← h1]
      ring
  · -- the coefficient of `t ^ j₀`
    set Rt : (F⟮b⟯)[X] := ∑ k ∈ S, C (algebraMap F F⟮b⟯ (c k) * bb ^ k.1) * X ^ k.2 with hRt
    have hRtv : aeval t Rt = ∑ k ∈ S, algebraMap F K (c k) * b ^ k.1 * t ^ k.2 := by
      simp only [hRt, map_sum, map_mul, map_pow, aeval_C, aeval_X]
      rfl
    obtain ⟨p, hpe, hpd⟩ := coeffs_step_primitive (F := F⟮b⟯) t htrt ηt2 ht2 hconst2 s
      (fun i ↦ algebraMap F F⟮b⟯ (cf i)) u (fun i hi ↦ ⟨(hd i hi).2.1, (hd i hi).2.2⟩) v hv Rt (by
        rw [hRtv, heq]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← hcf i hi]
        rfl)
    have hRdeg : Rt.natDegree ≤ j0 := by
      refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      refine (natDegree_C_mul_X_pow_le _ _).trans ?_
      rcases hlead k hk with h | h
      · omega
      · exact h.1.le
    have hRc : ((Rt.coeff j0 : F⟮b⟯) : K) = aeval b (partJ S c j0) := by
      rw [partJ_aeval, hRt, finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_C_mul_X_pow]
      by_cases hk : k.2 = j0
      · rw [if_pos hk.symm, if_pos hk]
        rfl
      · rw [if_neg (Ne.symm hk), if_neg hk]
        rfl
    have hκ := hpd j0 hRdeg
    have hκK : ((p (j0 + 1) : F⟮b⟯) : K)′ = 0 := congrArg Subtype.val hκ
    obtain ⟨f0, hf0, hf0K⟩ := hcF _ hκK
    have h1 := hpe j0 hj0
    have h1K := congrArg (fun z : F⟮b⟯ ↦ (z : K)) h1
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul] at h1K
    rw [hRc] at h1K
    have hzK : ((p j0 : F⟮b⟯) : K)′ =
        algebraMap F K (c (i0, j0)) - algebraMap F K (((j0 + 1 : ℕ) : F) * ηt * f0) +
          (aeval b (partJ S c j0) - algebraMap F K (c (i0, j0))) := by
      have e1 : ((ηt2 : F⟮b⟯) : K) = algebraMap F K ηt := rfl
      have e2 : ((((j0 + 1 : ℕ) : F⟮b⟯)) : K) = algebraMap F K ((j0 + 1 : ℕ) : F) := by simp
      rw [e1, e2, ← hf0K] at h1K
      have e3 : ((p j0)′ : K) = ((p j0 : F⟮b⟯) : K)′ := rfl
      rw [map_mul, map_mul]
      linear_combination h1K
    rcases Nat.eq_zero_or_pos i0 with hi0 | hi0
    · -- degree `0` in `b`
      subst hi0
      have hAc : partJ S c j0 = C (c (0, j0)) := by
        rw [eq_C_of_natDegree_le_zero hAdeg, hA]
      have hz : algebraMap F K (c (0, j0) - ((j0 + 1 : ℕ) : F) * ηt * f0) =
          ∑ i ∈ (∅ : Finset ι), algebraMap F K 0 * logDeriv (1 : K) + ((p j0 : F⟮b⟯) : K)′ := by
        rw [hzK, hAc, aeval_C]
        simp only [Finset.sum_empty, zero_add, map_sub]
        ring
      obtain ⟨_e, c0, d, -, hc0, hrel⟩ := liouville_step_primitive (F := F) b htrb ηb hb hconst1
        (∅ : Finset ι) (fun _ ↦ 0) (fun _ ↦ 1) (by simp) _ (p j0).2 _ hz
      refine ⟨d, c0, ((j0 + 1 : ℕ) : F) * f0, hc0, ?_, fun h ↦ absurd h (lt_irrefl 0), ?_⟩
      · rw [Derivation.leibniz, hf0, natCast_deriv]
        simp
      · rw [Finset.sum_empty, zero_add] at hrel
        linear_combination hrel
    · -- positive degree in `b`
      set A' := partJ S c j0 - C (((j0 + 1 : ℕ) : F) * ηt * f0) with hA'
      obtain ⟨q, hqe, hqd⟩ := coeffs_step_primitive (F := F) b htrb ηb hb hconst1
        (∅ : Finset ι) (fun _ ↦ 0) (fun _ ↦ 1) (by simp) _ (p j0).2 A' (by
          rw [hA', map_sub, aeval_C, hzK]
          simp only [Finset.sum_empty, zero_add]
          ring)
      have hdeg' : A'.natDegree ≤ i0 :=
        (natDegree_sub_le _ _).trans (max_le hAdeg (by rw [natDegree_C]; exact Nat.zero_le _))
      have hcoef : A'.coeff i0 = c (i0, j0) := by
        rw [hA', coeff_sub, coeff_C, if_neg (by omega), sub_zero, hA]
      have h2 := hqe i0 hi0
      rw [hcoef] at h2
      have h3 := hqd i0 hdeg'
      refine ⟨q i0, ((i0 + 1 : ℕ) : F) * q (i0 + 1), 0, ?_, by simp, fun _ ↦ rfl, ?_⟩
      · rw [Derivation.leibniz, h3, natCast_deriv]
        simp
      · rw [← h2]
        ring

end Lead

/-! ### Even and odd parts in `C(w, y)` -/

section Split

open Curves Curves.MT Curves.MT.Front CPoly Sup Biquad

universe u

variable {Fc : BPoly ℚ} {ks : (m : ℕ) → KindC m} {Cc L : Type u} [Field Cc] [Field L]
  [Algebra Cc L] [Differential Cc] [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc]
  [CharZero L]

/-- **The even and the odd part of `a₀ + a₁ y = d′ + k_e η_e + k_o q_o / y`**, `d ∈ C(w, y)`,
`a₀`, `a₁`, `η_e`, `q_o ∈ C(w)`. -/
lemma split_rel (T : MTower Fc ks Cc L) (p : CPoly ℚ) (hsqc : squarefreeCheck p = true)
    (hlen : 1 < (trim p).length) (hy : T.S.y ^ 2 = aeval T.S.x (toPoly p))
    (a0 a1 ηe qo : L) (ha0 : a0 ∈ Cc⟮T.S.x⟯) (ha1 : a1 ∈ Cc⟮T.S.x⟯) (hηe : ηe ∈ Cc⟮T.S.x⟯)
    (hqo : qo ∈ Cc⟮T.S.x⟯) (ke ko : Cc) (d : L) (hd : d ∈ T.F 0)
    (h : a0 + a1 * T.S.y = d′ + algebraMap Cc L ke * ηe + algebraMap Cc L ko * (qo / T.S.y)) :
    ∃ d0 d1 : L, d0 ∈ Cc⟮T.S.x⟯ ∧ d1 ∈ Cc⟮T.S.x⟯ ∧ a0 = d0′ + algebraMap Cc L ke * ηe ∧
      a1 * aeval T.S.x (toPoly p) = d1′ * aeval T.S.x (toPoly p) +
        d1 * aeval T.S.x (derivative (toPoly p)) / 2 + algebraMap Cc L ko * qo := by
  classical
  set x := T.S.x with hxdef
  set y := T.S.y with hydef
  have hx1 : x′ = aeval x (1 : Cc[X]) := by rw [T.hx, map_one]
  let _ : Differential Cc⟮x⟯ := differentialOfDerivClosed (derivClosed_adjoin_simple x 1 hx1)
  have hDA : DifferentialAlgebra Cc⟮x⟯ L :=
    differentialAlgebra_of_derivClosed (derivClosed_adjoin_simple x 1 hx1)
  have hchar : CharZero Cc⟮x⟯ :=
    charZero_of_injective_algebraMap (algebraMap Cc Cc⟮x⟯).injective
  have hxm : x ∈ Cc⟮x⟯ := mem_adjoin_simple_self Cc x
  have hPm : aeval x (toPoly p) ∈ Cc⟮x⟯ := P_mem (Kc := Cc) Cc⟮x⟯ x hxm p
  have hP'm : aeval x (derivative (toPoly p)) ∈ Cc⟮x⟯ := by
    have h1 : aeval x (derivative (toPoly p)) = aeval x ((derivative (toPoly p)).map
        (algebraMap ℚ Cc)) := by rw [aeval_map_algebraMap]
    rw [h1]
    exact Algebra.adjoin_le (S := (Cc⟮x⟯).toSubalgebra) (Set.singleton_subset_iff.mpr hxm)
      (Polynomial.aeval_mem_adjoin_singleton Cc x)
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
  have hyd := quad_deriv_y y hy' hny
  have hPf' : ((Pf′ : Cc⟮x⟯) : L) = aeval x (derivative (toPoly p)) := by
    change (aeval x (toPoly p))′ = _
    exact deriv_aeval_rat x T.hx _
  have hP0 : aeval x (toPoly p) ≠ 0 := by
    intro h0
    have hy0 : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [hy, h0])
    exact hny ⟨0, by rw [map_zero, hy0]⟩
  set ηf : Cc⟮x⟯ := ⟨ηe, hηe⟩
  set qf : Cc⟮x⟯ := ⟨qo, hqo⟩
  set P'f : Cc⟮x⟯ := ⟨aeval x (derivative (toPoly p)), hP'm⟩
  -- the two decompositions
  have key : algebraMap Cc⟮x⟯ L (⟨a0, ha0⟩ : Cc⟮x⟯) + algebraMap Cc⟮x⟯ L (⟨a1, ha1⟩ : Cc⟮x⟯) * y =
      algebraMap Cc⟮x⟯ L (u′ + algebraMap Cc Cc⟮x⟯ ke * ηf) +
        algebraMap Cc⟮x⟯ L (v′ + v * (P'f / (2 * Pf)) + algebraMap Cc Cc⟮x⟯ ko * (qf / Pf)) * y := by
    change a0 + a1 * y = _
    have hy0 : y ≠ 0 := fun h0 ↦ hny ⟨0, by rw [map_zero, h0]⟩
    have hq : algebraMap Cc L ko * (qo / y) =
        algebraMap Cc L ko * (qo / aeval x (toPoly p)) * y := by
      rw [← hy]
      field_simp
    rw [h, hq, huv, Derivation.map_add, Derivation.leibniz, hyd, deriv_algebraMap,
      deriv_algebraMap]
    simp only [smul_eq_mul, map_add, map_mul, map_div₀]
    have e1 : algebraMap Cc⟮x⟯ L P'f = aeval x (derivative (toPoly p)) := rfl
    have e2 : algebraMap Cc⟮x⟯ L Pf = aeval x (toPoly p) := rfl
    have e3 : algebraMap Cc⟮x⟯ L (Pf′) = aeval x (derivative (toPoly p)) := hPf'
    have e4 : algebraMap Cc⟮x⟯ L qf = qo := rfl
    have e5 : algebraMap Cc⟮x⟯ L ηf = ηe := rfl
    have e6 : ∀ c : Cc, algebraMap Cc⟮x⟯ L (algebraMap Cc Cc⟮x⟯ c) = algebraMap Cc L c :=
      fun c ↦ rfl
    have e7 : algebraMap Cc⟮x⟯ L 2 = 2 := map_ofNat _ 2
    rw [e1, e2, e3, e4, e5, e6, e6, e7]
    ring
  obtain ⟨h0, h1⟩ := quad_unique y hny key
  refine ⟨(u : L), (v : L), u.2, v.2, ?_, ?_⟩
  · have := congrArg (fun z : Cc⟮x⟯ ↦ (z : L)) h0
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul] at this
    exact this
  · have := congrArg (fun z : Cc⟮x⟯ ↦ (z : L)) h1
    have e7 : (((2 : Cc⟮x⟯)) : L) = 2 := map_ofNat (algebraMap Cc⟮x⟯ L) 2
    have e8 : ((Pf : Cc⟮x⟯) : L) = aeval x (toPoly p) := rfl
    have e9 : ((P'f : Cc⟮x⟯) : L) = aeval x (derivative (toPoly p)) := rfl
    have e10 : ((qf : Cc⟮x⟯) : L) = qo := rfl
    have e11 : (((algebraMap Cc Cc⟮x⟯ ko : Cc⟮x⟯)) : L) = algebraMap Cc L ko := rfl
    have e12 : ((v′ : Cc⟮x⟯) : L) = (v : L)′ := rfl
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_div,
      e7, e8, e9, e10, e11, e12] at this
    rw [this]
    field_simp

end Split

/-! ### The theorem -/

section MainThm

open Curves Curves.MT Curves.MT.Front CPoly Sup Biquad

universe u

lemma map_sq {Cc : Type*} [Field Cc] [CharZero Cc] {q : ℚ[X]} (h : Squarefree q) :
    Squarefree (q.map (algebraMap ℚ Cc)) :=
  ((PerfectField.separable_iff_squarefree.mpr h).map (f := algebraMap ℚ Cc)).squarefree

lemma map_cop {Cc : Type*} [Field Cc] [CharZero Cc] {a b : ℚ[X]} (h : IsCoprime a b) :
    IsCoprime (a.map (algebraMap ℚ Cc)) (b.map (algebraMap ℚ Cc)) :=
  h.map (mapRingHom (algebraMap ℚ Cc))

set_option maxHeartbeats 1600000 in
/-- **Two primitives over the curve `y² = p(w)`: not elementary by the leading coefficient.**
`θ_e′ = r_e/s_e ∈ ℚ(w)` (proper, `s_e` squarefree), `θ_o′ = c q_n/(m_q M_q) / y` with a simple
pole along `m_q`, prime to `p`; the integrand `∑ (c₀ + c₁ y) θ_b^i θ_t^j` (`θ_b = θ_e` iff `eb`)
with leading coefficient `c₀ + c₁ y` at `(i₀, j₀) ≠ (0, 0)` refuted by its even part (`P′ + A/L`,
`η_e = N/L`, `A` not a multiple of `N` when `k_e` may be nonzero) or by its odd part (a simple
pole along `m`, prime to `p`, and to the denominator of `η_o` when `k_o` may be nonzero). -/
theorem tp_not_elem {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (w y θe θo : E) (hw : w′ = 1) (p : CPoly ℚ)
    (hsqc : squarefreeCheck p = true) (hlen : 1 < (trim p).length)
    (hy : y ^ 2 = aeval w (toPoly p))
    (re se : ℚ[X]) (hθe : θe′ = aeval w re / aeval w se) (hse : Squarefree se)
    (hdeg : re.degree < se.degree) (hre : re ≠ 0)
    (qn mq Mq : ℚ[X]) (cq : ℚ) (hcq : cq ≠ 0)
    (hθo : θo′ = (cq : E) * (aeval w qn / aeval w (mq * Mq)) / y)
    (hmq : 0 < mq.natDegree) (hmqsq : Squarefree mq) (hq1 : IsCoprime mq Mq)
    (hq2 : IsCoprime mq qn) (hq3 : IsCoprime mq (toPoly p)) (hMq : Mq ≠ 0)
    (hgen : ∀ z : E, z ∈ adjoin Kc ({w, y, θe, θo} : Set E))
    (eb : Bool) (S : Finset (ℕ × ℕ)) (c0 c1 : ℕ × ℕ → E)
    (hc : ∀ k ∈ S, c0 k ∈ adjoin Kc ({w} : Set E) ∧ c1 k ∈ adjoin Kc ({w} : Set E))
    (i0 j0 : ℕ) (hS : (i0, j0) ∈ S) (hlead : ∀ k ∈ S, k.2 < j0 ∨ (k.2 = j0 ∧ k.1 ≤ i0))
    (h00 : (i0, j0) ≠ (0, 0))
    (hcert : (∃ Q A Lq Ne : ℚ[X],
        c0 (i0, j0) = aeval w (derivative Q) + aeval w A / aeval w Lq ∧
        Squarefree Lq ∧ A.degree < Lq.degree ∧ Ne.degree < Lq.degree ∧ re * Lq = Ne * se ∧
        A ≠ 0 ∧ ((eb = true ∨ i0 = 0) → ∃ i j, A.coeff i * Ne.coeff j ≠ A.coeff j * Ne.coeff i)) ∨
      (∃ N m M1 : ℚ[X], c1 (i0, j0) * aeval w (toPoly p) = aeval w N / aeval w (m * M1) ∧
        0 < m.natDegree ∧ Squarefree m ∧ IsCoprime m M1 ∧ IsCoprime m N ∧
        IsCoprime m (toPoly p) ∧ M1 ≠ 0 ∧ ((eb = false ∨ i0 = 0) → IsCoprime m (mq * Mq)))) :
    ¬HasElementaryIntegral (∑ k ∈ S, (c0 k + c1 k * y) *
      (if eb then θe else θo) ^ k.1 * (if eb then θo else θe) ^ k.2) := by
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
    have h' := split_rel T p hsqc hlen hyT a0 a1 ηe qo (hSx ▸ ha0) (hSx ▸ ha1) (hSx ▸ hηem)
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
    refine even_cert hCc0 wK hwK' 0 (re.map (algebraMap ℚ Cc)) (se.map (algebraMap ℚ Cc))
      (re.map (algebraMap ℚ Cc)) (map_sq hse) (by rw [degree_map, degree_map]; exact hdeg)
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
    refine odd_cert hCc0 wK hwK' ((toPoly p).map (algebraMap ℚ Cc))
      ((C cq * qn).map (algebraMap ℚ Cc)) (mq.map (algebraMap ℚ Cc))
      (Mq.map (algebraMap ℚ Cc)) 0 1 (by rw [natDegree_map]; exact hmq) (map_sq hmqsq)
      (map_cop hq1) (map_cop (IsCoprime.mul_right
        ⟨0, C cq⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hcq, C_1]⟩ hq2))
      (map_cop hq3) isCoprime_one_right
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
  have htrt : Transcendental F⟮b⟯ t :=
    transcendental_second_primitive b t htrb ηbF ηtF hb ht hconst1 hα fun _ ↦ rfl
  -- the Liouville form in `F(b)(t)`
  set B : IntermediateField F⟮b⟯ K := (F⟮b⟯)⟮t⟯ with hB
  have hbB : b ∈ B := B.algebraMap_mem ⟨b, mem_adjoin_simple_self F b⟩
  have htB : t ∈ B := mem_adjoin_simple_self _ t
  have hFB : ∀ z ∈ F, z ∈ B := fun z hz ↦
    B.algebraMap_mem (algebraMap F F⟮b⟯ ⟨z, hz⟩)
  have hBc : ∀ z : K, z′ = 0 → z ∈ B := fun z hz ↦ hFB z (by
    obtain ⟨f, rfl⟩ := hcK z hz
    exact f.2)
  have hθeB : ψ θe ∈ B := by
    cases eb
    · exact htB
    · exact hbB
  have hθoB : ψ θo ∈ B := by
    cases eb
    · exact hbB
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
  have hEB : ∀ z : E, ψ z ∈ B := fun z ↦ by
    have : adjoin Kc ({w, y, θe, θo} : Set E) ≤ M1 := adjoin_le_iff.mpr (by
      rintro z (rfl | rfl | rfl | rfl)
      · exact hFB _ hx0
      · exact hFB _ hy0
      · exact hθeB
      · exact hθoB)
    exact this (hgen z)
  have hcf : ∀ z ∈ constField E K, z ∈ B := by
    let N : IntermediateField E K := { B.toSubfield with algebraMap_mem' := hEB }
    have : constField E K ≤ N := adjoin_le_iff.mpr fun z hz ↦ hBc z hz
    exact fun z hz ↦ this hz
  -- the coefficients in `F`
  have hcm : ∀ k ∈ S, ψ (c0 k + c1 k * y) ∈ F := fun k hk ↦ by
    rw [map_add, map_mul]
    exact add_mem (hwF _ (hRat _ (hc k hk).1)) (mul_mem (hwF _ (hRat _ (hc k hk).2)) hy0)
  let cF : ℕ × ℕ → F := fun k ↦ if hk : k ∈ S then ⟨ψ (c0 k + c1 k * y), hcm k hk⟩ else 0
  have hcFv : ∀ k ∈ S, algebraMap F K (cF k) = ψ (c0 k + c1 k * y) := fun k hk ↦ by
    simp only [cF, dif_pos hk]
    rfl
  obtain ⟨d, k1, k2, hk1, hk2, hk20, hrel⟩ := lead_cond hcK b t ηbF ηtF hb ht htrb htrt S cF i0 j0
    hS hlead h00 sI cc u v (fun i hi ↦ ⟨(hd i hi).1, hcf _ (hd i hi).2.1, (hd i hi).2.2⟩)
    (hcf _ hv) (by
      rw [← heq, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hcFv k hk, map_mul, map_mul, map_pow, map_pow]
      cases eb <;> rfl)
  obtain ⟨κ1, hκ1⟩ := hcC k1 hk1
  obtain ⟨κ2, hκ2⟩ := hcC k2 hk2
  have hrelK := congrArg Subtype.val hrel
  change algebraMap F K (cF (i0, j0)) = (d : K)′ + (k1 : K) * algebraMap F K ηbF +
    (k2 : K) * algebraMap F K ηtF at hrelK
  rw [hcFv _ hS, map_add, map_mul, hκ1, hκ2] at hrelK
  -- the constants of `η_e` and `η_o`
  obtain ⟨ke, ko, hkeko, hke0, hko0⟩ : ∃ ke ko : Cc,
      ψ (c0 (i0, j0)) + ψ (c1 (i0, j0)) * yK =
        (d : K)′ + algebraMap Cc K ke * ηe + algebraMap Cc K ko * (qo / yK) ∧
      (¬(eb = true ∨ i0 = 0) → ke = 0) ∧ (¬(eb = false ∨ i0 = 0) → ko = 0) := by
    cases eb
    · refine ⟨κ2, κ1, ?_, fun h ↦ ?_, fun h ↦ absurd (Or.inl rfl) h⟩
      · have eb1 : algebraMap F K ηbF = qo / yK := rfl
        have et1 : algebraMap F K ηtF = ηe := rfl
        rw [hrelK, eb1, et1] <;> ring
      · have : k2 = 0 := hk20 (by omega)
        apply (algebraMap Cc K).injective
        rw [← hκ2, this, map_zero]; rfl
    · refine ⟨κ1, κ2, ?_, fun h ↦ absurd (Or.inl rfl) h, fun h ↦ ?_⟩
      · have eb1 : algebraMap F K ηbF = ηe := rfl
        have et1 : algebraMap F K ηtF = qo / yK := rfl
        rw [hrelK, eb1, et1] <;> ring
      · have : k2 = 0 := hk20 (by omega)
        apply (algebraMap Cc K).injective
        rw [← hκ2, this, map_zero]; rfl
  obtain ⟨d0, d1, hd0, hd1, h0, h1⟩ := noRel _ _ (hRat _ (hc _ hS).1) (hRat _ (hc _ hS).2) ke ko
    d d.2 hkeko
  have htrw : Transcendental Cc wK :=
    transcendental_of_deriv_ne_zero hCc0 (by rw [hwK']; exact one_ne_zero)
  have hnz : ∀ r : ℚ[X], r ≠ 0 → aeval wK r ≠ 0 := fun r hr h0 ↦
    (Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hr
      (transcendental_iff_injective.mp htrw (by rw [haevC, h0, map_zero]))
  have hinjQ : Function.Injective (algebraMap ℚ Cc) := (algebraMap ℚ Cc).injective
  rcases hcert with ⟨Q, A, Lq, Ne, hc0e, hLsq, hAdeg, hNdeg, hNe, hA0, hwit⟩ |
    ⟨N, m, M1', hc1o, hm, hmsq', hm1, hm2, hm3, hM1, hwit⟩
  · -- the even part
    have hLK := hnz Lq hLsq.ne_zero
    have hseK := hnz se hse.ne_zero
    have hηeN : ηe = aeval wK Ne / aeval wK Lq := by
      rw [hηe, div_eq_div_iff hseK hLK, ← map_mul, ← map_mul, hNe]
    have hind : A.map (algebraMap ℚ Cc) ≠ C ke * Ne.map (algebraMap ℚ Cc) := by
      intro hEq
      by_cases hall : eb = true ∨ i0 = 0
      · obtain ⟨i, j, hij⟩ := hwit hall
        have hi := congrArg (fun P ↦ P.coeff i) hEq
        have hj := congrArg (fun P ↦ P.coeff j) hEq
        simp only [coeff_map, coeff_C_mul] at hi hj
        apply hij
        apply hinjQ
        rw [map_mul, map_mul, hi, hj]
        ring
      · rw [hke0 hall, map_zero, zero_mul, Polynomial.map_eq_zero_iff hinjQ] at hEq
        exact hA0 hEq
    refine even_cert hCc0 wK hwK' (Q.map (algebraMap ℚ Cc)) (A.map (algebraMap ℚ Cc))
      (Lq.map (algebraMap ℚ Cc)) (Ne.map (algebraMap ℚ Cc)) (map_sq hLsq)
      (by rw [degree_map, degree_map]; exact hAdeg) (by rw [degree_map, degree_map]; exact hNdeg)
      ke hind d0 hd0 ?_
    rw [hdC, haevC, haevC, haevC, ← hηeN, ← h0, hc0e, map_add, map_div₀, haevK, haevK, haevK]
  · -- the odd part
    have hP := congrArg ψ hc1o
    rw [map_mul, map_div₀, haevK, haevK, haevK] at hP
    by_cases hall : eb = false ∨ i0 = 0
    · refine odd_cert hCc0 wK hwK' ((toPoly p).map (algebraMap ℚ Cc)) (N.map (algebraMap ℚ Cc))
        (m.map (algebraMap ℚ Cc)) (M1'.map (algebraMap ℚ Cc)) ((C cq * qn).map (algebraMap ℚ Cc))
        ((mq * Mq).map (algebraMap ℚ Cc)) (by rw [natDegree_map]; exact hm) (map_sq hmsq')
        (map_cop hm1) (map_cop hm2) (map_cop hm3) (map_cop (hwit hall))
        ((Polynomial.map_ne_zero_iff hinjQ).mpr hM1)
        ((Polynomial.map_ne_zero_iff hinjQ).mpr (mul_ne_zero hmqsq.ne_zero hMq)) ko d1 hd1 ?_
      simp only [← Polynomial.map_mul, haevC, hdC]
      rw [← hP, h1, hqo]
      simp only [map_mul, aeval_C, eq_ratCast]
      ring
    · refine odd_cert hCc0 wK hwK' ((toPoly p).map (algebraMap ℚ Cc)) (N.map (algebraMap ℚ Cc))
        (m.map (algebraMap ℚ Cc)) (M1'.map (algebraMap ℚ Cc)) 0 1
        (by rw [natDegree_map]; exact hm) (map_sq hmsq') (map_cop hm1) (map_cop hm2)
        (map_cop hm3) isCoprime_one_right ((Polynomial.map_ne_zero_iff hinjQ).mpr hM1)
        one_ne_zero 0 d1 hd1 ?_
      rw [hko0 hall, map_zero, zero_mul, add_zero] at h1
      simp only [← Polynomial.map_mul, haevC, hdC, map_zero, zero_mul, sub_zero]
      rw [← hP, h1]

end MainThm

end Uni.TPC
