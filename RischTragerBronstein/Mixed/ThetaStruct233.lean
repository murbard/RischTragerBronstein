import RischTragerBronstein.Liouville.LogSumStructure
import RischTragerBronstein.Liouville.SimpleTranscendental
import RischTragerBronstein.Elementary.AlgDeriv

/-!
# (a233) An exponential written as a curve: Liouville forms in the variable `θ`

Let `F` be a differential field of characteristic zero and `θ` transcendental over `F` with
`θ′ = N(θ)/M(θ)`, `N, M ∈ F[X]` coprime — *not* a monomial in Bronstein's sense: `θ′` is a rational
function of `θ`. This is the field of a curve `P(θ) = t` over an exponential `t′ = η t`
(`F(t)(θ) = F(θ)`, the derivation of `θ` given by the curve). The derivation `Δ = M · D` maps
`F[θ]` to itself (`dl N M`), so the local theory of `Liouville/LocalRing.lean` applies to it.

* `dvd_of_darboux`: a prime `q` with `q ∣ Δ q` divides `P` (the special primes are the places above
  `t = 0`): at a root `α` of `q`, `P(α)` is an algebraic solution of `y′ = η y` (`alg_hom_zero`);
* `regular_special`: at a prime `q ∣ P`, `Δ v` regular implies `v` regular;
* `liouville_theta`: in a Liouville identity `G = ∑ cᵢ Δuᵢ/uᵢ + Δv` with `G` a polynomial and a
  single prime `q₀` above `t = 0`, `v = w` is a polynomial and
  `G = Δ w + M · ∑ cᵢ eᵢ′/eᵢ + γ Δq₀/q₀` (`eᵢ ∈ F`, `γ` a constant);
* `natDegree_le_of_dl`, `rde_of_form`, `const_of_form`: the degree of `Δ w` is `deg M + deg w`
  (`deg w ≥ 1`), so the coefficients of `w` solve Risch equations over `F` from the top down;
* **`theta_liouville`**: the statement for an ambient differential field, `θ′ M(θ) = N(θ)`,
  `P = p q₀^μ`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Differential

namespace Th233

section Poly

variable {F : Type*} [Field F] [CharZero F] [Differential F]

/-- The derivation `Δ = M · (coefficientwise) + N · d/dX` of `F[X]`. -/
noncomputable def dl (N M : F[X]) : Derivation ℤ F[X] F[X] :=
  M • mapCoeffs + N • derivative'.restrictScalars ℤ

lemma dl_apply (N M g : F[X]) : dl N M g = M * mapCoeffs g + N * derivative g := rfl

lemma dl_C (N M : F[X]) (a : F) : dl N M (C a) = M * C a′ := by
  rw [dl_apply, mapCoeffs_C, derivative_C, mul_zero, add_zero]

/-- **No algebraic solution of `y′ = j η y`**, when there is none in `F`. -/
theorem alg_hom_zero (η : F)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    {A : Type*} [Field A] [Differential A] [Algebra F A] [DifferentialAlgebra F A]
    (c : A) (hc : IsIntegral F c) (j : ℕ) (hj : j ≠ 0)
    (h : c′ = algebraMap F A ((j : F) * η) * c) : c = 0 := by
  by_contra hc0
  have hmon : (minpoly F c).Monic := minpoly.monic hc
  have hd0 : 0 < (minpoly F c).natDegree := minpoly.natDegree_pos hc
  set q : F[X] := mapCoeffs (minpoly F c) + C ((j : F) * η) * (X * derivative (minpoly F c)) -
    C (((minpoly F c).natDegree : F) * ((j : F) * η)) * minpoly F c with hq
  have hqc : aeval c q = 0 := by
    have h1 := deriv_aeval_eq c (minpoly F c)
    rw [minpoly.aeval, map_zero, h] at h1
    simp only [map_mul] at h1
    simp only [hq, map_sub, map_add, map_mul, aeval_C, aeval_X, minpoly.aeval, mul_zero,
      sub_zero]
    linear_combination -h1
  have hdvd : minpoly F c ∣ q := minpoly.dvd F c hqc
  have hcoef : ∀ k, q.coeff k = ((minpoly F c).coeff k)′ +
      (j : F) * η * ((k : F) * (minpoly F c).coeff k) -
      ((minpoly F c).natDegree : F) * ((j : F) * η) * (minpoly F c).coeff k := by
    intro k
    rw [hq, coeff_sub, coeff_add, coeff_mapCoeffs, coeff_C_mul, coeff_C_mul]
    congr 2
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have hq0 : q = 0 := by
    by_contra hq0
    have hlt : q.natDegree < (minpoly F c).natDegree := by
      refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
        (Nat.sub_lt hd0 one_pos)
      rw [hcoef]
      rcases Nat.lt_or_ge (minpoly F c).natDegree k with hk1 | hk1
      · rw [coeff_eq_zero_of_natDegree_lt hk1]; simp
      · have hk2 : k = (minpoly F c).natDegree := by omega
        rw [hk2, hmon.coeff_natDegree]
        simp
        ring
    exact hq0 (eq_zero_of_dvd_of_natDegree_lt hdvd hlt)
  have h0 := hcoef 0
  rw [hq0, coeff_zero] at h0
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at h0
  have hp0 : (minpoly F c).coeff 0 = 0 :=
    hhom ((minpoly F c).natDegree * j) (Nat.mul_ne_zero hd0.ne' hj) _ (by
      push_cast; linear_combination -h0)
  exact minpoly.coeff_zero_ne_zero hc hc0 hp0

variable {A : Type*} [Field A] [Differential A] [Algebra F A] [DifferentialAlgebra F A]

/-- An irreducible polynomial divides every polynomial vanishing at one of its roots. -/
lemma dvd_of_root {q : F[X]} (hq : Irreducible q) (α : A) (hα : aeval α q = 0) (g : F[X])
    (hg : aeval α g = 0) : q ∣ g := by
  have hint : IsIntegral F α := IsAlgebraic.isIntegral ⟨q, hq.ne_zero, hα⟩
  exact ((minpoly.irreducible hint).dvd_symm hq (minpoly.dvd F α hα)).trans (minpoly.dvd F α hg)

/-- At a root `α` of a prime `q ∣ Δ q`: `N(α) = M(α) α′`. -/
lemma root_deriv (N M : F[X]) {q : F[X]} (hq : Irreducible q) (hdvd : q ∣ dl N M q) (α : A)
    (hα : aeval α q = 0) : aeval α N = aeval α M * α′ := by
  obtain ⟨r, hr⟩ := hdvd
  have h1 : aeval α (dl N M q) = 0 := by rw [hr, map_mul, hα, zero_mul]
  rw [dl_apply, map_add, map_mul, map_mul] at h1
  have h2 := deriv_aeval_eq α q
  rw [hα, map_zero] at h2
  have h3 : aeval α (derivative q) ≠ 0 := hq.separable.aeval_derivative_ne_zero hα
  have h4 : aeval α (derivative q) * (aeval α N - aeval α M * α′) = 0 := by
    linear_combination h1 + aeval α M * h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h3)

lemma aeval_dl (N M : F[X]) (α : A) (hα : aeval α N = aeval α M * α′) (g : F[X]) :
    aeval α (dl N M g) = aeval α M * (aeval α g)′ := by
  rw [dl_apply, map_add, map_mul, map_mul, deriv_aeval_eq, hα]; ring

lemma aeval_M_ne (N M : F[X]) (hcop : IsCoprime N M) (α : A)
    (hα : aeval α N = aeval α M * α′) : aeval α M ≠ 0 := by
  intro h0
  obtain ⟨a, b, hab⟩ := hcop
  have := congrArg (aeval α) hab
  rw [map_add, map_mul, map_mul, hα, h0, zero_mul, mul_zero, mul_zero, add_zero, map_one] at this
  exact zero_ne_one this

/-- **The special primes divide `P`**: a prime `q` with `q ∣ Δ q` divides `P` when `Δ P = η M P`. -/
theorem dvd_of_darboux (N M P : F[X]) (η : F) (hcop : IsCoprime N M)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (hP : dl N M P = C η * M * P) {q : F[X]} (hq : Irreducible q) (hdvd : q ∣ dl N M q) :
    q ∣ P := by
  obtain ⟨α, hα⟩ : ∃ α : AlgebraicClosure F, aeval α q = 0 :=
    IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) q (degree_pos_of_irreducible hq).ne'
  have hr := root_deriv N M hq hdvd α hα
  have hM := aeval_M_ne N M hcop α hr
  have h1 := aeval_dl N M α hr P
  rw [hP, map_mul, map_mul, aeval_C] at h1
  have h2 : (aeval α P)′ = algebraMap F (AlgebraicClosure F) (((1 : ℕ) : F) * η) * aeval α P := by
    apply mul_left_cancel₀ hM
    rw [Nat.cast_one, one_mul]
    linear_combination -h1
  exact dvd_of_root hq α hα P
    (alg_hom_zero η hhom _ (Algebra.IsIntegral.isIntegral _) 1 one_ne_zero h2)

/-- A prime `q ∣ P` is special, with the data of its multiplicity. -/
lemma special_decomp (N M P : F[X]) (η : F) (hP : dl N M P = C η * M * P) (hP0 : P ≠ 0)
    {q : F[X]} (hq : Irreducible q) (hqP : q ∣ P) :
    ∃ (k : ℕ) (R Λ : F[X]), ¬q ∣ R ∧ P = q ^ (k + 1) * R ∧ dl N M q = q * Λ ∧
      dl N M R + C ((k : F) + 1) * Λ * R = C η * M * R := by
  have hfin : FiniteMultiplicity q P := FiniteMultiplicity.of_not_isUnit hq.not_isUnit hP0
  obtain ⟨R, hPe, hR⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  obtain ⟨k, hk⟩ : ∃ k, multiplicity q P = k + 1 := by
    refine ⟨multiplicity q P - 1, ?_⟩
    have : multiplicity q P ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero, one_mul] at hPe
      exact hR (hPe ▸ hqP)
    omega
  rw [hk] at hPe
  have hq0 : q ≠ 0 := hq.ne_zero
  have e1 : dl N M P = q ^ (k + 1) * dl N M R + R * (C ((k : F) + 1) * q ^ k * dl N M q) := by
    rw [hPe, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    have : ((k + 1 : ℕ) : F[X]) = C ((k : F) + 1) := by
      rw [C_add, C_1]; push_cast; rw [← C_eq_natCast]
    rw [this]
    ring
  have e2 : q ^ k * (R * C ((k : F) + 1) * dl N M q) =
      q ^ k * (q * (C η * M * R - dl N M R)) := by
    have := e1.symm.trans (hP.trans (by rw [hPe]))
    linear_combination this
  have e3 := mul_left_cancel₀ (pow_ne_zero k hq0) e2
  have hdq : q ∣ dl N M q := by
    have h1 : q ∣ R * C ((k : F) + 1) * dl N M q := ⟨_, e3⟩
    rcases hq.prime.dvd_or_dvd h1 with h2 | h2
    · rcases hq.prime.dvd_or_dvd h2 with h3 | h3
      · exact absurd h3 hR
      · exfalso
        have hk0 : ((k : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        exact hq.not_isUnit (isUnit_of_dvd_unit h3 (isUnit_C.mpr (IsUnit.mk0 _ hk0)))
    · exact h2
  obtain ⟨Λ, hΛ⟩ := hdq
  refine ⟨k, R, Λ, hR, hPe, hΛ, ?_⟩
  rw [hΛ] at e3
  have e4 : q * (R * C ((k : F) + 1) * Λ) = q * (C η * M * R - dl N M R) := by
    linear_combination e3
  have e5 := mul_left_cancel₀ hq0 e4
  linear_combination e5

end Poly

section Deg

variable {F : Type*} [Field F] [CharZero F] [Differential F] (N M : F[X]) (ν : ℕ)

lemma natDegree_mapCoeffs_le (w : F[X]) : (mapCoeffs w).natDegree ≤ w.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hk, map_zero]

lemma natDegree_dl_le (hM : M.natDegree ≤ ν) (hN : N.natDegree ≤ ν + 1) (w : F[X]) (e : ℕ)
    (hw : w.natDegree ≤ e) : (dl N M w).natDegree ≤ ν + e := by
  rw [dl_apply]
  refine natDegree_add_le_of_degree_le
    (natDegree_mul_le_of_le hM ((natDegree_mapCoeffs_le w).trans hw)) ?_
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [eq_C_of_natDegree_le_zero hw, derivative_C, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  · refine (natDegree_mul_le_of_le hN ((natDegree_derivative_le w).trans
      (Nat.sub_le_sub_right hw 1))).trans ?_
    omega

lemma coeff_dl_top (hM : M.natDegree ≤ ν) (hN : N.natDegree ≤ ν + 1) (w : F[X]) (e : ℕ)
    (he : 1 ≤ e) (hw : w.natDegree ≤ e) :
    (dl N M w).coeff (ν + e) =
      M.coeff ν * (w.coeff e)′ + N.coeff (ν + 1) * ((e : F) * w.coeff e) := by
  rw [dl_apply, coeff_add, coeff_mul_add_eq_of_natDegree_le hM ((natDegree_mapCoeffs_le w).trans hw),
    coeff_mapCoeffs]
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h1 : ν + (e' + 1) = (ν + 1) + e' := by omega
  rw [h1, coeff_mul_add_eq_of_natDegree_le hN ((natDegree_derivative_le w).trans (by omega)),
    coeff_derivative]
  push_cast
  ring

variable (P : F[X]) (η : F)

/-- The leading coefficient of `Δ w` does not vanish (`deg w ≥ 1`). -/
lemma top_ne (hM : M.natDegree ≤ ν) (hN : N.natDegree ≤ ν + 1) (hMν : M.coeff ν ≠ 0)
    (hP : dl N M P = C η * M * P) (hPd : 1 ≤ P.natDegree)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (b : F) (hb : b ≠ 0) (e : ℕ) (he : 1 ≤ e) :
    M.coeff ν * b′ + N.coeff (ν + 1) * ((e : F) * b) ≠ 0 := by
  intro hB
  have hpn : P.coeff P.natDegree ≠ 0 := by
    have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hPd; omega
    exact leadingCoeff_ne_zero.mpr hP0
  have hA := coeff_dl_top N M ν hM hN P P.natDegree hPd le_rfl
  rw [hP, mul_assoc, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le hM le_rfl] at hA
  set pn := P.coeff P.natDegree with hpnd
  set y := pn ^ e / b ^ P.natDegree with hy
  have hy0 : y ≠ 0 := div_ne_zero (pow_ne_zero _ hpn) (pow_ne_zero _ hb)
  have hx : pn′ = logDeriv pn * pn := by rw [logDeriv, div_mul_cancel₀ _ hpn]
  have hz : b′ = logDeriv b * b := by rw [logDeriv, div_mul_cancel₀ _ hb]
  rw [hx] at hA
  rw [hz] at hB
  have hA' : M.coeff ν * logDeriv pn + N.coeff (ν + 1) * (P.natDegree : F) = η * M.coeff ν := by
    apply mul_right_cancel₀ hpn
    linear_combination -hA
  have hB' : M.coeff ν * logDeriv b + N.coeff (ν + 1) * (e : F) = 0 := by
    apply mul_right_cancel₀ hb
    linear_combination hB
  have hl : logDeriv y = (e : F) * η := by
    rw [hy, logDeriv_div _ _ (pow_ne_zero _ hpn) (pow_ne_zero _ hb), logDeriv_pow, logDeriv_pow]
    apply mul_left_cancel₀ hMν
    linear_combination (e : F) * hA' - (P.natDegree : F) * hB'
  have hy' : y′ = (e : F) * η * y := by rw [← hl, logDeriv, div_mul_cancel₀ _ hy0]
  exact hy0 (hhom e (by omega) y hy')

/-- The ratio of the leading coefficients of `N` and `M`, from the leading coefficient of `P`. -/
lemma top_ratio (hM : M.natDegree ≤ ν) (hN : N.natDegree ≤ ν + 1) (hMν : M.coeff ν ≠ 0)
    (hP : dl N M P = C η * M * P) (hPd : 1 ≤ P.natDegree) :
    N.coeff (ν + 1) / M.coeff ν =
      (η - logDeriv (P.coeff P.natDegree)) / (P.natDegree : F) := by
  have hpn : P.coeff P.natDegree ≠ 0 := by
    have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hPd; omega
    exact leadingCoeff_ne_zero.mpr hP0
  have hA := coeff_dl_top N M ν hM hN P P.natDegree hPd le_rfl
  rw [hP, mul_assoc, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le hM le_rfl] at hA
  have hn : (P.natDegree : F) ≠ 0 := by exact_mod_cast (by omega : P.natDegree ≠ 0)
  have h1 : N.coeff (ν + 1) * (P.natDegree : F) * P.coeff P.natDegree =
      (η * P.coeff P.natDegree - (P.coeff P.natDegree)′) * M.coeff ν := by
    linear_combination -hA
  have h2 : η - logDeriv (P.coeff P.natDegree) =
      (η * P.coeff P.natDegree - (P.coeff P.natDegree)′) / P.coeff P.natDegree := by
    rw [logDeriv]; field_simp
  rw [div_eq_div_iff hMν hn, h2, div_mul_eq_mul_div, eq_div_iff hpn]
  linear_combination h1

/-- `deg Δu ≤ ν + i` forces `deg u ≤ i`. -/
lemma natDegree_le_of_dl (hM : M.natDegree ≤ ν) (hN : N.natDegree ≤ ν + 1) (hMν : M.coeff ν ≠ 0)
    (hP : dl N M P = C η * M * P) (hPd : 1 ≤ P.natDegree)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (u : F[X]) (i : ℕ) (hu : (dl N M u).natDegree ≤ ν + i) : u.natDegree ≤ i := by
  by_contra hlt
  push Not at hlt
  have h1 := coeff_dl_top N M ν hM hN u u.natDegree (by omega) le_rfl
  rw [coeff_eq_zero_of_natDegree_lt (by omega)] at h1
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hlt; omega
  exact top_ne N M ν P η hM hN hMν hP hPd hhom _ (leadingCoeff_ne_zero.mpr hu0) u.natDegree
    (by omega) h1.symm

/-- **The Risch equation of the coefficient of `θⁱ`**: if `M Fp = Δ w + M r` for some polynomial
`w`, and `W` is such that `M Fp − Δ W` has degree at most `ν + i` (`i ≥ 1`), then
`m_ν b′ + i n_{ν+1} b = [X^{ν+i}](M Fp − Δ W)` has a solution in `F`. -/
theorem rde_of_form (hM : M.natDegree ≤ ν) (hN : N.natDegree ≤ ν + 1) (hMν : M.coeff ν ≠ 0)
    (hP : dl N M P = C η * M * P) (hPd : 1 ≤ P.natDegree)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (Fp W w : F[X]) (r : F) (hform : M * Fp = dl N M w + M * C r) (i : ℕ) (hi : 1 ≤ i)
    (hdeg : (M * Fp - dl N M W).natDegree ≤ ν + i) :
    ∃ b : F, M.coeff ν * b′ + N.coeff (ν + 1) * ((i : F) * b) =
      (M * Fp - dl N M W).coeff (ν + i) := by
  have hMr : (M * C r).natDegree ≤ ν := (natDegree_mul_C_le M r).trans hM
  have hu : dl N M (w - W) = (M * Fp - dl N M W) - M * C r := by
    rw [map_sub, hform]; ring
  have hud : (dl N M (w - W)).natDegree ≤ ν + i := by
    rw [hu]
    exact (natDegree_sub_le _ _).trans (max_le hdeg (hMr.trans (by omega)))
  have hle := natDegree_le_of_dl N M ν P η hM hN hMν hP hPd hhom _ i hud
  refine ⟨(w - W).coeff i, ?_⟩
  rw [← coeff_dl_top N M ν hM hN (w - W) i hi hle, hu, coeff_sub,
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hMr (by omega)), sub_zero]

/-- **The part without `θ`**: if `M Fp = Δ w + M r` and `M Fp − Δ W` has degree at most `ν`, it is
`M (b₀′ + r)` for some `b₀ ∈ F`. -/
theorem const_of_form (hM : M.natDegree ≤ ν) (hN : N.natDegree ≤ ν + 1) (hMν : M.coeff ν ≠ 0)
    (hP : dl N M P = C η * M * P) (hPd : 1 ≤ P.natDegree)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (Fp W w : F[X]) (r : F) (hform : M * Fp = dl N M w + M * C r)
    (hdeg : (M * Fp - dl N M W).natDegree ≤ ν) :
    ∃ b₀ : F, M * Fp - dl N M W = M * C (b₀′ + r) := by
  have hMr : (M * C r).natDegree ≤ ν := (natDegree_mul_C_le M r).trans hM
  have hu : dl N M (w - W) = (M * Fp - dl N M W) - M * C r := by
    rw [map_sub, hform]; ring
  have hud : (dl N M (w - W)).natDegree ≤ ν + 0 := by
    rw [hu, add_zero]
    exact (natDegree_sub_le _ _).trans (max_le hdeg hMr)
  have hle := natDegree_le_of_dl N M ν P η hM hN hMν hP hPd hhom _ 0 hud
  refine ⟨(w - W).coeff 0, ?_⟩
  have h1 := congrArg (dl N M) (eq_C_of_natDegree_le_zero hle)
  rw [dl_C, hu] at h1
  rw [C_add, mul_add]
  linear_combination h1

end Deg

section Frac

variable {F K : Type*} [Field F] [CharZero F] [Differential F] [Differential F[X]] [Field K]
  [Algebra F[X] K] [IsFractionRing F[X] K] [Differential K] [DifferentialAlgebra F[X] K]

local notation "φ" => algebraMap F[X] K

variable (N M P : F[X]) (η : F) (hD : ∀ g : F[X], g′ = dl N M g)

include hD in
/-- **No pole at a place above `t = 0`**: at a prime `q ∣ P`, if `Δ v` is regular, so is `v`. -/
theorem regular_special (hcop : IsCoprime N M)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (hP : dl N M P = C η * M * P) (hP0 : P ≠ 0) {q : F[X]} (hq : Irreducible q) (hqP : q ∣ P)
    (v : K) (hv : v′ ∈ regularAt K q hq.prime) : v ∈ regularAt K q hq.prime := by
  classical
  obtain ⟨k, R, Λ, hR, hPe, hΛ, hRΛ⟩ := special_decomp N M P η hP hP0 hq hqP
  have hinj : Function.Injective φ := IsFractionRing.injective F[X] K
  have hp0 : φ q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hq.ne_zero
  have hpm : φ q ∈ regularAt K q hq.prime := algebraMap_mem_regularAt hq.prime q
  by_cases hv0 : v = 0
  · rw [hv0]; exact zero_mem _
  obtain ⟨n, g, hg, hvg⟩ := exists_zpow_mul_isUnitAt hq.prime hv0
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hvg, zpow_natCast]
    exact mul_mem (pow_mem hpm m) (hg.mem_regularAt hq.prime)
  exfalso
  obtain ⟨m, hm1, rfl⟩ : ∃ m : ℕ, m ≠ 0 ∧ n = -(m : ℤ) := ⟨n.natAbs, by omega, by omega⟩
  obtain ⟨a, b, ha, hb, hgab⟩ := hg
  obtain ⟨r, s, hs, hrs⟩ := hv
  have hb0 : φ b ≠ 0 := map_ne_zero_of_not_dvd hq.prime hb
  have hva : v * (φ q ^ m * φ b) = φ a := by
    rw [hvg, zpow_neg, zpow_natCast, ← hgab]
    field_simp
  -- the derivative of `q ^ m * b`
  have hqm : (q ^ m * b)′ = q ^ m * (C (m : F) * Λ * b + b′) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Derivation.leibniz, Derivation.leibniz_pow, hD q, hΛ]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    have : ((m' + 1 : ℕ) : F[X]) = C ((m' + 1 : ℕ) : F) := by rw [← C_eq_natCast]
    rw [this]
    ring
  have hd := congrArg (fun y : K ↦ y′) hva
  simp only [← map_pow, ← map_mul] at hd
  simp only [Derivation.leibniz, deriv_algebraMap, smul_eq_mul, hqm] at hd
  simp only [map_mul, map_pow, map_add] at hd
  -- the polynomial identity
  have key : q ^ m * (b ^ 2 * r) = s * (a′ * b - a * (C (m : F) * Λ * b + b′)) := by
    apply hinj
    simp only [map_mul, map_pow, map_sub, map_add]
    linear_combination (-(φ q ^ m * φ b ^ 2)) * hrs + φ s * φ b * hd -
      φ s * (φ (C (m : F)) * φ Λ * φ b + φ b′) * hva
  have hW : q ∣ a′ * b - a * (C (m : F) * Λ * b + b′) := by
    have h1 : q ∣ s * (a′ * b - a * (C (m : F) * Λ * b + b′)) :=
      ⟨q ^ (m - 1) * (b ^ 2 * r), by
        rw [← key]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ]; ring⟩
    exact (hq.prime.dvd_or_dvd h1).resolve_left hs
  -- at a root of `q`
  obtain ⟨α, hα⟩ : ∃ α : AlgebraicClosure F, aeval α q = 0 :=
    IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) q (degree_pos_of_irreducible hq).ne'
  have hr := root_deriv N M hq ⟨Λ, hΛ⟩ α hα
  have hMα := aeval_M_ne N M hcop α hr
  have haα : aeval α a ≠ 0 := fun h0 ↦ ha (dvd_of_root hq α hα a h0)
  have hbα : aeval α b ≠ 0 := fun h0 ↦ hb (dvd_of_root hq α hα b h0)
  have hRα : aeval α R ≠ 0 := fun h0 ↦ hR (dvd_of_root hq α hα R h0)
  obtain ⟨z, hz⟩ := hW
  have E1 := congrArg (aeval α) hz
  rw [map_mul, hα, zero_mul, hD a, hD b] at E1
  simp only [map_sub, map_mul, map_add, aeval_C, aeval_dl N M α hr] at E1
  have E2 := congrArg (aeval α) hRΛ
  simp only [map_add, map_mul, aeval_C, aeval_dl N M α hr] at E2
  have hxa : (aeval α a)′ = logDeriv (aeval α a) * aeval α a := by
    rw [logDeriv, div_mul_cancel₀ _ haα]
  have hxb : (aeval α b)′ = logDeriv (aeval α b) * aeval α b := by
    rw [logDeriv, div_mul_cancel₀ _ hbα]
  have hxR : (aeval α R)′ = logDeriv (aeval α R) * aeval α R := by
    rw [logDeriv, div_mul_cancel₀ _ hRα]
  rw [hxa, hxb] at E1
  rw [hxR] at E2
  have H1 : aeval α M * (logDeriv (aeval α a) - logDeriv (aeval α b)) =
      algebraMap F (AlgebraicClosure F) (m : F) * aeval α Λ := by
    apply mul_right_cancel₀ (mul_ne_zero haα hbα)
    linear_combination E1
  have H2 : aeval α M * logDeriv (aeval α R) +
      algebraMap F (AlgebraicClosure F) ((k : F) + 1) * aeval α Λ =
      algebraMap F (AlgebraicClosure F) η * aeval α M := by
    apply mul_right_cancel₀ hRα
    rw [map_add]
    linear_combination E2
  set G : AlgebraicClosure F := aeval α a ^ (k + 1) * aeval α R ^ m / aeval α b ^ (k + 1) with hG
  have hG0 : G ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ haα) (pow_ne_zero _ hRα)) (pow_ne_zero _ hbα)
  have hl : logDeriv G = algebraMap F (AlgebraicClosure F) ((m : F) * η) := by
    rw [hG, logDeriv_div _ _ (mul_ne_zero (pow_ne_zero _ haα) (pow_ne_zero _ hRα))
      (pow_ne_zero _ hbα), logDeriv_mul _ _ (pow_ne_zero _ haα) (pow_ne_zero _ hRα), logDeriv_pow,
      logDeriv_pow, logDeriv_pow]
    apply mul_left_cancel₀ hMα
    simp only [map_mul, map_add, map_natCast, map_one] at H1 H2 ⊢
    push_cast
    linear_combination ((k : AlgebraicClosure F) + 1) * H1 + (m : AlgebraicClosure F) * H2
  have hG' : G′ = algebraMap F (AlgebraicClosure F) ((m : F) * η) * G := by
    rw [← hl, logDeriv, div_mul_cancel₀ _ hG0]
  exact hG0 (alg_hom_zero η hhom G (Algebra.IsIntegral.isIntegral _) m hm1 hG')

include hD in
/-- The logarithmic derivative of a polynomial: a constant part and the primes. -/
lemma logDeriv_poly : ∀ (d : ℕ) (a : F[X]), a.natDegree ≤ d → a ≠ 0 →
    ∃ (e : F) (n : F[X] →₀ ℤ), e ≠ 0 ∧ (∀ q ∈ n.support, q.Monic ∧ Irreducible q) ∧
      logDeriv (φ a) = φ (M * C (logDeriv e)) + n.sum fun q k ↦ (k : K) * (φ q′ / φ q) := by
  classical
  have hinj : Function.Injective φ := IsFractionRing.injective F[X] K
  intro d
  induction d with
  | zero =>
    intro a hd ha0
    obtain ⟨e, he⟩ : ∃ e : F, a = C e := ⟨a.coeff 0, eq_C_of_natDegree_le_zero hd⟩
    have he0 : e ≠ 0 := fun h0 ↦ ha0 (by rw [he, h0, C_0])
    refine ⟨e, 0, he0, by simp, ?_⟩
    rw [Finsupp.sum_zero_index, add_zero, logDeriv, deriv_algebraMap, he, hD, dl_C,
      div_eq_iff ((map_ne_zero_iff _ hinj).mpr (C_ne_zero.mpr he0)), ← map_mul, logDeriv]
    congr 1
    rw [mul_assoc, ← C_mul, div_mul_cancel₀ _ he0]
  | succ d ih =>
    intro a hd ha0
    by_cases hu : IsUnit a
    · obtain ⟨e, he, rfl⟩ := Polynomial.isUnit_iff.mp hu
      exact ih (C e) (by rw [natDegree_C]; exact Nat.zero_le _) ha0
    obtain ⟨p, hpm, hp, a₁, rfl⟩ := exists_monic_irreducible_dvd hu ha0
    have ha₁0 : a₁ ≠ 0 := right_ne_zero_of_mul ha0
    have hdeg : a₁.natDegree ≤ d := by
      have := natDegree_mul hp.ne_zero ha₁0
      have := hp.natDegree_pos
      omega
    obtain ⟨e, n, he0, hn, hl⟩ := ih a₁ hdeg ha₁0
    have hφp : φ p ≠ 0 := (map_ne_zero_iff _ hinj).mpr hp.ne_zero
    have hφa : φ a₁ ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha₁0
    refine ⟨e, n + Finsupp.single p 1, he0, fun q hq ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hq) with h1 | h1
      · exact hn q h1
      · have := Finsupp.support_single_subset h1
        rw [Finset.mem_singleton] at this
        rw [this]; exact ⟨hpm, hp⟩
    · rw [map_mul, logDeriv_mul _ _ hφp hφa, hl, Finsupp.sum_add_index' (by simp)
        (by intro q k₁ k₂; push_cast; ring), Finsupp.sum_single_index (by simp)]
      rw [logDeriv, deriv_algebraMap]
      push_cast
      ring

include hD in
/-- The logarithmic derivative of an element of the fraction field. -/
lemma logDeriv_frac (u : K) (hu : u ≠ 0) :
    ∃ (e : F) (n : F[X] →₀ ℤ), e ≠ 0 ∧ (∀ q ∈ n.support, q.Monic ∧ Irreducible q) ∧
      logDeriv u = φ (M * C (logDeriv e)) + n.sum fun q k ↦ (k : K) * (φ q′ / φ q) := by
  classical
  have hinj : Function.Injective φ := IsFractionRing.injective F[X] K
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := F[X]) u
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hφb : φ b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb0
  have hφa : φ a ≠ 0 := left_ne_zero_of_mul (a := φ a) (b := (φ b)⁻¹) (by rwa [← div_eq_mul_inv])
  have ha0 : a ≠ 0 := fun h0 ↦ hφa (by rw [h0, map_zero])
  obtain ⟨e₁, n₁, he₁, hn₁, hl₁⟩ := logDeriv_poly (K := K) N M hD a.natDegree a le_rfl ha0
  obtain ⟨e₂, n₂, he₂, hn₂, hl₂⟩ := logDeriv_poly (K := K) N M hD b.natDegree b le_rfl hb0
  refine ⟨e₁ / e₂, n₁ - n₂, div_ne_zero he₁ he₂, fun q hq ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp (Finsupp.support_sub hq) with h1 | h1
    · exact hn₁ q h1
    · exact hn₂ q h1
  · rw [logDeriv_div _ _ hφa hφb, hl₁, hl₂, Finsupp.sum_sub_index
      (by intro q k₁ k₂; push_cast; ring), logDeriv_div _ _ he₁ he₂, C_sub, mul_sub, map_sub]
    ring

include hD in
/-- **The Liouville form in `θ`**: in `G = ∑ cᵢ Δuᵢ/uᵢ + Δv` with `G` a polynomial and a single
prime `q₀` above `t = 0`, `v` is a polynomial `w` and
`G = Δ w + M ∑ cᵢ eᵢ′/eᵢ + γ Λ₀` (`Δ q₀ = q₀ Λ₀`, `γ` a constant). -/
theorem liouville_theta (hcop : IsCoprime N M)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (hP : dl N M P = C η * M * P) (hP0 : P ≠ 0) (q₀ Λ₀ : F[X]) (hq₀0 : q₀ ≠ 0)
    (hsing : ∀ q : F[X], q.Monic → Irreducible q → q ∣ P → q = q₀)
    (hΛ : dl N M q₀ = q₀ * Λ₀)
    {ι : Type*} (s : Finset ι) (c : ι → F) (hc : ∀ i ∈ s, (c i)′ = 0) (u : ι → K)
    (hu : ∀ i ∈ s, u i ≠ 0) (v : K) (G : F[X])
    (h : φ G = ∑ i ∈ s, φ (C (c i)) * logDeriv (u i) + v′) :
    ∃ (w : F[X]) (e : ι → F) (γ : F), (∀ i ∈ s, e i ≠ 0) ∧ γ′ = 0 ∧
      G = dl N M w + M * C (∑ i ∈ s, c i * logDeriv (e i)) + C γ * Λ₀ := by
  classical
  have hinj : Function.Injective φ := IsFractionRing.injective F[X] K
  -- `v` is a polynomial
  have hreg : ∀ (p : F[X]) (_ : p.Monic) (hp : Irreducible p), v ∈ regularAt K p hp.prime := by
    intro p _ hp
    by_cases hn : p ∣ p′
    · have hpP : p ∣ P := dvd_of_darboux N M P η hcop hhom hP hp (by rw [← hD p]; exact hn)
      refine regular_special N M P η hD hcop hhom hP hP0 hp hpP v ?_
      have hv' : v′ = φ G - ∑ i ∈ s, φ (C (c i)) * logDeriv (u i) := by rw [h]; ring
      rw [hv']
      refine sub_mem (algebraMap_mem_regularAt _ _) (sum_mem fun i hi ↦
        mul_mem (algebraMap_mem_regularAt _ _) ?_)
      obtain ⟨n, hn'⟩ := logDeriv_sub_mem_regularAt hp.prime (hu i hi)
      obtain ⟨Λ', hΛ'⟩ := hn
      have hφp : φ p ≠ 0 := (map_ne_zero_iff _ hinj).mpr hp.ne_zero
      have e1 : φ p′ / φ p = φ Λ' := by rw [hΛ', map_mul, mul_div_cancel_left₀ _ hφp]
      have e2 : logDeriv (u i) = (logDeriv (u i) - n * (φ p′ / φ p)) + n * φ Λ' := by
        rw [e1]; ring
      rw [e2]
      exact add_mem hn' (mul_mem (intCast_mem _ _) (algebraMap_mem_regularAt _ _))
    · exact mem_regularAt_of_liouville_eq hp.prime hn (not_dvd_natCast_polynomial hp.prime) s
        (fun i ↦ φ (C (c i))) u v (φ G) (fun i _ ↦ algebraMap_mem_regularAt _ _) hu
        (algebraMap_mem_regularAt _ _) h
  obtain ⟨w, rfl⟩ := exists_polynomial_of_regularAt v hreg
  -- the logarithmic derivatives
  have he : ∀ i, ∃ (e : F) (n : F[X] →₀ ℤ), u i ≠ 0 → (e ≠ 0 ∧
      (∀ q ∈ n.support, q.Monic ∧ Irreducible q) ∧
      logDeriv (u i) = φ (M * C (logDeriv e)) + n.sum fun q k ↦ (k : K) * (φ q′ / φ q)) :=
    fun i ↦ by
      by_cases hi : u i = 0
      · exact ⟨1, 0, fun h ↦ absurd hi h⟩
      · obtain ⟨e, n, h1, h2, h3⟩ := logDeriv_frac (K := K) N M hD (u i) hi
        exact ⟨e, n, fun _ ↦ ⟨h1, h2, h3⟩⟩
  choose e n hen using he
  set S : Finset F[X] := s.biUnion fun i ↦ (n i).support with hS
  set Dq : F[X] → F := fun q ↦ ∑ i ∈ s, c i * ((n i q : ℤ) : F) with hDq
  have hSprop : ∀ q ∈ S, q.Monic ∧ Irreducible q := by
    intro q hq
    obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp hq
    exact (hen i (hu i hi)).2.1 q hqi
  have hsum : ∑ i ∈ s, φ (C (c i)) * logDeriv (u i) =
      φ (M * C (∑ i ∈ s, c i * logDeriv (e i))) + ∑ q ∈ S, φ (C (Dq q)) * (φ q′ / φ q) := by
    have h1 : ∀ i ∈ s, φ (C (c i)) * logDeriv (u i) =
        φ (M * C (c i * logDeriv (e i))) + ∑ q ∈ S, φ (C (c i * ((n i q : ℤ) : F))) * (φ q′ / φ q) := by
      intro i hi
      rw [(hen i (hu i hi)).2.2, mul_add, Finsupp.sum, Finset.mul_sum]
      congr 1
      · rw [← map_mul, C_mul]; congr 1; ring
      · rw [Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i ↦ (n i).support) hi)
          (fun q _ hq ↦ by
            rw [Finsupp.notMem_support_iff.mp hq]; simp)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [C_mul, map_mul, map_intCast (C : F →+* F[X]), map_intCast φ]
        ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · rw [← map_sum, ← Finset.mul_sum, ← map_sum]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_mul, hDq, map_sum, map_sum]
  -- the residues at the normal primes vanish
  set G₁ : F[X] := G - w′ - M * C (∑ i ∈ s, c i * logDeriv (e i)) with hG₁
  have hG₁e : φ G₁ = ∑ q ∈ S, φ (C (Dq q)) * (φ q′ / φ q) := by
    rw [hG₁, map_sub, map_sub, h, hsum, deriv_algebraMap]; ring
  have hnorm : ∀ q ∈ S, q ≠ q₀ → Dq q = 0 := by
    intro q hq hne
    obtain ⟨hqm, hqi⟩ := hSprop q hq
    by_contra hD0
    have hnq : ¬q ∣ q′ := fun hdv ↦
      hne (hsing q hqm hqi (dvd_of_darboux N M P η hcop hhom hP hqi (by rw [← hD q]; exact hdv)))
    have hreg' : φ (C (Dq q)) * (φ q′ / φ q) ∈ regularAt K q hqi.prime := by
      have e1 : φ (C (Dq q)) * (φ q′ / φ q) = φ G₁ - ∑ q' ∈ S.erase q, φ (C (Dq q')) * (φ q'′ / φ q') := by
        rw [hG₁e, ← Finset.add_sum_erase S _ hq]; ring
      rw [e1]
      refine sub_mem (algebraMap_mem_regularAt _ _) (sum_mem fun q' hq' ↦
        mul_mem (algebraMap_mem_regularAt _ _) ?_)
      obtain ⟨hne', hq'S⟩ := Finset.mem_erase.mp hq'
      obtain ⟨hq'm, hq'i⟩ := hSprop q' hq'S
      have hnd : ¬q ∣ q' := fun hdv ↦
        hne' (eq_of_monic_of_associated hq'm hqm (hqi.associated_of_dvd hq'i hdv).symm)
      exact ⟨q'′, q', hnd, div_mul_cancel₀ _ ((map_ne_zero_iff _ hinj).mpr hq'i.ne_zero)⟩
    have htq : φ q′ / φ q ∈ regularAt K q hqi.prime := by
      have e2 : φ q′ / φ q = φ (C (Dq q)⁻¹) * (φ (C (Dq q)) * (φ q′ / φ q)) := by
        rw [← mul_assoc, ← map_mul, ← C_mul, inv_mul_cancel₀ hD0, C_1, map_one, one_mul]
      rw [e2]
      exact mul_mem (algebraMap_mem_regularAt _ _) hreg'
    obtain ⟨a, b, hb, hab⟩ := htq
    have hφq : φ q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hqi.ne_zero
    have e3 : q′ * b = a * q := by
      apply hinj
      rw [map_mul, map_mul, ← hab]
      field_simp
    exact hnq ((hqi.prime.dvd_or_dvd ⟨a, by rw [e3]; ring⟩).resolve_right hb)
  have hq₀t : φ (C (Dq q₀)) * (φ q₀′ / φ q₀) = φ (C (Dq q₀) * Λ₀) := by
    rw [hD q₀, hΛ, map_mul, map_mul,
      mul_div_cancel_left₀ _ ((map_ne_zero_iff _ hinj).mpr hq₀0)]
  have hfin : G₁ = C (Dq q₀) * Λ₀ := by
    apply hinj
    rw [hG₁e, ← hq₀t]
    refine Finset.sum_eq_single q₀ (fun q hq hne ↦ by rw [hnorm q hq hne, C_0, map_zero, zero_mul])
      (fun hq₀S ↦ ?_)
    have : Dq q₀ = 0 := by
      rw [hDq]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have : n i q₀ = 0 := by
        by_contra h0
        exact hq₀S (Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr h0⟩)
      rw [this]; simp
    rw [this, C_0, map_zero, zero_mul]
  refine ⟨w, e, Dq q₀, fun i hi ↦ (hen i (hu i hi)).1, ?_, ?_⟩
  · rw [hDq, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Derivation.leibniz, hc i hi]
    simp
  · rw [← hD w]
    linear_combination hfin

end Frac

end Th233

open Th233 in
/-- **A Liouville form on a curve `P(θ) = t` over an exponential, read in `θ`.** Let `θ` be
transcendental over `F` with `θ′ M(θ) = N(θ)` (`N`, `M` coprime), `P(θ)′ = η P(θ)` where
`y′ = j η y` has no solution in `F` (`j ≥ 1`), and `P = p q₀^μ` with `q₀` monic irreducible (a
single place above `t = 0`). If `Fp(θ) = ∑ cᵢ uᵢ′/uᵢ + v′` with `uᵢ, v ∈ F(θ)` and constants
`cᵢ ∈ F`, then there are a polynomial `w`, `eᵢ ∈ F` and a constant `γ` with
`M Fp = Δ w + M (∑ cᵢ eᵢ′/eᵢ + γ (η − p′/p)/μ)`. -/
theorem theta_liouville {F L : Type*} [Field F] [CharZero F] [Differential F] [Field L]
    [Differential L] [Algebra F L] [DifferentialAlgebra F L]
    (θ : L) (hθ : Transcendental F θ) (N M P q₀ : F[X]) (η p : F) (μ : ℕ)
    (hcop : IsCoprime N M) (hθ' : θ′ * aeval θ M = aeval θ N)
    (ht : (aeval θ P)′ = algebraMap F L η * aeval θ P)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (hPq : P = C p * q₀ ^ μ) (hp : p ≠ 0) (hμ : μ ≠ 0) (hq₀ : Irreducible q₀) (hq₀m : q₀.Monic)
    {ι : Type*} (s : Finset ι) (c : ι → F) (hc : ∀ i ∈ s, (c i)′ = 0) (u : ι → L)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ F⟮θ⟯) (v : L) (hv : v ∈ F⟮θ⟯)
    (Fp : F[X]) (h : aeval θ Fp = ∑ i ∈ s, algebraMap F L (c i) * logDeriv (u i) + v′) :
    ∃ (w : F[X]) (e : ι → F) (γ : F), (∀ i ∈ s, e i ≠ 0) ∧ γ′ = 0 ∧
      M * Fp = dl N M w +
        M * C (∑ i ∈ s, c i * logDeriv (e i) + γ * ((η - logDeriv p) / (μ : F))) := by
  classical
  have hinj : Function.Injective (aeval θ : F[X] → L) := transcendental_iff_injective.mp hθ
  have hMθ : aeval θ M ≠ 0 := by
    intro h0
    have hM0 : M = 0 := hinj (by rw [h0, map_zero])
    have hN0 : N = 0 := hinj (by rw [← hθ', h0, mul_zero, map_zero])
    rw [hM0, hN0] at hcop
    exact not_isUnit_zero (isCoprime_zero_left.mp hcop)
  have hdlθ : ∀ g : F[X], aeval θ (dl N M g) = aeval θ M * (aeval θ g)′ := fun g ↦ by
    rw [dl_apply, map_add, map_mul, map_mul, deriv_aeval_eq, ← hθ']; ring
  have hP : dl N M P = C η * M * P := by
    apply hinj
    rw [hdlθ, ht, map_mul, map_mul, aeval_C]; ring
  have hμF : (μ : F) ≠ 0 := by exact_mod_cast hμ
  have hq0 : q₀ ≠ 0 := hq₀.ne_zero
  have hP0 : P ≠ 0 := by
    rw [hPq]; exact mul_ne_zero (C_ne_zero.mpr hp) (pow_ne_zero _ hq0)
  have hΛ : dl N M q₀ = q₀ * (M * C ((η - logDeriv p) / (μ : F))) := by
    obtain ⟨k, rfl⟩ : ∃ k, μ = k + 1 := ⟨μ - 1, by omega⟩
    have e1 : dl N M P = C p * (C ((k + 1 : ℕ) : F) * q₀ ^ k * dl N M q₀) +
        q₀ ^ (k + 1) * (M * C p′) := by
      rw [hPq, Derivation.leibniz, Derivation.leibniz_pow, dl_C]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      have : ((k + 1 : ℕ) : F[X]) = C ((k + 1 : ℕ) : F) := by rw [← C_eq_natCast]
      rw [this]
      ring
    have e2 : q₀ ^ k * (C (p * ((k + 1 : ℕ) : F)) * dl N M q₀) =
        q₀ ^ k * (q₀ * (M * C (η * p - p′))) := by
      have := e1.symm.trans (hP.trans (by rw [hPq]))
      rw [C_mul, C_sub, C_mul]
      linear_combination this
    have e3 := mul_left_cancel₀ (pow_ne_zero k hq0) e2
    have hpk : p * ((k + 1 : ℕ) : F) ≠ 0 := mul_ne_zero hp hμF
    have e4 : dl N M q₀ = C (p * ((k + 1 : ℕ) : F))⁻¹ * (C (p * ((k + 1 : ℕ) : F)) * dl N M q₀) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hpk, C_1, one_mul]
    rw [e4, e3]
    have e5 : (η - logDeriv p) / ((k + 1 : ℕ) : F) = (p * ((k + 1 : ℕ) : F))⁻¹ * (η * p - p′) := by
      rw [logDeriv]; field_simp
    rw [e5, C_mul]
    ring
  have hsing : ∀ q : F[X], q.Monic → Irreducible q → q ∣ P → q = q₀ := by
    intro q hqm hqi hqP
    rw [hPq] at hqP
    rcases hqi.prime.dvd_or_dvd hqP with h1 | h1
    · exact absurd (isUnit_of_dvd_unit h1 (isUnit_C.mpr (IsUnit.mk0 _ hp))) hqi.not_isUnit
    · exact eq_of_monic_of_associated hqm hq₀m
        (hqi.associated_of_dvd hq₀ (hqi.prime.dvd_of_dvd_pow h1))
  -- the fraction field `F(θ)` with the derivation `Δ`
  let : Algebra F[X] F⟮θ⟯ := algebraAdjoinSimple (F := F) θ
  have hFR : IsFractionRing F[X] F⟮θ⟯ := isFractionRing_adjoin_simple θ hθ
  let : Differential F[X] := ⟨dl N M⟩
  let : Differential F⟮θ⟯ := ofFractionRing F[X] F⟮θ⟯
  have : DifferentialAlgebra F[X] F⟮θ⟯ := differentialAlgebra_ofFractionRing F[X] F⟮θ⟯
  have hφ : ∀ g : F[X], ((algebraMap F[X] F⟮θ⟯ g : F⟮θ⟯) : L) = aeval θ g :=
    algebraMap_adjoinSimple θ
  have hcoe : ∀ z : F⟮θ⟯, ((z′ : F⟮θ⟯) : L) = aeval θ M * ((z : L))′ := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := F[X]) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbθ : aeval θ b ≠ 0 := fun h0 ↦ hb0 (hinj (by rw [h0, map_zero]))
    rw [ofFractionRing_deriv_div F[X] F⟮θ⟯ a b hb0]
    simp only [IntermediateField.coe_div, IntermediateField.coe_pow, hφ]
    change aeval θ (dl N M a * b - a * dl N M b) / aeval θ b ^ 2 = _
    rw [map_sub, map_mul, map_mul, hdlθ, hdlθ, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  set U : ι → F⟮θ⟯ := fun i ↦ if hi : i ∈ s then ⟨u i, (hu i hi).2⟩ else 1 with hU
  have hU0 : ∀ i ∈ s, U i ≠ 0 := fun i hi h0 ↦ by
    have := congrArg (fun z : F⟮θ⟯ ↦ (z : L)) h0
    simp only [hU, dite_true, hi] at this
    exact (hu i hi).1 this
  have hUc : ∀ i ∈ s, ((U i : F⟮θ⟯) : L) = u i := fun i hi ↦ by simp only [hU, dite_true, hi]
  have hid : algebraMap F[X] F⟮θ⟯ (M * Fp) =
      ∑ i ∈ s, algebraMap F[X] F⟮θ⟯ (C (c i)) * logDeriv (U i) + (⟨v, hv⟩ : F⟮θ⟯)′ := by
    apply Subtype.ext
    rw [hφ, IntermediateField.coe_add, AddSubmonoidClass.coe_finsetSum, hcoe, map_mul, h,
      mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [IntermediateField.coe_mul, hφ, aeval_C]
    unfold logDeriv
    rw [IntermediateField.coe_div, hcoe, hUc i hi]
    ring
  obtain ⟨w, e, γ, he, hγ, hG⟩ := liouville_theta (K := F⟮θ⟯) N M P η (fun _ ↦ rfl) hcop hhom hP
    hP0 q₀ _ hq0 hsing hΛ s c hc U hU0 ⟨v, hv⟩ (M * Fp) hid
  refine ⟨w, e, γ, he, hγ, ?_⟩
  rw [hG, C_add, C_mul]
  ring

end Differential
