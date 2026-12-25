import RischTragerBronstein.Mixed.ThetaStruct233

/-!
# (a241) Liouville forms in the variable `θ`: several places above `t = 0`

The setting of `Mixed/ThetaStruct233.lean`: `θ` transcendental over `F` with `θ′ = N(θ)/M(θ)`,
`Δ = M · D` the derivation `dl N M` of `F[X]`. There the Liouville form was proved for a single
special prime (a prime `q ∣ Δ q`, a place above `t = 0`). Here for a finite family `q_j`
(`j ∈ T`) of them:

* `regular_of_poly`: at a special prime `q` (`Δ q = q Λ`), `Δ v` regular implies `v` regular, from
  the statement on polynomials that `q` divides no `Δa · b − a (m Λ b + Δ b)` (`q ∤ a b`,
  `m ≥ 1`);
* `poly_special`: that statement when `q ∣ P`, `Δ P = η M P` (`t = P(θ)` an exponential over `F`);
* **`liouville_theta_multi`**: `G = ∑ cᵢ Δuᵢ/uᵢ + Δ v` with `G` a polynomial gives
  `G = Δ w + M ∑ cᵢ eᵢ′/eᵢ + ∑_j γ_j Λ_j` with `w` a polynomial, `eᵢ ∈ F` and constants `γ_j`;
* **`theta_liouville_multi`**: the statement in an ambient differential field;
* `sing_of_dvd`: the special primes are the `q_j` when every monic prime factor of `P` is one of
  them;
* `rde_of_formE`, `const_of_formE`: the coefficients of `w` from the top down, a remainder `E`
  of degree at most `ν = deg M` allowed.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Differential

namespace Th241

open Th233

section Deg

variable {F : Type*} [Field F] [CharZero F] [Differential F] (N M : F[X]) (ν : ℕ)
  (P : F[X]) (η : F)

/-- **The Risch equation of the coefficient of `θⁱ`**, with a remainder `E` of degree at most
`ν`: if `MFp = Δ w + E` and `MFp − Δ W` has degree at most `ν + i` (`i ≥ 1`), then
`m_ν b′ + i n_{ν+1} b = [X^{ν+i}](MFp − Δ W)` has a solution in `F`. -/
theorem rde_of_formE (hM : M.natDegree ≤ ν) (hN : N.natDegree ≤ ν + 1) (hMν : M.coeff ν ≠ 0)
    (hP : dl N M P = C η * M * P) (hPd : 1 ≤ P.natDegree)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (MFp W w E : F[X]) (hE : E.natDegree ≤ ν) (hform : MFp = dl N M w + E) (i : ℕ) (hi : 1 ≤ i)
    (hdeg : (MFp - dl N M W).natDegree ≤ ν + i) :
    ∃ b : F, M.coeff ν * b′ + N.coeff (ν + 1) * ((i : F) * b) =
      (MFp - dl N M W).coeff (ν + i) := by
  have hu : dl N M (w - W) = (MFp - dl N M W) - E := by
    rw [map_sub, hform]; ring
  have hud : (dl N M (w - W)).natDegree ≤ ν + i := by
    rw [hu]
    exact (natDegree_sub_le _ _).trans (max_le hdeg (hE.trans (by omega)))
  have hle := natDegree_le_of_dl N M ν P η hM hN hMν hP hPd hhom _ i hud
  refine ⟨(w - W).coeff i, ?_⟩
  rw [← coeff_dl_top N M ν hM hN (w - W) i hi hle, hu, coeff_sub,
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hE (by omega)), sub_zero]

/-- **The part of degree at most `ν`**: if `MFp = Δ w + E` and `MFp − Δ W` has degree at most
`ν`, it is `M b₀′ + E` for some `b₀ ∈ F`. -/
theorem const_of_formE (hM : M.natDegree ≤ ν) (hN : N.natDegree ≤ ν + 1) (hMν : M.coeff ν ≠ 0)
    (hP : dl N M P = C η * M * P) (hPd : 1 ≤ P.natDegree)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (MFp W w E : F[X]) (hE : E.natDegree ≤ ν) (hform : MFp = dl N M w + E)
    (hdeg : (MFp - dl N M W).natDegree ≤ ν) :
    ∃ b₀ : F, MFp - dl N M W = M * C b₀′ + E := by
  have hu : dl N M (w - W) = (MFp - dl N M W) - E := by
    rw [map_sub, hform]; ring
  have hud : (dl N M (w - W)).natDegree ≤ ν + 0 := by
    rw [hu, add_zero]
    exact (natDegree_sub_le _ _).trans (max_le hdeg hE)
  have hle := natDegree_le_of_dl N M ν P η hM hN hMν hP hPd hhom _ 0 hud
  refine ⟨(w - W).coeff 0, ?_⟩
  have h1 := congrArg (dl N M) (eq_C_of_natDegree_le_zero hle)
  rw [dl_C, hu] at h1
  linear_combination h1

end Deg

section Poly

variable {F : Type*} [Field F] [CharZero F] [Differential F]

/-- **At a prime `q ∣ P`** (`Δ P = η M P`, `Δ q = q Λ`): `q` divides no
`Δa · b − a (m Λ b + Δ b)` with `q ∤ a`, `q ∤ b`, `m ≥ 1`. -/
theorem poly_special (N M P : F[X]) (η : F) (hcop : IsCoprime N M)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (hP : dl N M P = C η * M * P) (hP0 : P ≠ 0) {q : F[X]} (hq : Irreducible q) (hqP : q ∣ P)
    (Λ : F[X]) (hΛ : dl N M q = q * Λ) (m : ℕ) (hm1 : m ≠ 0) (a b : F[X]) (ha : ¬q ∣ a)
    (hb : ¬q ∣ b) : ¬q ∣ (dl N M a * b - a * (C (m : F) * Λ * b + dl N M b)) := by
  intro hW
  obtain ⟨k, R, Λ', hR, hPe, hΛ', hRΛ⟩ := special_decomp N M P η hP hP0 hq hqP
  have hΛΛ : Λ' = Λ := mul_left_cancel₀ hq.ne_zero (hΛ'.symm.trans hΛ)
  subst hΛΛ
  obtain ⟨α, hα⟩ : ∃ α : AlgebraicClosure F, aeval α q = 0 :=
    IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) q (degree_pos_of_irreducible hq).ne'
  have hr := root_deriv N M hq ⟨Λ', hΛ'⟩ α hα
  have hMα := aeval_M_ne N M hcop α hr
  have haα : aeval α a ≠ 0 := fun h0 ↦ ha (dvd_of_root hq α hα a h0)
  have hbα : aeval α b ≠ 0 := fun h0 ↦ hb (dvd_of_root hq α hα b h0)
  have hRα : aeval α R ≠ 0 := fun h0 ↦ hR (dvd_of_root hq α hα R h0)
  obtain ⟨z, hz⟩ := hW
  have E1 : aeval α (dl N M a * b - a * (C (m : F) * Λ' * b + dl N M b)) = 0 := by
    rw [hz, map_mul, hα, zero_mul]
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
      algebraMap F (AlgebraicClosure F) (m : F) * aeval α Λ' := by
    apply mul_right_cancel₀ (mul_ne_zero haα hbα)
    linear_combination E1
  have H2 : aeval α M * logDeriv (aeval α R) +
      algebraMap F (AlgebraicClosure F) ((k : F) + 1) * aeval α Λ' =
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

/-- **The special primes are among the `q_j`** when every monic prime factor of `P` is one of
them (`Δ P = η M P`). -/
theorem sing_of_dvd (N M P : F[X]) (η : F) (hcop : IsCoprime N M)
    (hhom : ∀ j : ℕ, j ≠ 0 → ∀ y : F, y′ = (j : F) * η * y → y = 0)
    (hP : dl N M P = C η * M * P) {κ : Type*} (T : Finset κ) (qf : κ → F[X])
    (hfac : ∀ q : F[X], q.Monic → Irreducible q → q ∣ P → ∃ j ∈ T, q = qf j) :
    ∀ q : F[X], q.Monic → Irreducible q → q ∣ dl N M q → ∃ j ∈ T, q = qf j :=
  fun q hqm hqi hdv ↦ hfac q hqm hqi (dvd_of_darboux N M P η hcop hhom hP hqi hdv)

end Poly

section Frac

variable {F K : Type*} [Field F] [CharZero F] [Differential F] [Differential F[X]] [Field K]
  [Algebra F[X] K] [IsFractionRing F[X] K] [Differential K] [DifferentialAlgebra F[X] K]

local notation "φ" => algebraMap F[X] K

variable (N M : F[X]) (hD : ∀ g : F[X], g′ = dl N M g)

include hD in
/-- **No pole at a special prime**, from the statement on polynomials: if `Δ q = q Λ` and `q`
divides no `Δa · b − a (m Λ b + Δ b)` (`q ∤ a`, `q ∤ b`, `m ≥ 1`), then `Δ v` regular at `q`
implies `v` regular at `q`. -/
theorem regular_of_poly {q Λ : F[X]} (hq : Irreducible q) (hΛ : dl N M q = q * Λ)
    (hpoly : ∀ m : ℕ, m ≠ 0 → ∀ a b : F[X], ¬q ∣ a → ¬q ∣ b →
      ¬q ∣ (dl N M a * b - a * (C (m : F) * Λ * b + dl N M b)))
    (v : K) (hv : v′ ∈ regularAt K q hq.prime) : v ∈ regularAt K q hq.prime := by
  classical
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
  rw [hD a, hD b] at hW
  exact hpoly m hm1 a b ha hb hW

include hD in
/-- **The Liouville form in `θ`, several special primes**: in `G = ∑ cᵢ Δuᵢ/uᵢ + Δv` with `G` a
polynomial, the special primes among the `q_j` (`j ∈ T`, `Δ q_j = q_j Λ_j`) and no pole of an
integral at them (`hreg`), `v` is a polynomial `w` and
`G = Δ w + M ∑ cᵢ eᵢ′/eᵢ + ∑_j γ_j Λ_j` with constants `γ_j`. -/
theorem liouville_theta_multi
    (hreg : ∀ (p : F[X]) (hp : Irreducible p), p.Monic → p ∣ p′ → ∀ v : K,
      v′ ∈ regularAt K p hp.prime → v ∈ regularAt K p hp.prime)
    {κ : Type*} (T : Finset κ) (qf Λ : κ → F[X]) (hq0 : ∀ j ∈ T, qf j ≠ 0)
    (hqinj : ∀ j ∈ T, ∀ j' ∈ T, qf j = qf j' → j = j')
    (hsing : ∀ q : F[X], q.Monic → Irreducible q → q ∣ q′ → ∃ j ∈ T, q = qf j)
    (hΛ : ∀ j ∈ T, dl N M (qf j) = qf j * Λ j)
    {ι : Type*} (s : Finset ι) (c : ι → F) (hc : ∀ i ∈ s, (c i)′ = 0) (u : ι → K)
    (hu : ∀ i ∈ s, u i ≠ 0) (v : K) (G : F[X])
    (h : φ G = ∑ i ∈ s, φ (C (c i)) * logDeriv (u i) + v′) :
    ∃ (w : F[X]) (e : ι → F) (γ : κ → F), (∀ i ∈ s, e i ≠ 0) ∧ (∀ j, (γ j)′ = 0) ∧
      G = dl N M w + M * C (∑ i ∈ s, c i * logDeriv (e i)) + ∑ j ∈ T, C (γ j) * Λ j := by
  classical
  have hinj : Function.Injective φ := IsFractionRing.injective F[X] K
  -- `v` is a polynomial
  have hregv : ∀ (p : F[X]) (_ : p.Monic) (hp : Irreducible p), v ∈ regularAt K p hp.prime := by
    intro p hpm hp
    by_cases hn : p ∣ p′
    · refine hreg p hp hpm hn v ?_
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
  obtain ⟨w, rfl⟩ := exists_polynomial_of_regularAt v hregv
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
  have hnorm : ∀ q ∈ S, (∀ j ∈ T, q ≠ qf j) → Dq q = 0 := by
    intro q hq hne
    obtain ⟨hqm, hqi⟩ := hSprop q hq
    by_contra hD0
    have hnq : ¬q ∣ q′ := fun hdv ↦ by
      obtain ⟨j, hj, hqj⟩ := hsing q hqm hqi hdv
      exact hne j hj hqj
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
  have hDq0 : ∀ q : F[X], q ∉ S → Dq q = 0 := by
    intro q hqS
    rw [hDq]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have : n i q = 0 := by
      by_contra h0
      exact hqS (Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr h0⟩)
    rw [this]; simp
  have hterm : ∀ j ∈ T, φ (C (Dq (qf j))) * (φ (qf j)′ / φ (qf j)) =
      φ (C (Dq (qf j)) * Λ j) := by
    intro j hj
    rw [hD (qf j), hΛ j hj, map_mul, map_mul,
      mul_div_cancel_left₀ _ ((map_ne_zero_iff _ hinj).mpr (hq0 j hj))]
  have hfin : φ G₁ = ∑ j ∈ T, φ (C (Dq (qf j)) * Λ j) := by
    have h1 : ∑ j ∈ T, φ (C (Dq (qf j)) * Λ j) =
        ∑ q ∈ T.image qf, φ (C (Dq q)) * (φ q′ / φ q) := by
      rw [Finset.sum_image (fun j hj j' hj' hjj ↦ hqinj j hj j' hj' hjj)]
      exact (Finset.sum_congr rfl hterm).symm
    have h2 : ∑ q ∈ S, φ (C (Dq q)) * (φ q′ / φ q) =
        ∑ q ∈ S ∪ T.image qf, φ (C (Dq q)) * (φ q′ / φ q) :=
      Finset.sum_subset Finset.subset_union_left fun q _ hq ↦ by
        rw [hDq0 q hq, C_0, map_zero, zero_mul]
    have h3 : ∑ q ∈ T.image qf, φ (C (Dq q)) * (φ q′ / φ q) =
        ∑ q ∈ S ∪ T.image qf, φ (C (Dq q)) * (φ q′ / φ q) :=
      Finset.sum_subset Finset.subset_union_right fun q hqU hq ↦ by
        have hqS : q ∈ S := (Finset.mem_union.mp hqU).resolve_right hq
        rw [hnorm q hqS (fun j hj hqj ↦ hq (Finset.mem_image.mpr ⟨j, hj, hqj.symm⟩)), C_0,
          map_zero, zero_mul]
    rw [hG₁e, h2, ← h3, ← h1]
  have hfin' : G₁ = ∑ j ∈ T, C (Dq (qf j)) * Λ j := by
    apply hinj
    rw [hfin, map_sum]
  refine ⟨w, e, fun j ↦ Dq (qf j), fun i hi ↦ (hen i (hu i hi)).1, fun j ↦ ?_, ?_⟩
  · show (Dq (qf j))′ = 0
    rw [hDq, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Derivation.leibniz, hc i hi]
    simp
  · rw [← hD w]
    linear_combination hfin'

end Frac

end Th241

open Th233 Th241 in
/-- **A Liouville form on a curve `P(θ) = t` over an exponential, read in `θ`, several places
above `t = 0`.** Let `θ` be transcendental over `F` with `θ′ M(θ) = N(θ)` (`N`, `M` coprime), and
`q_j` (`j ∈ T`) distinct irreducible polynomials with `Δ q_j = q_j Λ_j`, among which are all the
monic primes `q ∣ Δ q`, and at which no integral has a pole (`hpoly`, see `Th241.poly_special`).
If `Fp(θ) = ∑ cᵢ uᵢ′/uᵢ + v′` with `uᵢ, v ∈ F(θ)` and constants `cᵢ ∈ F`, then there are a
polynomial `w`, `eᵢ ∈ F` and constants `γ_j` with
`M Fp = Δ w + M ∑ cᵢ eᵢ′/eᵢ + ∑_j γ_j Λ_j`. -/
theorem theta_liouville_multi {F L : Type*} [Field F] [CharZero F] [Differential F] [Field L]
    [Differential L] [Algebra F L] [DifferentialAlgebra F L]
    (θ : L) (hθ : Transcendental F θ) (N M : F[X])
    (hcop : IsCoprime N M) (hθ' : θ′ * aeval θ M = aeval θ N)
    {κ : Type*} (T : Finset κ) (qf Λ : κ → F[X])
    (hqi : ∀ j ∈ T, Irreducible (qf j))
    (hqinj : ∀ j ∈ T, ∀ j' ∈ T, qf j = qf j' → j = j')
    (hsing : ∀ q : F[X], q.Monic → Irreducible q → q ∣ dl N M q → ∃ j ∈ T, q = qf j)
    (hΛ : ∀ j ∈ T, dl N M (qf j) = qf j * Λ j)
    (hpoly : ∀ j ∈ T, ∀ m : ℕ, m ≠ 0 → ∀ a b : F[X], ¬qf j ∣ a → ¬qf j ∣ b →
      ¬qf j ∣ (dl N M a * b - a * (C (m : F) * Λ j * b + dl N M b)))
    {ι : Type*} (s : Finset ι) (c : ι → F) (hc : ∀ i ∈ s, (c i)′ = 0) (u : ι → L)
    (hu : ∀ i ∈ s, u i ≠ 0 ∧ u i ∈ F⟮θ⟯) (v : L) (hv : v ∈ F⟮θ⟯)
    (Fp : F[X]) (h : aeval θ Fp = ∑ i ∈ s, algebraMap F L (c i) * logDeriv (u i) + v′) :
    ∃ (w : F[X]) (e : ι → F) (γ : κ → F), (∀ i ∈ s, e i ≠ 0) ∧ (∀ j, (γ j)′ = 0) ∧
      M * Fp = dl N M w + M * C (∑ i ∈ s, c i * logDeriv (e i)) + ∑ j ∈ T, C (γ j) * Λ j := by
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
  have hreg : ∀ (p : F[X]) (hp : Irreducible p), p.Monic → p ∣ p′ → ∀ v : F⟮θ⟯,
      v′ ∈ regularAt F⟮θ⟯ p hp.prime → v ∈ regularAt F⟮θ⟯ p hp.prime := by
    intro p hp hpm hn v' hv'
    obtain ⟨j, hj, hpj⟩ := hsing p hpm hp hn
    subst hpj
    exact regular_of_poly (K := F⟮θ⟯) N M (fun _ ↦ rfl) hp (hΛ j hj) (hpoly j hj) v' hv'
  exact liouville_theta_multi (K := F⟮θ⟯) N M (fun _ ↦ rfl) hreg T qf Λ
    (fun j hj ↦ (hqi j hj).ne_zero) hqinj (fun q hqm hqi' hdv ↦ hsing q hqm hqi' hdv) hΛ
    s c hc U hU0 ⟨v, hv⟩ (M * Fp) hid

end Differential
