import RischTragerBronstein.Algebraic.SuperGcdDecide

/-!
# The residue at infinity of `R yʲ/p` when `n ∣ j deg p`, computed (a128)

On `yⁿ = p(x)`, `d = deg p`, the term `R yʲ/p` has, along the twisted expansion
`x = s⁻ⁿ`, `y = c s⁻ᵈ W(sⁿ)` (`Wⁿ = rev p`, `W(0) = λ`, `λⁿ = lc p`), the residue
`−n cʲ λʲ · [t^{q + 1 + deg R − d}] (rev R · (rev p)⁻¹ · Vʲ)` with `q = d j / n` and `V = W/λ`
(`Vⁿ = rev p / lc p`, `V(0) = 1`). `res_inf_zero` (`SuperGcdInf.lean`) covers `n ∤ d j` (the
coefficient lies off the lattice `n ℤ`); here the coefficient is read on truncations: `U` with
`rev p · U ≡ 1` and `V` with `lc p · Vⁿ ≡ rev p` modulo `Xᴹ` (`ps_pow_congr`: two `n`-th roots
with the same unit constant term agree modulo `Xᴹ`).

* `ps_pow_congr`, `ps_inv_congr`, `dil_coeff_mul`;
* **`res_inf_cert`**: the residue vanishes when the truncated coefficient does.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.haveILetI false

open Polynomial IntermediateField HahnSeries

namespace Differential

section PS

variable {K : Type*} [Field K]

/-- **`n`-th roots agree modulo `Xᴹ`**: `Aⁿ ≡ Bⁿ (mod Xᴹ)`, the same constant term `≠ 0`,
`n ≠ 0` in `K`. -/
lemma ps_pow_congr {n : ℕ} (hnK : (n : K) ≠ 0) {A B : PowerSeries K} {M : ℕ}
    (h : PowerSeries.X ^ M ∣ A ^ n - B ^ n)
    (h0 : PowerSeries.constantCoeff A = PowerSeries.constantCoeff B)
    (hB : PowerSeries.constantCoeff B ≠ 0) : PowerSeries.X ^ M ∣ A - B := by
  have hfac : A ^ n - B ^ n = (A - B) * ∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i) := by
    rw [← Commute.geom_sum₂_mul (Commute.all A B), mul_comm]
  have hsum0 : PowerSeries.constantCoeff (∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i)) =
      (n : K) * PowerSeries.constantCoeff B ^ (n - 1) := by
    rw [map_sum]
    simp only [map_mul, map_pow, h0]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [← pow_add, show i + (n - 1 - i) = n - 1 by
        have := Finset.mem_range.mp hi; omega]]
    simp
  set S := ∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i) with hS
  have hSc : PowerSeries.constantCoeff S ≠ 0 := by
    rw [hsum0]; exact mul_ne_zero hnK (pow_ne_zero _ hB)
  have e : A - B = (A ^ n - B ^ n) * S⁻¹ := by
    rw [hfac, mul_assoc, PowerSeries.mul_inv_cancel _ hSc, mul_one]
  rw [e]
  exact dvd_mul_of_dvd_left h _

/-- **The inverse modulo `Xᴹ`**: `P U ≡ 1` gives `U ≡ P⁻¹`. -/
lemma ps_inv_congr {P U : PowerSeries K} {M : ℕ} (hP : PowerSeries.constantCoeff P ≠ 0)
    (h : PowerSeries.X ^ M ∣ P * U - 1) : PowerSeries.X ^ M ∣ U - P⁻¹ := by
  have e : U - P⁻¹ = (P * U - 1) * P⁻¹ := by
    rw [sub_mul, one_mul, mul_comm P U, mul_assoc, PowerSeries.mul_inv_cancel _ hP, mul_one]
  rw [e]
  exact dvd_mul_of_dvd_left h _

/-- Coefficients below `M` of two series congruent modulo `Xᴹ` agree. -/
lemma coeff_eq_of_dvd {A B : PowerSeries K} {M k : ℕ} (h : PowerSeries.X ^ M ∣ A - B)
    (hk : k < M) : PowerSeries.coeff k A = PowerSeries.coeff k B := by
  have := (PowerSeries.X_pow_dvd_iff.mp h) k hk
  rwa [map_sub, sub_eq_zero] at this

/-- `t ↦ sⁿ` reads the coefficient of `tᵏ` at `s^{nk}`. -/
lemma dil_coeff_mul (n : ℕ) (hn : 0 < n) (F : LaurentSeries K) (k : ℤ) :
    (dil n hn F).coeff ((n : ℤ) * k) = F.coeff k := by
  rw [dil, embDomainRingHom_apply]
  exact embDomain_coeff (a := k)

end PS

namespace SuperData

variable {C L K : Type*} [Field C] [Field L] [Algebra C L] [Field K] [Algebra C K]

variable (S : SuperData C L)

/-- **The residue at infinity of `R yʲ/p` when `n ∣ d j`**, read on truncations: with
`d j = n q`, `rev p · U ≡ 1`, `V(0) = 1`, `lc p · Vⁿ ≡ rev p` modulo `Xᴹ`, it vanishes along every
twist when `R = 0`, when `q + 1 + deg R < d`, or when the coefficient of index
`q + 1 + deg R − d < M` of `rev R · U · Vʲ` does. -/
theorem res_inf_cert (c : K) (hc : c ^ S.n = 1) (W0 : PowerSeries K) (hW0 : S.WOK W0)
    (R : C[X]) (j q : ℕ) (hq : S.p.natDegree * j = S.n * q) (U V : K[X]) (M : ℕ)
    (hU : X ^ M ∣ S.p.reverse.map (algebraMap C K) * U - 1) (hV0 : V.coeff 0 = 1)
    (hV : X ^ M ∣ Polynomial.C (algebraMap C K S.p.leadingCoeff) * V ^ S.n -
      S.p.reverse.map (algebraMap C K))
    (hR : R = 0 ∨ q + 1 + R.natDegree < S.p.natDegree ∨
      (S.p.natDegree ≤ q + 1 + R.natDegree ∧ q + 1 + R.natDegree - S.p.natDegree < M ∧
        (R.reverse.map (algebraMap C K) * U * V ^ j).coeff
          (q + 1 + R.natDegree - S.p.natDegree) = 0)) :
    LaurentSeries.res (S.embT c hc W0 hW0 (S.polyX R * AdjoinSimple.gen C⟮S.x⟯ S.y ^ j *
      (S.polyX S.p)⁻¹) * single (-(S.n : ℤ) - 1) (-(S.n : K))) = 0 := by
  letI := algebraAdjoinSimple (F := C) S.x
  set G1 := S.embXG (infSub (K := K) 1) (infSub_injective 1 one_pos)
  have hX : ∀ P : C[X], S.embT c hc W0 hW0 (S.polyX P) =
      dil S.n S.hn (G1 (algebraMap C[X] C⟮S.x⟯ P)) := fun P ↦ by
    rw [polyX, embT_algebraMap, embXG_dil]
  rw [map_mul, map_mul, map_pow, map_inv₀, hX, hX, embT_gen, Yg, mul_pow, mul_pow, single_pow,
    one_pow, ← map_pow (dil S.n S.hn), ← map_pow, HahnSeries.C_apply, res_aux, ← map_inv₀,
    ← map_mul, ← map_mul, LaurentSeries.res]
  rw [show (-1 : ℤ) = ((S.p.natDegree : ℤ) * j + S.n) +
      (j • -(S.p.natDegree : ℤ) + (-(S.n : ℤ) - 1)) by rw [nsmul_eq_mul]; push_cast; ring,
    coeff_mul_single_add]
  rw [show ((S.p.natDegree : ℤ) * j + S.n) = (S.n : ℤ) * ((q : ℤ) + 1) by
    rw [show ((S.p.natDegree : ℤ) * j) = ((S.p.natDegree * j : ℕ) : ℤ) by push_cast; ring, hq];
    push_cast; ring, dil_coeff_mul]
  -- the polynomials as power series
  have hcoe : ∀ {A B : K[X]}, X ^ M ∣ A - B →
      PowerSeries.X ^ M ∣ (A : PowerSeries K) - (B : PowerSeries K) := fun {A B} h ↦ by
    have := map_dvd (Polynomial.coeToPowerSeries.ringHom (R := K)) h
    simpa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow] using this
  set PR : PowerSeries K := ((S.p.reverse.map (algebraMap C K) : K[X]) : PowerSeries K) with hPR
  have hPRc : PowerSeries.constantCoeff PR = algebraMap C K S.p.leadingCoeff := by
    have := infRev_const (K := K) 1 one_pos S.p
    rwa [pow_one, comp_X] at this
  have hlc0 : algebraMap C K S.p.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap C K).injective).mpr (leadingCoeff_ne_zero.mpr S.hsq.ne_zero)
  have hW0n : W0 ^ S.n = PR := by
    have := hW0; unfold WOK at this; rwa [pow_one, comp_X] at this
  set lam := PowerSeries.constantCoeff W0 with hlam
  have hlamn : lam ^ S.n = algebraMap C K S.p.leadingCoeff := by
    rw [hlam, ← map_pow, hW0n, hPRc]
  have hlam0 : lam ≠ 0 := fun h0 ↦ hlc0 (by rw [← hlamn, h0, zero_pow S.hn.ne'])
  set Bv : PowerSeries K := PowerSeries.C lam * (V : PowerSeries K) with hBv
  have hBvc : PowerSeries.constantCoeff Bv = lam := by
    rw [hBv, map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, hV0, mul_one]
  have hWB : PowerSeries.X ^ M ∣ W0 - Bv := by
    refine ps_pow_congr (S.hnK K) ?_ (by rw [hBvc]) (by rw [hBvc]; exact hlam0)
    have h1 := hcoe hV
    rw [hW0n, hBv, mul_pow, ← map_pow, hlamn]
    have e : PR - PowerSeries.C (algebraMap C K S.p.leadingCoeff) * (V : PowerSeries K) ^ S.n =
        -(((Polynomial.C (algebraMap C K S.p.leadingCoeff) * V ^ S.n : K[X]) : PowerSeries K) -
          PR) := by
      rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C]; ring
    rw [e]
    exact (dvd_neg).mpr h1
  have hUP : PowerSeries.X ^ M ∣ (U : PowerSeries K) - PR⁻¹ := by
    refine ps_inv_congr (by rw [hPRc]; exact hlc0) ?_
    have h1 := hcoe hU
    rw [Polynomial.coe_mul, Polynomial.coe_one] at h1
    exact h1
  -- the expansion of `R/p` at infinity
  have hG : ∀ P : C[X], G1 (algebraMap C[X] C⟮S.x⟯ P) = single (-(P.natDegree : ℤ)) 1 *
      ofPowerSeries ℤ K ((P.reverse.map (algebraMap C K) : K[X]) : PowerSeries K) := fun P ↦ by
    rw [S.embXG_algebraMap, infSub_eq 1 P, pow_one, comp_X]
    congr 2
    push_cast; ring
  set RR : PowerSeries K := ((R.reverse.map (algebraMap C K) : K[X]) : PowerSeries K) with hRR
  set d := S.p.natDegree with hd
  set r := R.natDegree with hr
  have hinv : (single (-(d : ℤ)) (1 : K) * ofPowerSeries ℤ K PR)⁻¹ =
      single (d : ℤ) 1 * ofPowerSeries ℤ K PR⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_mul_mul_comm, single_mul_single, ← map_mul, PowerSeries.mul_inv_cancel _
      (by rw [hPRc]; exact hlc0), neg_add_cancel]
    simp
  have hΦ : G1 (algebraMap C[X] C⟮S.x⟯ R) * ofPowerSeries ℤ K W0 ^ j *
      (G1 (algebraMap C[X] C⟮S.x⟯ S.p))⁻¹ =
      single ((d : ℤ) - r) 1 * ofPowerSeries ℤ K (RR * W0 ^ j * PR⁻¹) := by
    rw [hG, hG, hinv, map_mul, map_mul, map_pow]
    have e : single ((d : ℤ) - r) (1 : K) = single (-(r : ℤ)) 1 * single (d : ℤ) 1 := by
      rw [single_mul_single, one_mul]; congr 1; ring
    rw [e]
    ring
  rw [hΦ]
  rcases hR with h0 | hlt | ⟨hle, hk, hco⟩
  · subst h0
    simp [hRR]
  · rw [show ((q : ℤ) + 1) = ((q : ℤ) + 1 - (d - r)) + ((d : ℤ) - r) by ring,
      coeff_single_mul_add, LaurentSeries.coeff_ofPS, if_neg (by omega)]
    simp
  · rw [show ((q : ℤ) + 1) = (((q + 1 + r - d : ℕ) : ℤ)) + ((d : ℤ) - r) by omega,
      coeff_single_mul_add, LaurentSeries.coeff_ofPS, if_pos (by omega), Int.toNat_natCast]
    set k0 := q + 1 + r - d
    -- the truncations
    have hdiff : PowerSeries.X ^ M ∣ RR * W0 ^ j * PR⁻¹ - RR * Bv ^ j * (U : PowerSeries K) := by
      have e : RR * W0 ^ j * PR⁻¹ - RR * Bv ^ j * (U : PowerSeries K) =
          RR * (W0 ^ j - Bv ^ j) * PR⁻¹ - RR * Bv ^ j * ((U : PowerSeries K) - PR⁻¹) := by ring
      rw [e]
      refine dvd_sub ?_ ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hWB.trans (sub_dvd_pow_sub_pow _ _ _)) _) _
      · exact dvd_mul_of_dvd_right hUP _
    rw [coeff_eq_of_dvd hdiff hk]
    have e2 : RR * Bv ^ j * (U : PowerSeries K) = PowerSeries.C (lam ^ j) *
        (((R.reverse.map (algebraMap C K) * U * V ^ j : K[X])) : PowerSeries K) := by
      rw [hBv, hRR, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, mul_pow, map_pow]
      ring
    rw [e2, PowerSeries.coeff_C_mul, Polynomial.coeff_coe, hco]
    simp

/-- **The certificate at infinity**: `n ∤ d j` (`res_inf_zero`), or the truncations of
`res_inf_cert` over a field `F`. -/
def _root_.Differential.InfOK {F : Type*} [Field F] (n j : ℕ) (P R : F[X]) : Prop :=
  ¬ (n : ℤ) ∣ (P.natDegree : ℤ) * j ∨
    ∃ (q : ℕ) (U V : F[X]) (M : ℕ), P.natDegree * j = n * q ∧ X ^ M ∣ P.reverse * U - 1 ∧
      V.coeff 0 = 1 ∧ X ^ M ∣ Polynomial.C P.leadingCoeff * V ^ n - P.reverse ∧
      (R = 0 ∨ q + 1 + R.natDegree < P.natDegree ∨
        (P.natDegree ≤ q + 1 + R.natDegree ∧ q + 1 + R.natDegree - P.natDegree < M ∧
          (R.reverse * U * V ^ j).coeff (q + 1 + R.natDegree - P.natDegree) = 0))

omit [Algebra C L] [Algebra C K] in
lemma rev_map {F : Type*} [Field F] (f : F →+* C) (P : F[X]) :
    (P.map f).reverse = P.reverse.map f := by
  unfold Polynomial.reverse
  rw [natDegree_map_eq_of_injective f.injective, reflect_map]

/-- **The residues at infinity vanish** under `InfOK` (the curve and `R` over `F`). -/
theorem res_inf_zero_of {F : Type*} [Field F] (χ : F →+* C) (P R : F[X])
    (hP : S.p = P.map χ) {n j : ℕ} (hn : S.n = n) (h : InfOK n j P R) (c : K)
    (hc : c ^ S.n = 1) (W0 : PowerSeries K) (hW0 : S.WOK W0) :
    LaurentSeries.res (S.embT c hc W0 hW0 (S.polyX (R.map χ) * AdjoinSimple.gen C⟮S.x⟯ S.y ^ j *
      (S.polyX S.p)⁻¹) * single (-(S.n : ℤ) - 1) (-(S.n : K))) = 0 := by
  have hdeg : S.p.natDegree = P.natDegree := by rw [hP, natDegree_map_eq_of_injective χ.injective]
  rcases h with hnd | ⟨q, U, V, M, hq, hU, hV0, hV, hR⟩
  · refine S.res_inf_zero c hc W0 hW0 _ j ?_
    rw [hdeg, hn]; exact hnd
  · set ψ : F →+* K := (algebraMap C K).comp χ with hψ
    have hrev : S.p.reverse.map (algebraMap C K) = P.reverse.map ψ := by
      rw [hP, rev_map, Polynomial.map_map]
    have hdvd : ∀ A : F[X], X ^ M ∣ A → X ^ M ∣ A.map ψ := fun A hA ↦ by
      have := Polynomial.map_dvd ψ hA
      simpa using this
    refine S.res_inf_cert c hc W0 hW0 (R.map χ) j q (by rw [hdeg, hn, hq]) (U.map ψ) (V.map ψ) M
      ?_ ?_ ?_ ?_
    · rw [hrev]
      have := hdvd _ hU
      simpa [Polynomial.map_sub, Polynomial.map_mul] using this
    · rw [coeff_map, hV0, map_one]
    · rw [hrev, hP, leadingCoeff_map_of_injective χ.injective, hn]
      have := hdvd _ hV
      simpa [Polynomial.map_sub, Polynomial.map_mul, hψ] using this
    · have hRd : (R.map χ).natDegree = R.natDegree := natDegree_map_eq_of_injective χ.injective R
      rw [hRd, hdeg]
      rcases hR with h0 | hlt | ⟨hle, hk, hco⟩
      · left; rw [h0, Polynomial.map_zero]
      · right; left; exact hlt
      · right; right
        refine ⟨hle, hk, ?_⟩
        rw [rev_map, Polynomial.map_map, ← hψ, ← Polynomial.map_pow, ← Polynomial.map_mul,
          ← Polynomial.map_mul, coeff_map, hco, map_zero]

end SuperData

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

open SuperData CPoly

open Classical in
/-- **`super_decides_gen` with the residues at infinity certified** (`InfOK`) in place of
`n ∤ j deg p`. -/
theorem super_decides_genR (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    {F : Type*} [Field F] [DecidableEq F] [CharZero F] (ι : F →+* Kc) (n : ℕ) (p : CPoly F)
    (hp : Squarefree (toPoly p)) (hpd : 0 < (toPoly p).natDegree)
    (hy : y ^ n = aeval x ((toPoly p).map ι)) (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯)
    (j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (B : CPoly F) (hinfo : InfOK n j (toPoly p) (toPoly (supRed ((j : F) / n) p B).2)) :
    HasElementaryIntegral (aeval x ((toPoly B).map ι) * y ^ j / aeval x ((toPoly p).map ι)) ↔
      isZero (supRed ((j : F) / n) p B).2 = true := by
  have hn : 0 < n := by omega
  have htrK : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  set pK := (toPoly p).map ι with hpKdef
  have hsqK : Squarefree pK := ((PerfectField.separable_iff_squarefree.mpr hp).map).squarefree
  have hpK : 0 < pK.natDegree := by rw [natDegree_map_eq_of_injective ι.injective]; exact hpd
  let SE : SuperData Kc E := ⟨x, y, n, pK, htrK, hn, hsqK, hpK, hy, Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨hsp, hRdeg⟩ := supRed_spec ((j : F) / n) p B hpd (supRed_hr n _ j hn hpd hj0)
  set Cr := toPoly (supRed ((j : F) / n) p B).1
  set R := toPoly (supRed ((j : F) / n) p B).2
  have hιr : ι ((j : F) / n) = (j : Kc) / n := by simp
  have hBK : (toPoly B).map ι = pK * derivative (Cr.map ι) +
      Polynomial.C ((j : Kc) / n) * (Cr.map ι * derivative pK) + R.map ι := by
    rw [hsp]
    simp only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_C, hιr, pK]
    ring
  have hdec := super_decomp SE hC hx j _ (Cr.map ι) (R.map ι) hBK
  rw [isZero_iff]
  constructor
  · intro h
    rw [show aeval x ((toPoly B).map ι) * y ^ j / aeval x pK = _ from hdec] at h
    obtain ⟨L, _, _, _, _, hE, G, hG⟩ := h
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
    obtain ⟨ιL, sL, cL, u, v, hdata, hv, heq⟩ := liouville_strong hE _ G hG
    let Cc := constants L
    let _ : Differential Cc := ⟨0⟩
    have hDAc : DifferentialAlgebra Cc L := ⟨fun c ↦ c.2⟩
    have hcharC : CharZero Cc := ⟨fun a b h ↦ by
      have := congrArg (fun z : Cc ↦ (z : L)) h
      simpa using this⟩
    set jE := algebraMap E L with hjdef
    have hj : ∀ z : E, (jE z)′ = jE z′ := fun z ↦ deriv_algebraMap z
    have hCc : ∀ c : Cc, c′ = 0 := fun _ ↦ rfl
    have hxL : (jE x)′ = 1 := by rw [hj, hx, map_one]
    have htr : Transcendental Cc (jE x) :=
      transcendental_of_deriv_ne_zero hCc (by rw [hxL]; exact one_ne_zero)
    have hconst : ∀ z : L, z′ = 0 → z ∈ Set.range (algebraMap Cc L) := fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
    have hconstE : ∀ k : Kc, (jE (algebraMap Kc E k))′ = 0 := fun k ↦ by
      rw [hj, deriv_algebraMap, hC, map_zero, map_zero]
    let φ : Kc →+* Cc :=
      { toFun := fun k ↦ ⟨jE (algebraMap Kc E k), hconstE k⟩
        map_one' := by ext; simp
        map_mul' := fun u w ↦ by ext; simp
        map_zero' := by ext; simp
        map_add' := fun u w ↦ by ext; simp }
    have hφL : ∀ k : Kc, algebraMap Cc L (φ k) = jE (algebraMap Kc E k) := fun _ ↦ rfl
    have haevK : ∀ P : Kc[X], aeval (jE x) (P.map φ) = jE (aeval x P) := by
      intro P
      rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]; rfl
    set pC := pK.map φ with hpC
    have hyL : jE y ^ n = aeval (jE x) pC := by rw [hpC, haevK, ← hy, map_pow]
    have hsqC : Squarefree pC := ((PerfectField.separable_iff_squarefree.mpr hsqK).map).squarefree
    have hpC0 : 0 < pC.natDegree := by rw [natDegree_map_eq_of_injective φ.injective]; exact hpK
    let SL : SuperData Cc L := ⟨jE x, jE y, n, pC, htr, hn, hsqC, hpC0, hyL, Nat.cast_ne_zero.mpr hn.ne'⟩
    -- `E` lands in `Cc⟮x⟯⟮y⟯`
    have hKx : ∀ w : E, w ∈ Kc⟮x⟯ → jE w ∈ Cc⟮jE x⟯ := by
      let T : IntermediateField Kc E :=
        { carrier := {w | jE w ∈ Cc⟮jE x⟯}
          mul_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_setOf_eq, map_mul] at ha hb ⊢; exact mul_mem ha hb
          one_mem' := by simp only [Set.mem_setOf_eq, map_one]; exact one_mem _
          add_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_setOf_eq, map_add] at ha hb ⊢; exact add_mem ha hb
          zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact zero_mem _
          algebraMap_mem' := fun c ↦ by
            simp only [Set.mem_setOf_eq]
            rw [← hφL]
            exact IntermediateField.algebraMap_mem _ _
          inv_mem' := fun a ha ↦ by
            simp only [Set.mem_setOf_eq, map_inv₀] at ha ⊢; exact inv_mem ha }
      have hle : Kc⟮x⟯ ≤ T := by
        rw [adjoin_simple_le_iff]
        exact mem_adjoin_simple_self Cc (jE x)
      exact fun w hw ↦ hle hw
    have hEs : ∀ e : E, jE e ∈ Cc⟮jE x⟯⟮jE y⟯ := by
      let T : IntermediateField Kc⟮x⟯ E :=
        { carrier := {w | jE w ∈ Cc⟮jE x⟯⟮jE y⟯}
          mul_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_setOf_eq, map_mul] at ha hb ⊢; exact mul_mem ha hb
          one_mem' := by simp only [Set.mem_setOf_eq, map_one]; exact one_mem _
          add_mem' := fun {a b} ha hb ↦ by
            simp only [Set.mem_setOf_eq, map_add] at ha hb ⊢; exact add_mem ha hb
          zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact zero_mem _
          algebraMap_mem' := fun c ↦ by
            simp only [Set.mem_setOf_eq]
            exact IntermediateField.algebraMap_mem (Cc⟮jE x⟯⟮jE y⟯)
              (⟨jE c, hKx c c.2⟩ : Cc⟮jE x⟯)
          inv_mem' := fun a ha ↦ by
            simp only [Set.mem_setOf_eq, map_inv₀] at ha ⊢; exact inv_mem ha }
      have hle : Kc⟮x⟯⟮y⟯ ≤ T := by
        rw [adjoin_simple_le_iff]
        exact mem_adjoin_simple_self _ (jE y)
      exact fun e ↦ hle (hgen e)
    have hcf : ∀ w ∈ Differential.constField E L, w ∈ Cc⟮jE x⟯⟮jE y⟯ := by
      let N : IntermediateField E L :=
        { (Cc⟮jE x⟯⟮jE y⟯).toSubfield with algebraMap_mem' := hEs }
      have : Differential.constField E L ≤ N := adjoin_le_iff.mpr fun w hw ↦ by
        obtain ⟨c', rfl⟩ := hconst w hw
        exact SL.const_mem c'
      exact fun w hw ↦ this hw
    -- the equation in `L`
    set RC : Cc[X] := (R.map ι).map φ with hRCdef
    set f0 : L := aeval (jE x) RC * jE y ^ j / aeval (jE x) pC
    set gL : L := jE (aeval x (Cr.map ι) * y ^ j)
    have hf0E : f0 = jE (aeval x (R.map ι) * y ^ j / aeval x pK) := by
      simp only [f0, map_div₀, map_mul, map_pow, hRCdef, haevK, hpC]
    have heq' : f0 = (v - gL)′ + ∑ i ∈ sL, cL i * logDeriv (u i) := by
      have h2 : jE ((aeval x (Cr.map ι) * y ^ j)′ + aeval x (R.map ι) * y ^ j / aeval x pK) =
          gL′ + f0 := by
        rw [map_add, hj, hf0E]
      rw [h2] at heq
      rw [map_sub]
      linear_combination heq
    have hf0 : f0 ∈ Cc⟮jE x⟯⟮jE y⟯ := by rw [hf0E]; exact hEs _
    have hv' : v - gL ∈ Cc⟮jE x⟯⟮jE y⟯ := sub_mem (hcf v hv) (hEs _)
    have hu : ∀ i ∈ sL, u i ≠ 0 ∧ u i ∈ Cc⟮jE x⟯⟮jE y⟯ := fun i hi ↦
      ⟨(hdata i hi).2.2, hcf _ (hdata i hi).2.1⟩
    have hc : ∀ i ∈ sL, (cL i)′ = 0 := fun i hi ↦ (hdata i hi).1
    -- residues of `f0` vanish
    have hFeq : RC ≠ 0 → (⟨f0, hf0⟩ : Cc⟮jE x⟯⟮jE y⟯) =
        SL.polyX RC * AdjoinSimple.gen Cc⟮jE x⟯ (jE y) ^ j * (SL.polyX pC)⁻¹ := fun _ ↦
      Subtype.ext (by
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, IntermediateField.coe_inv,
          AdjoinSimple.coe_gen, f0, div_eq_mul_inv]
        rw [SL.polyX_coe, SL.polyX_coe])
    have hf00 : RC = 0 → (⟨f0, hf0⟩ : Cc⟮jE x⟯⟮jE y⟯) = 0 := fun h0 ↦
      Subtype.ext (by simp [f0, h0])
    have hnb : ∀ (α β : AlgebraicClosure Cc) (hβ : β ≠ 0)
        (hβp : β ^ SL.n = (SL.p.map (algebraMap Cc (AlgebraicClosure Cc))).eval α),
        LaurentSeries.res (SL.embXY α β hβ hβp ⟨f0, hf0⟩) = 0 := by
      intro α β hβ hβp
      by_cases hR0 : RC = 0
      · rw [hf00 hR0, map_zero]; rfl
      refine res_eq_zero_of_order _ ?_
      have h1 := SL.ordAt_Ryp (K := AlgebraicClosure Cc) j RC hR0 α β hβp
      rw [if_neg hβ, ← hFeq hR0, SL.ordAt_nb _ α β hβ hβp] at h1
      exact h1
    have hbr : ∀ (e γ : AlgebraicClosure Cc)
        (he : (SL.p.map (algebraMap Cc (AlgebraicClosure Cc))).eval e = 0) (hγ : γ ≠ 0)
        (hγp : γ ^ SL.n = (Polynomial.derivative (SL.p.map
          (algebraMap Cc (AlgebraicClosure Cc)))).eval e),
        LaurentSeries.res (SL.embB e γ he hγ hγp ⟨f0, hf0⟩ *
          HahnSeries.single ((SL.n : ℤ) - 1) (SL.n : AlgebraicClosure Cc)) = 0 := by
      intro e γ he hγ hγp
      by_cases hR0 : RC = 0
      · rw [hf00 hR0, map_zero, zero_mul]; rfl
      by_cases hz : SL.embB e γ he hγ hγp ⟨f0, hf0⟩ = 0
      · rw [hz, zero_mul]; rfl
      refine res_eq_zero_of_order _ ?_
      have h1 := SL.ordAt_Ryp (K := AlgebraicClosure Cc) j RC hR0 e 0
        (by rw [he, zero_pow SL.hn.ne'])
      rw [if_pos rfl, ← hFeq hR0, SL.ordAt_br _ e γ he hγ hγp] at h1
      have hs : HahnSeries.single ((SL.n : ℤ) - 1) (SL.n : AlgebraicClosure Cc) ≠ 0 :=
        HahnSeries.single_ne_zero (by exact_mod_cast SL.hn.ne')
      rw [HahnSeries.order_mul hz hs, HahnSeries.order_single (by exact_mod_cast SL.hn.ne')]
      have : (SL.n : ℤ) = n := rfl
      omega
    -- the twisted expansions at infinity
    obtain ⟨ζ, hζ⟩ := exists_primitive (AlgebraicClosure Cc) SL.n SL.hn (SL.hnK _)
    obtain ⟨lam, hlam, hlp⟩ := SL.exists_lam (K := AlgebraicClosure Cc)
    obtain ⟨W0, hW0, hW0c⟩ := LaurentSeries.exists_pow_eq SL.n SL.hn (SL.hnK _)
      (((SL.p.reverse.map (algebraMap Cc (AlgebraicClosure Cc))).comp (X ^ 1) :
        (AlgebraicClosure Cc)[X]) : PowerSeries (AlgebraicClosure Cc)) lam hlam
      (by rw [infRev_const 1 one_pos, hlp])
    have hinf : ∀ m < SL.n, LaurentSeries.res (SL.embT (ζ ^ m) (SL.pow_root_one hζ m) W0 hW0
        ⟨f0, hf0⟩ * HahnSeries.single (-(SL.n : ℤ) - 1) (-(SL.n : AlgebraicClosure Cc))) = 0 := by
      intro m _
      by_cases hR0 : RC = 0
      · rw [hf00 hR0, map_zero, zero_mul]; rfl
      rw [hFeq hR0]
      have hSLp : SL.p = (toPoly p).map (φ.comp ι) := by
        show pC = _
        rw [hpC, Polynomial.map_map]
      have hRC : RC = R.map (φ.comp ι) := by rw [hRCdef, Polynomial.map_map]
      rw [hRC]
      exact SL.res_inf_zero_of (φ.comp ι) (toPoly p) R hSLp rfl hinfo _ _ W0 hW0
    have hexact := SL.super_second_kind_gen hCc hxL hconst hζ W0 hW0 (by rw [hW0c]; exact hlam) f0
      (v - gL) hf0 hv' sL cL u hc hu heq' hnb hbr hinf
    have hRCd : RC = 0 ∨ RC.natDegree + 2 ≤ SL.p.natDegree := by
      rcases hRdeg with h0 | h0
      · left; simp [hRCdef, show R = 0 from h0]
      · right
        show RC.natDegree + 2 ≤ pC.natDegree
        rw [hRCdef, hpC, natDegree_map_eq_of_injective φ.injective,
          natDegree_map_eq_of_injective φ.injective, natDegree_map_eq_of_injective ι.injective,
          natDegree_map_eq_of_injective ι.injective]
        exact h0
    have hz := SL.super_exact_zero (AlgebraicClosure Cc) hCc hxL j hj0 hjn RC hRCd (v - gL) hv'
      hexact
    rw [hRCdef] at hz
    exact (Polynomial.map_eq_zero_iff ι.injective).mp
      ((Polynomial.map_eq_zero_iff φ.injective).mp hz)
  · intro h0
    have h0' : R = 0 := h0
    rw [show aeval x ((toPoly B).map ι) * y ^ j / aeval x pK = _ from hdec, h0',
      Polynomial.map_zero, map_zero, zero_mul, zero_div, add_zero]
    exact hasElementaryIntegral_of_deriv _




/-- **`super_decides_pow_gen` with the residues at infinity certified.** -/
theorem super_decides_pow_genR (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    {F : Type*} [Field F] [DecidableEq F] [CharZero F] (ι : F →+* Kc) (n : ℕ) (p : CPoly F)
    (hp : Squarefree (toPoly p)) (hpd : 0 < (toPoly p).natDegree)
    (hy : y ^ n = aeval x ((toPoly p).map ι)) (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯)
    (j : ℕ) (hj0 : 0 < j) (hjn : j < n)
    (k : ℕ) (hk : 1 ≤ k) (B : CPoly F)
    (hinfo : InfOK n j (toPoly p) (toPoly (supRed ((j : F) / n) p (supHerm j n p B k)).2)) :
    HasElementaryIntegral (aeval x ((toPoly B).map ι) * y ^ j / aeval x ((toPoly p).map ι) ^ k) ↔
      isZero (supRed ((j : F) / n) p (supHerm j n p B k)).2 = true := by
  have hn : 0 < n := by omega
  have htrK : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hsqK : Squarefree ((toPoly p).map ι) :=
    ((PerfectField.separable_iff_squarefree.mpr hp).map).squarefree
  have hpK : 0 < ((toPoly p).map ι).natDegree := by
    rw [natDegree_map_eq_of_injective ι.injective]; exact hpd
  let SE : SuperData Kc E := ⟨x, y, n, (toPoly p).map ι, htrK, hn, hsqK, hpK, hy,
    Nat.cast_ne_zero.mpr hn.ne'⟩
  induction k, hk using Nat.le_induction generalizing B with
  | base =>
    rw [pow_one]
    exact super_decides_genR hC hCall x y hx ι n p hp hpd hy hgen j hj0 hjn B hinfo
  | succ k hk ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hr := herm_r_ne_zero (F := F) j n k' hj0 hjn
    have hspec := supHermStep_spec _ hr p B hp
    set G := toPoly (supHermStep ((j : F) / n - (k' + 1 : ℕ)) p B).1
    set B' := supHermStep ((j : F) / n - (k' + 1 : ℕ)) p B |>.2
    have hBK : (toPoly B).map ι = SE.p * derivative (G.map ι) +
        Polynomial.C ((j : Kc) / SE.n - (k' + 1 : ℕ)) * (G.map ι * derivative SE.p) +
        SE.p * (toPoly B').map ι := by
      rw [hspec]
      simp only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_C]
      rw [show ι ((j : F) / n - (k' + 1 : ℕ)) = (j : Kc) / SE.n - (k' + 1 : ℕ) by simp [SE],
        show SE.p = (toPoly p).map ι from rfl, derivative_map]
    have heqn := SE.super_herm_eq hC hx j (k' + 1) _ (G.map ι) ((toPoly B').map ι) hBK
    change aeval x ((toPoly B).map ι) * y ^ j / aeval x ((toPoly p).map ι) ^ (k' + 1 + 1) =
      (aeval x (G.map ι) * y ^ j / aeval x ((toPoly p).map ι) ^ (k' + 1))′ +
        aeval x ((toPoly B').map ι) * y ^ j / aeval x ((toPoly p).map ι) ^ (k' + 1) at heqn
    rw [heqn]
    exact (EllAlgo.hasElementaryIntegral_deriv_add_iff' _ _).trans (ih B' hinfo)

end Differential
