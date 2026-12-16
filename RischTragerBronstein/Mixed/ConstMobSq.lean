import RischTragerBronstein.Mixed.OneRad
import RischTragerBronstein.Mixed.ConstMoveB
import RischTragerBronstein.Mixed.RelTors
import RischTragerBronstein.Mixed.KumGenus0
import RischTragerBronstein.Mixed.CurveLin
import RischTragerBronstein.Mixed.UnifiedCoverMob

/-!
# Möbius square-ratio sextics, cube-root sextic residuals & fast single-radical chains

1. **Exact rational infinity-residue superelliptic decider (`super_decides_pow_rinf0`,
   `uDecideSGR0`)**: `super_decides_pow_gen` (`Algebraic/SuperGcdDecide.lean`) requires
   `n ∤ j deg p` so that the residues at the `gcd(n, deg p)` places at infinity vanish
   automatically. When `n ∣ j deg p` (`(deg p) · j = n · q`, e.g. `n = 3, deg p = 6`), the residue
   along each twisted branch `y ↦ c s⁻ᵈ W₀(sⁿ)` at infinity is proportional to the `(q + 1)`-th
   coefficient of `R_rev(t) · U₀(t)^{−(n − j)}`, where `U₀(0) = 1` and `U₀ⁿ = κ⁻¹ p_rev(t)`.
   Proposing the truncated inverse series `V(t) ∈ ℚ[t]` (`V(0) = 1`, `p_rev^{n − j} Vⁿ ≡ κ^{n − j}
   mod t^{q + 2}`) and checking `(R_rev · V)_{q + 1} = 0` certifies vanishing infinity residues
   over `ℚ` and decides `∫ B(x) yʲ / p(x)ᵏ dx` (`1 / (sextic)^{1/3}`, `(a x² + b x + c) /
   (sextic)^{2/3}`, exact derivatives, and cancelled-residue integrands) in `< 1 ms`.
2. **Möbius square-ratio sextics (`uDecideSHMobSq`, `uDecideCMobSq`)**: closes `a118`'s sextic
   refusals where `lc(f)/q₀ ∈ ℚ²` (nonzero infinity residue on the unshifted model) by combining
   `uDecideSHMob` and its `κ`-twist with Möbius inversions `u = 1/(v − v₀)` (`revRun`), which move
   the points at infinity to finite rational poles above `u = 0` while placing a non-pole `v₀`
   with `f(v₀)/q₀ ∉ (ℚ(θ̃))²` at the new infinity; also wires `uDecideRelTX` / `uDecideRelTK` and
   the rational-root / Mumford routes on `g(exp x)`.
3. **General-index Möbius inversion (`revRunN`), genus-0 radical fast path (`uDecideGenus0`), and
   upgraded single-radical decider (`uDecideORSq`)**: closes cube-root sextics with a rational root
   (`y³ = p(x)` mapped to `w³ = q(u)` of degree `5`, `gcd(3, 5) = 1`, decided by `uDecideSHFFast`),
   linear/conic radicals (`linDecide`, `kum_genus0`), and quadratic-orbit pole cases (`uDecideSHT`,
   `uDecideSHNFast`, `uDecideQ4NFast`, `uDecideSHMC`, `uDecideQ4MC`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial HahnSeries IntermediateField CPoly Differential

namespace Differential

section InfTrunc

variable {K : Type*} [Field K]

/-- First non-vanishing order in `(1 + E)ᵐ`: if `E` vanishes below `k` (`k > 0`), the `k`-th
coefficient of `(1 + E)ᵐ` is `m · Eₖ`. -/
lemma ps_pow_one_add_coeff (E : PowerSeries K) (h0 : PowerSeries.coeff 0 E = 0)
    (k : ℕ) (hk : 0 < k) (hih : ∀ j < k, PowerSeries.coeff j E = 0) :
    ∀ m : ℕ, PowerSeries.coeff k ((1 + E) ^ m) = (m : K) * PowerSeries.coeff k E
  | 0 => by
    rw [pow_zero, Nat.cast_zero, zero_mul, PowerSeries.coeff_one, if_neg hk.ne']
  | m + 1 => by
    have heq : (1 + E) ^ (m + 1) = (1 + E) ^ m + (1 + E) ^ m * E := by
      rw [pow_succ]; ring
    rw [heq, map_add, ps_pow_one_add_coeff E h0 k hk hih m, PowerSeries.coeff_mul,
      Finset.sum_eq_single (0, k)
        (fun p hp hne ↦ by
          have hs : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp2 : p.2 < k := by
            by_contra hc
            apply hne
            ext <;> omega
          rw [hih p.2 hp2, mul_zero])
        (fun h ↦ absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k)) h)]
    have hc0 : PowerSeries.coeff 0 ((1 + E) ^ m) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add, map_one,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, add_zero, one_pow]
    rw [hc0, one_mul]
    push_cast
    ring

/-- In characteristic zero, `Z(0) = 1` and `Zⁿ ≡ 1 (mod tᴹ)` force `Z ≡ 1 (mod tᴹ)`. -/
lemma ps_root_one_trunc [CharZero K] (n M : ℕ) (hn : 0 < n) (Z : PowerSeries K)
    (h0 : PowerSeries.coeff 0 Z = 1)
    (hpow : ∀ k < M, PowerSeries.coeff k (Z ^ n - 1) = 0) :
    ∀ k < M, PowerSeries.coeff k (Z - 1) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases k with _ | k
    · rw [map_sub, h0, PowerSeries.coeff_zero_eq_constantCoeff, map_one, sub_self]
    · set E : PowerSeries K := Z - 1
      have hZ : 1 + E = Z := add_sub_cancel 1 Z
      have hE0 : PowerSeries.coeff 0 E = 0 := by
        rw [show E = Z - 1 from rfl, map_sub, h0, PowerSeries.coeff_zero_eq_constantCoeff,
          map_one, sub_self]
      have hih : ∀ j < k + 1, PowerSeries.coeff j E = 0 := fun j hj ↦ ih j hj (lt_trans hj hk)
      have h1 := ps_pow_one_add_coeff E hE0 (k + 1) (Nat.succ_pos k) hih n
      rw [hZ] at h1
      have h2 := hpow (k + 1) hk
      rw [map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), sub_zero, h1] at h2
      exact (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Lower bound on `orderTop` from vanishing coefficients below `m`. -/
lemma orderTop_ge_of_coeff_zero (A : LaurentSeries K) (m : ℤ)
    (h : ∀ i < m, A.coeff i = 0) : (m : WithTop ℤ) ≤ A.orderTop := by
  by_cases hA : A = 0
  · subst hA; simp
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hA]
    exact WithTop.coe_le_coe.mpr (by
      by_contra hlt
      push Not at hlt
      exact HahnSeries.coeff_order_eq_zero.not.mpr hA (h A.order hlt))

end InfTrunc

/-- `(toPoly P).coeff m = P.getD m 0`. -/
lemma coeff_toPoly_getD : ∀ (P : CPoly ℚ) (m : ℕ), (toPoly P).coeff m = P.getD m 0
  | [], _ => by simp [CPoly.toPoly]
  | a :: P, 0 => by simp [toPoly_cons]
  | a :: P, m + 1 => by
    rw [toPoly_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, coeff_toPoly_getD P m]
    rfl

/-- `t^d P(t⁻¹)` for `deg P ≤ d`, as a coefficient list `[P_d, P_{d−1}, …, P_0]`. -/
def revC (d : ℕ) (P : CPoly ℚ) : CPoly ℚ :=
  (List.range (d + 1)).map fun i ↦ P.getD (d - i) 0

lemma coeff_toPoly_revC (d : ℕ) (P : CPoly ℚ) (i : ℕ) :
    (toPoly (revC d P)).coeff i = if i ≤ d then P.getD (d - i) 0 else 0 := by
  rw [coeff_toPoly_getD, revC]
  by_cases hi : i < d + 1
  · rw [if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
  · rw [if_neg (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega), Option.getD_none]

/-- `Pᵏ` on polynomial coefficient lists. -/
def cpowR0 (p : CPoly ℚ) : ℕ → CPoly ℚ
  | 0 => [1]
  | k + 1 => CPoly.mul p (cpowR0 p k)

lemma toPoly_cpowR0 (p : CPoly ℚ) : ∀ k : ℕ, toPoly (cpowR0 p k) = (toPoly p) ^ k
  | 0 => by simp [cpowR0, CPoly.toPoly]
  | k + 1 => by rw [cpowR0, toPoly_mul, toPoly_cpowR0 p k, pow_succ']

/-- Untrusted truncated inverse power series proposer: `V(0) = 1` and
`p_rev^{m} V^n ≡ κ^{m} (mod t^{q + 2})`. -/
def proposeInfV (n m q : ℕ) (pRev : CPoly ℚ) : CPoly ℚ :=
  let κ := pRev.getD 0 0
  if κ = 0 ∨ n = 0 then [] else
  let A := CPoly.smul ((κ ^ m)⁻¹) (cpowR0 pRev m)
  (List.range (q + 1)).foldl (fun V k' ↦
    let k := k' + 1
    let c := (CPoly.mul A (cpowR0 V n)).getD k 0
    V ++ [-c / (n : ℚ)]) [1]

/-- Verified check that `R(x) yʲ / p(x)` has zero infinity residue when `d · j = n · q`. -/
def rinfZeroChk (n d j q : ℕ) (p R V : CPoly ℚ) : Bool :=
  let pRev := revC d p
  let rRev := revC d R
  let κ := pRev.getD 0 0
  let diff := CPoly.sub (CPoly.mul (cpowR0 pRev (n - j)) (cpowR0 V n)) [κ ^ (n - j)]
  decide (0 < j) && decide (j < n) && decide (d * j = n * q) &&
    decide (κ ≠ 0) && decide (V.getD 0 0 = 1) &&
    (List.range (q + 2)).all (fun i ↦ decide (diff.getD i 0 = 0)) &&
    decide ((CPoly.mul rRev V).getD (q + 1) 0 = 0)

namespace SuperData

section CertInf

variable {C L K : Type*} [Field C] [Field L] [Algebra C L] [Field K] [CharZero K] [Algebra C K]

/-- `infSub 1 (Q.map φ) * single d 1` matches `ofPowerSeries` of `revC d Q` whenever `deg Q ≤ d`. -/
lemma infSub_one_mul_single_eq_revC (φ : ℚ →+* C) (d : ℕ) (Q : CPoly ℚ)
    (hdeg : (toPoly Q).natDegree ≤ d) :
    infSub (C := C) (K := K) 1 ((toPoly Q).map φ) * single (d : ℤ) 1 =
      ofPowerSeries ℤ K (((toPoly (revC d Q)).map (algebraMap ℚ K) : K[X]) : PowerSeries K) := by
  ext k
  have hQ : (toPoly Q).map φ =
      ∑ m ∈ Finset.range (d + 1), Polynomial.C (φ (Q.getD m 0)) * X ^ m := by
    conv_lhs => rw [Polynomial.as_sum_range' ((toPoly Q).map φ) (d + 1)
      (Nat.lt_succ_of_le (natDegree_map_le.trans hdeg))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, coeff_map, coeff_toPoly_getD]
  have h1 : infSub (C := C) (K := K) 1 ((toPoly Q).map φ) * single (d : ℤ) 1 =
      ∑ m ∈ Finset.range (d + 1),
        single ((d : ℤ) - m) (algebraMap ℚ K (Q.getD m 0)) := by
    rw [hQ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow, infSub, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply,
      HahnSeries.C_apply, single_pow, one_pow, single_mul_single, mul_one, single_mul_single,
      mul_one]
    have hφK : (algebraMap C K).comp φ = algebraMap ℚ K := RingHom.ext_rat _ _
    have hc : algebraMap C K (φ (Q.getD m 0)) = algebraMap ℚ K (Q.getD m 0) :=
      RingHom.congr_fun hφK (Q.getD m 0)
    rw [hc]
    congr 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [h1, HahnSeries.coeff_sum]
  by_cases hk0 : 0 ≤ k
  · lift k to ℕ using hk0
    rw [LaurentSeries.coeff_ofPS, if_pos (Nat.cast_nonneg k), Int.toNat_natCast,
      Polynomial.coeff_coe, coeff_map, coeff_toPoly_revC]
    by_cases hkd : k ≤ d
    · rw [if_pos hkd, Finset.sum_eq_single (d - k)]
      · rw [show ((d : ℤ) - ↑(d - k)) = (k : ℤ) by omega, HahnSeries.coeff_single_same]
      · intro m hm hne
        rw [HahnSeries.coeff_single_of_ne]
        have := Finset.mem_range.mp hm
        omega
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hkd, map_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [HahnSeries.coeff_single_of_ne]
      have := Finset.mem_range.mp hm
      omega
  · rw [LaurentSeries.coeff_ofPS, if_neg hk0]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [HahnSeries.coeff_single_of_ne]
    have := Finset.mem_range.mp hm
    omega

/-- **Certified vanishing residue at infinity when `n ∣ d · j`.** -/
theorem res_inf_zero_of_chk (S : SuperData C L) (φ : ℚ →+* C) (p R V : CPoly ℚ)
    (d j q : ℕ) (hSp : S.p = (toPoly p).map φ) (hd : (toPoly p).natDegree = d)
    (hRdeg : (toPoly R).natDegree ≤ d) (hchk : rinfZeroChk S.n d j q p R V = true)
    (c : K) (hc : c ^ S.n = 1) (W0 : PowerSeries K) (hW0 : S.WOK W0)
    (hW0c : PowerSeries.constantCoeff W0 ≠ 0) :
    LaurentSeries.res (S.embT c hc W0 hW0 (S.polyX ((toPoly R).map φ) *
      AdjoinSimple.gen C⟮S.x⟯ S.y ^ j * (S.polyX S.p)⁻¹) *
      single (-(S.n : ℤ) - 1) (-(S.n : K))) = 0 := by
  simp only [rinfZeroChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hj0, hjn⟩, hdj⟩, hκ0⟩, hV0⟩, hdiff⟩, hrv⟩ := hchk
  letI := algebraAdjoinSimple (F := C) S.x
  set G1 := S.embXG (infSub (K := K) 1) (infSub_injective 1 one_pos)
  have hX : ∀ P : C[X], S.embT c hc W0 hW0 (S.polyX P) =
      dil S.n S.hn (G1 (algebraMap C[X] C⟮S.x⟯ P)) := fun P ↦ by
    rw [polyX, embT_algebraMap, embXG_dil]
  rw [map_mul, map_mul, map_pow, map_inv₀, hX, hX, embT_gen, Yg, mul_pow, mul_pow, single_pow,
    one_pow, ← map_pow (dil S.n S.hn), ← map_pow, HahnSeries.C_apply, res_aux, ← map_inv₀,
    ← map_mul, ← map_mul, LaurentSeries.res]
  have hSd : S.p.natDegree = d := by
    rw [hSp, natDegree_map_eq_of_injective φ.injective, hd]
  rw [show (-1 : ℤ) = ((S.n : ℤ) * ((q : ℤ) + 1)) +
      (j • -(S.p.natDegree : ℤ) + (-(S.n : ℤ) - 1)) by
        rw [nsmul_eq_mul, hSd]
        have hdjZ : (d : ℤ) * j = (S.n : ℤ) * q := by exact_mod_cast hdj
        push_cast; linarith,
    coeff_mul_single_add]
  have hdilc : ∀ F : LaurentSeries K,
      (dil S.n S.hn F).coeff ((S.n : ℤ) * ((q : ℤ) + 1)) = F.coeff ((q : ℤ) + 1) := fun F ↦ by
    rw [dil, embDomainRingHom_apply]
    exact HahnSeries.embDomain_coeff (R := K)
      (f := { toFun := AddMonoidHom.mulLeft (S.n : ℤ)
              inj' := dil_inj S.n S.hn
              map_rel_iff' := dil_mono S.n S.hn _ _ })
      (a := (q : ℤ) + 1)
  rw [hdilc]
  suffices hF0 : (G1 (algebraMap C[X] C⟮S.x⟯ ((toPoly R).map φ)) * (ofPowerSeries ℤ K W0) ^ j *
      (G1 (algebraMap C[X] C⟮S.x⟯ S.p))⁻¹).coeff ((q : ℤ) + 1) = 0 by
    rw [hF0, zero_mul]
  have hs0 : single (0 : ℤ) (1 : K) = 1 := by
    rw [← HahnSeries.C_apply, map_one]
  -- Rewrite `G1 R` and `G1 S.p` via `revC d`
  have hG1R : G1 (algebraMap C[X] C⟮S.x⟯ ((toPoly R).map φ)) =
      ofPowerSeries ℤ K (((toPoly (revC d R)).map (algebraMap ℚ K) : K[X]) : PowerSeries K) *
        single (-(d : ℤ)) 1 := by
    rw [S.embXG_algebraMap, ← infSub_one_mul_single_eq_revC (K := K) φ d R hRdeg, mul_assoc,
      single_mul_single, add_neg_cancel, one_mul, hs0, mul_one]
  have hG1p : G1 (algebraMap C[X] C⟮S.x⟯ S.p) =
      single (-(d : ℤ)) 1 * (ofPowerSeries ℤ K W0) ^ S.n := by
    rw [S.embXG_algebraMap, infSub_eq 1 S.p, hSd, ← map_pow, ← hW0]
    simp
  have hW0ps : W0 ^ S.n = (((toPoly (revC d p)).map (algebraMap ℚ K) : K[X]) : PowerSeries K) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have h1 := infSub_one_mul_single_eq_revC (K := K) φ d p (le_of_eq hd)
    rw [← hSp, infSub_eq 1 S.p, hSd, ← hW0] at h1
    simp only [Nat.cast_one, one_mul, ← map_pow] at h1
    rw [← h1]
    have hs : single (-(d : ℤ)) (1 : K) * single (d : ℤ) 1 = 1 := by
      rw [single_mul_single]; simp
    calc (ofPowerSeries ℤ K (W0 ^ S.n))
        = (ofPowerSeries ℤ K W0) ^ S.n * (single (-(d : ℤ)) (1 : K) * single (d : ℤ) 1) := by
          rw [map_pow, hs, mul_one]
      _ = single (-(d : ℤ)) 1 * (ofPowerSeries ℤ K W0) ^ S.n * single (d : ℤ) 1 := by ring
  set lam : K := PowerSeries.constantCoeff W0
  have hlamK : lam ^ S.n = algebraMap ℚ K ((revC d p).getD 0 0) := by
    have := congrArg (PowerSeries.coeff 0) hW0ps
    rw [Polynomial.coeff_coe, coeff_map, coeff_toPoly_getD,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow] at this
    exact this
  set U0 : PowerSeries K := PowerSeries.C (lam⁻¹) * W0
  have hW0U : W0 = PowerSeries.C lam * U0 := by
    show W0 = PowerSeries.C lam * (PowerSeries.C (lam⁻¹) * W0)
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hW0c, map_one, one_mul]
  have hU0c : PowerSeries.constantCoeff U0 = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_C, inv_mul_cancel₀ hW0c]
  have hW0nz : ofPowerSeries ℤ K W0 ≠ 0 := fun h ↦ by
    have hc0 : (ofPowerSeries ℤ K W0).coeff 0 ≠ 0 := by
      rw [LaurentSeries.coeff_ofPS, if_pos le_rfl]; simpa using hW0c
    rw [h] at hc0; exact hc0 rfl
  have hU0nz : ofPowerSeries ℤ K U0 ≠ 0 := fun h ↦ by
    have hc0 : (ofPowerSeries ℤ K U0).coeff 0 ≠ 0 := by
      rw [LaurentSeries.coeff_ofPS, if_pos le_rfl]; simpa [hU0c] using one_ne_zero
    rw [h] at hc0; exact hc0 rfl
  set m := S.n - j
  set rPS : PowerSeries K := (((toPoly (revC d R)).map (algebraMap ℚ K) : K[X]) : PowerSeries K)
  set vPS : PowerSeries K := (((toPoly V).map (algebraMap ℚ K) : K[X]) : PowerSeries K)
  set pPS : PowerSeries K := (((toPoly (revC d p)).map (algebraMap ℚ K) : K[X]) : PowerSeries K)
  -- Simplify `(G1 R) * W0^j * (G1 p)⁻¹` to `C (lam ^ (-m)) * ofPS rPS * ((ofPS U0)^m)⁻¹`
  have hsimp : G1 (algebraMap C[X] C⟮S.x⟯ ((toPoly R).map φ)) * (ofPowerSeries ℤ K W0) ^ j *
      (G1 (algebraMap C[X] C⟮S.x⟯ S.p))⁻¹ =
      HahnSeries.C ((lam ^ m)⁻¹) *
        (ofPowerSeries ℤ K rPS * ((ofPowerSeries ℤ K U0) ^ m)⁻¹) := by
    rw [hG1R, hG1p]
    have hsn : S.n = j + m := (Nat.add_sub_of_le hjn.le).symm
    have hsd : single (-(d : ℤ)) (1 : K) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have hsd_inv : (single (-(d : ℤ)) (1 : K))⁻¹ = single (d : ℤ) 1 := by
      apply inv_eq_of_mul_eq_one_right
      rw [single_mul_single]; simp
    have hC_lam : ofPowerSeries ℤ K (PowerSeries.C lam) = HahnSeries.C lam := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [LaurentSeries.coeff_ofPS, HahnSeries.C_apply]
      · by_cases hpos : 0 ≤ i
        · lift i to ℕ using hpos
          have hi' : i ≠ 0 := by omega
          simp [LaurentSeries.coeff_ofPS, HahnSeries.C_apply, hi, hi']
        · simp [LaurentSeries.coeff_ofPS, HahnSeries.C_apply, hpos, hi]
    have hWpow : ∀ k : ℕ, (ofPowerSeries ℤ K W0) ^ k =
        HahnSeries.C (lam ^ k) * (ofPowerSeries ℤ K U0) ^ k := fun k ↦ by
      rw [hW0U, map_mul, hC_lam, mul_pow, ← map_pow]
    rw [mul_inv_rev, hsd_inv, hsn, pow_add (ofPowerSeries ℤ K W0) j m, mul_inv_rev]
    have h1 : ofPowerSeries ℤ K rPS * single (-(d : ℤ)) 1 * (ofPowerSeries ℤ K W0) ^ j *
        (((ofPowerSeries ℤ K W0) ^ m)⁻¹ * ((ofPowerSeries ℤ K W0) ^ j)⁻¹ * single (d : ℤ) 1) =
        ofPowerSeries ℤ K rPS * (single (-(d : ℤ)) 1 * single (d : ℤ) 1) *
        ((ofPowerSeries ℤ K W0) ^ j * ((ofPowerSeries ℤ K W0) ^ j)⁻¹) *
        ((ofPowerSeries ℤ K W0) ^ m)⁻¹ := by ring
    rw [h1, single_mul_single, neg_add_cancel, mul_one, hs0, mul_one,
      mul_inv_cancel₀ (pow_ne_zero j hW0nz), mul_one, hWpow m, mul_inv_rev, ← map_inv₀]
    ring
  rw [hsimp, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  -- Truncated inverse check on `Z = U0^m * vPS`
  set Z : PowerSeries K := U0 ^ m * vPS
  have hZ0 : PowerSeries.coeff 0 Z = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, hU0c, one_pow, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_map,
      coeff_toPoly_getD, hV0, map_one]
  have hZpow : ∀ k < q + 2, PowerSeries.coeff k (Z ^ S.n - 1) = 0 := by
    intro k hk
    have hZn : Z ^ S.n = PowerSeries.C ((algebraMap ℚ K (((revC d p).getD 0 0) ^ m))⁻¹) *
        (pPS ^ m * vPS ^ S.n) := by
      have hUn : U0 ^ S.n = PowerSeries.C ((lam ^ S.n)⁻¹) * pPS := by
        calc U0 ^ S.n = (PowerSeries.C (lam⁻¹) * W0) ^ S.n := rfl
          _ = PowerSeries.C ((lam ^ S.n)⁻¹) * pPS := by
              rw [mul_pow, ← map_pow, inv_pow, hW0ps]
      calc Z ^ S.n = (U0 ^ S.n) ^ m * vPS ^ S.n := by
            simp only [Z, mul_pow, ← pow_mul, mul_comm m S.n]
        _ = (PowerSeries.C ((lam ^ S.n)⁻¹) * pPS) ^ m * vPS ^ S.n := by rw [hUn]
        _ = PowerSeries.C ((algebraMap ℚ K (((revC d p).getD 0 0) ^ m))⁻¹) *
              (pPS ^ m * vPS ^ S.n) := by
            rw [mul_pow, ← map_pow, hlamK, inv_pow, ← map_pow, mul_assoc]
    have hdk := hdiff k hk
    have hpoly : toPoly (CPoly.sub (CPoly.mul (cpowR0 (revC d p) m) (cpowR0 V S.n))
        [((revC d p).getD 0 0) ^ m]) =
        (toPoly (revC d p)) ^ m * (toPoly V) ^ S.n -
          Polynomial.C (((revC d p).getD 0 0) ^ m) := by
      rw [toPoly_sub, toPoly_mul, toPoly_cpowR0, toPoly_cpowR0, toPoly_cons, toPoly_nil,
        mul_zero, add_zero]
    have hck : ((toPoly (revC d p)) ^ m * (toPoly V) ^ S.n).coeff k =
        if k = 0 then (((revC d p).getD 0 0) ^ m) else 0 := by
      have h0 := coeff_toPoly_getD
        (CPoly.sub (CPoly.mul (cpowR0 (revC d p) m) (cpowR0 V S.n))
          [((revC d p).getD 0 0) ^ m]) k
      rw [hdk, hpoly, Polynomial.coeff_sub, Polynomial.coeff_C] at h0
      split_ifs at h0 ⊢ with hk0
      · linarith
      · linarith
    have hpv : PowerSeries.coeff k (pPS ^ m * vPS ^ S.n) =
        algebraMap ℚ K (if k = 0 then (((revC d p).getD 0 0) ^ m) else 0) := by
      have hcoe : pPS ^ m * vPS ^ S.n =
          ((((toPoly (revC d p)) ^ m * (toPoly V) ^ S.n).map (algebraMap ℚ K) : K[X]) :
            PowerSeries K) := by
        simp [pPS, vPS]
      rw [hcoe, Polynomial.coeff_coe, coeff_map, hck]
    rw [map_sub, hZn, PowerSeries.coeff_C_mul, hpv]
    have hκK : algebraMap ℚ K (((revC d p).getD 0 0) ^ m) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (pow_ne_zero m hκ0)
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [if_pos rfl, PowerSeries.coeff_one, if_pos rfl, inv_mul_cancel₀ hκK, sub_self]
    · simp [hk0]
  have hZ1 := ps_root_one_trunc S.n (q + 2) S.hn Z hZ0 hZpow
  -- Lift `Z - 1` order bound to `LaurentSeries K`
  set uL : LaurentSeries K := (ofPowerSeries ℤ K U0) ^ m
  set wL : LaurentSeries K := uL⁻¹
  set vL : LaurentSeries K := ofPowerSeries ℤ K vPS
  set rL : LaurentSeries K := ofPowerSeries ℤ K rPS
  have huL_ord : uL.order = 0 := by
    rw [HahnSeries.order_pow, order_ofPS_unit _ (by rw [hU0c]; exact one_ne_zero), smul_zero]
  have huL0 : uL ≠ 0 := pow_ne_zero m hU0nz
  have hwL0 : wL ≠ 0 := inv_ne_zero huL0
  have hwL_ord : (0 : WithTop ℤ) ≤ wL.orderTop := by
    have h1 : uL.orderTop + wL.orderTop = 0 := by
      rw [← orderTop_mul, mul_inv_cancel₀ huL0, orderTop_one]
    have h2 : uL.orderTop = (0 : ℤ) := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero huL0, huL_ord]
    rw [h2, WithTop.coe_zero, zero_add] at h1
    exact le_of_eq h1.symm
  have hrL_ord : (0 : WithTop ℤ) ≤ rL.orderTop :=
    orderTop_ge_of_coeff_zero rL 0 fun i hi ↦ by
      rw [LaurentSeries.coeff_ofPS, if_neg (not_le.mpr hi)]
  have hzL_ord : (((q : ℤ) + 2 : ℤ) : WithTop ℤ) ≤ (uL * vL - 1).orderTop := by
    refine orderTop_ge_of_coeff_zero _ ((q : ℤ) + 2) fun i hi ↦ ?_
    have huv : uL * vL - 1 = ofPowerSeries ℤ K (Z - 1) := by
      simp [uL, vL, Z, map_sub, map_mul, map_pow]
    rw [huv]
    by_cases hi0 : 0 ≤ i
    · lift i to ℕ using hi0
      rw [LaurentSeries.coeff_ofPS, if_pos (Nat.cast_nonneg i), Int.toNat_natCast]
      exact hZ1 i (by omega)
    · rw [LaurentSeries.coeff_ofPS, if_neg hi0]
  have hdiffL : rL * vL - rL * wL = rL * ((uL * vL - 1) * wL) := by
    have huw : uL * wL = 1 := mul_inv_cancel₀ huL0
    have hvw : vL * (uL * wL) = vL := by rw [huw, mul_one]
    calc rL * vL - rL * wL = rL * (vL * (uL * wL)) - rL * wL := by rw [hvw]
      _ = rL * ((uL * vL - 1) * wL) := by ring
  have hord_diff : (((q : ℤ) + 2 : ℤ) : WithTop ℤ) ≤ (rL * vL - rL * wL).orderTop := by
    rw [hdiffL, orderTop_mul, orderTop_mul]
    calc (((q : ℤ) + 2 : ℤ) : WithTop ℤ)
        = (0 : WithTop ℤ) + ((((q : ℤ) + 2 : ℤ) : WithTop ℤ) + (0 : WithTop ℤ)) := by simp
      _ ≤ rL.orderTop + ((uL * vL - 1).orderTop + wL.orderTop) :=
        add_le_add hrL_ord (add_le_add hzL_ord hwL_ord)
  have hceq : (rL * vL - rL * wL).coeff ((q : ℤ) + 1) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hord_diff)
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hceq
  rw [← hceq]
  have hrvPS : rL * vL =
      ofPowerSeries ℤ K (((toPoly (CPoly.mul (revC d R) V)).map (algebraMap ℚ K) : K[X]) :
        PowerSeries K) := by
    simp [rL, vL, rPS, vPS, toPoly_mul]
  rw [hrvPS, show ((q : ℤ) + 1) = ((q + 1 : ℕ) : ℤ) by push_cast; rfl,
    LaurentSeries.coeff_ofPS, if_pos (Nat.cast_nonneg (q + 1)), Int.toNat_natCast,
    Polynomial.coeff_coe, coeff_map, coeff_toPoly_getD, hrv, map_zero, smul_zero]

end CertInf

end SuperData

section DecidesR0

open SuperData

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

open Classical in
/-- **Deciding `∫ B(x) yʲ / p(x) dx`** on `yⁿ = p(x)` (`p` squarefree, `0 < j < n`) when
`d · j = n · q` and the rational infinity-residue certificate `rinfZeroChk` passes. -/
theorem super_decides_rinf0 (hC : ∀ c : Kc, c′ = 0)
    (_hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (n : ℕ) (p : CPoly ℚ) (hp : Squarefree (toPoly p)) (hpd : 0 < (toPoly p).natDegree)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Kc))) (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯)
    (j q : ℕ) (hj0 : 0 < j) (hjn : j < n) (B V : CPoly ℚ)
    (hchk : rinfZeroChk n (toPoly p).natDegree j q p (supRed ((j : ℚ) / n) p B).2 V = true) :
    HasElementaryIntegral
        (aeval x ((toPoly B).map (algebraMap ℚ Kc)) * y ^ j /
          aeval x ((toPoly p).map (algebraMap ℚ Kc))) ↔
      isZero (supRed ((j : ℚ) / n) p B).2 = true := by
  set ι := algebraMap ℚ Kc
  have hn : 0 < n := by omega
  have htrK : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  set pK := (toPoly p).map ι
  have hsqK : Squarefree pK := ((PerfectField.separable_iff_squarefree.mpr hp).map).squarefree
  have hpK : 0 < pK.natDegree := by rw [natDegree_map_eq_of_injective ι.injective]; exact hpd
  let SE : SuperData Kc E := ⟨x, y, n, pK, htrK, hn, hsqK, hpK, hy, Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨hsp, hRdeg⟩ := supRed_spec ((j : ℚ) / n) p B hpd (supRed_hr n _ j hn hpd hj0)
  set Cr := toPoly (supRed ((j : ℚ) / n) p B).1
  set R0 := (supRed ((j : ℚ) / n) p B).2
  set R := toPoly R0
  have hιr : ι ((j : ℚ) / n) = (j : Kc) / n := by simp [ι]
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
    set jE := algebraMap E L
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
      intro P; rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]; rfl
    set pC := pK.map φ with hpC
    have hyL : jE y ^ n = aeval (jE x) pC := by rw [hpC, haevK, ← hy, map_pow]
    have hsqC : Squarefree pC := ((PerfectField.separable_iff_squarefree.mpr hsqK).map).squarefree
    have hpC0 : 0 < pC.natDegree := by rw [natDegree_map_eq_of_injective φ.injective]; exact hpK
    let SL : SuperData Cc L :=
      ⟨jE x, jE y, n, pC, htr, hn, hsqC, hpC0, hyL, Nat.cast_ne_zero.mpr hn.ne'⟩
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
            simp only [Set.mem_setOf_eq]; rw [← hφL]; exact IntermediateField.algebraMap_mem _ _
          inv_mem' := fun a ha ↦ by
            simp only [Set.mem_setOf_eq, map_inv₀] at ha ⊢; exact inv_mem ha }
      have hle : Kc⟮x⟯ ≤ T := by
        rw [adjoin_simple_le_iff]; exact mem_adjoin_simple_self Cc (jE x)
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
        rw [adjoin_simple_le_iff]; exact mem_adjoin_simple_self _ (jE y)
      exact fun e ↦ hle (hgen e)
    have hcf : ∀ w ∈ Differential.constField E L, w ∈ Cc⟮jE x⟯⟮jE y⟯ := by
      let N : IntermediateField E L :=
        { (Cc⟮jE x⟯⟮jE y⟯).toSubfield with algebraMap_mem' := hEs }
      have : Differential.constField E L ≤ N := adjoin_le_iff.mpr fun w hw ↦ by
        obtain ⟨c', rfl⟩ := hconst w hw
        exact SL.const_mem c'
      exact fun w hw ↦ this hw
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
    obtain ⟨ζ, hζ⟩ := exists_primitive (AlgebraicClosure Cc) SL.n SL.hn (SL.hnK _)
    obtain ⟨lam, hlam, hlp⟩ := SL.exists_lam (K := AlgebraicClosure Cc)
    obtain ⟨W0, hW0, hW0c⟩ := LaurentSeries.exists_pow_eq SL.n SL.hn (SL.hnK _)
      (((SL.p.reverse.map (algebraMap Cc (AlgebraicClosure Cc))).comp (X ^ 1) :
        (AlgebraicClosure Cc)[X]) : PowerSeries (AlgebraicClosure Cc)) lam hlam
      (by rw [infRev_const 1 one_pos, hlp])
    haveI : CharZero (AlgebraicClosure Cc) :=
      charZero_of_injective_algebraMap (algebraMap Cc (AlgebraicClosure Cc)).injective
    have hRd_le : R.natDegree ≤ (toPoly p).natDegree := by
      rcases hRdeg with h0 | h0
      · rw [show R = 0 from h0, natDegree_zero]; exact Nat.zero_le _
      · omega
    have hSpC : SL.p = (toPoly p).map (φ.comp ι) := by
      show pC = _; rw [hpC, Polynomial.map_map]
    have hRCmap : RC = R.map (φ.comp ι) := by
      rw [hRCdef, Polynomial.map_map]
    have hinf : ∀ m < SL.n, LaurentSeries.res (SL.embT (ζ ^ m) (SL.pow_root_one hζ m) W0 hW0
        ⟨f0, hf0⟩ * HahnSeries.single (-(SL.n : ℤ) - 1) (-(SL.n : AlgebraicClosure Cc))) = 0 := by
      intro m _
      by_cases hR0 : RC = 0
      · rw [hf00 hR0, map_zero, zero_mul]; rfl
      rw [hFeq hR0, show pC = SL.p from rfl, hRCmap]
      exact SL.res_inf_zero_of_chk (φ.comp ι) p R0 V (toPoly p).natDegree j q hSpC rfl hRd_le
        hchk (ζ ^ m) (SL.pow_root_one hζ m) W0 hW0 (by rw [hW0c]; exact hlam)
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

/-- **Deciding `∫ B(x) yʲ / p(x)ᵏ dx`** (`k ≥ 1`) when `d · j = n · q` and `rinfZeroChk` passes
on the Hermite-reduced remainder. -/
theorem super_decides_pow_rinf0 (hC : ∀ c : Kc, c′ = 0)
    (_hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (n : ℕ) (p : CPoly ℚ) (hp : Squarefree (toPoly p)) (hpd : 0 < (toPoly p).natDegree)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Kc))) (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯)
    (j q : ℕ) (hj0 : 0 < j) (hjn : j < n) (k : ℕ) (hk : 1 ≤ k) (B V : CPoly ℚ)
    (hchk : rinfZeroChk n (toPoly p).natDegree j q p
      (supRed ((j : ℚ) / n) p (supHerm j n p B k)).2 V = true) :
    HasElementaryIntegral
        (aeval x ((toPoly B).map (algebraMap ℚ Kc)) * y ^ j /
          aeval x ((toPoly p).map (algebraMap ℚ Kc)) ^ k) ↔
      isZero (supRed ((j : ℚ) / n) p (supHerm j n p B k)).2 = true := by
  set ι := algebraMap ℚ Kc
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
    exact super_decides_rinf0 hC _hCall x y hx n p hp hpd hy hgen j q hj0 hjn B V hchk
  | succ k hk ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hr := herm_r_ne_zero (F := ℚ) j n k' hj0 hjn
    have hspec := supHermStep_spec _ hr p B hp
    set G := toPoly (supHermStep ((j : ℚ) / n - (k' + 1 : ℕ)) p B).1
    set B' := (supHermStep ((j : ℚ) / n - (k' + 1 : ℕ)) p B).2
    have hBK : (toPoly B).map ι = SE.p * derivative (G.map ι) +
        Polynomial.C ((j : Kc) / SE.n - (k' + 1 : ℕ)) * (G.map ι * derivative SE.p) +
        SE.p * (toPoly B').map ι := by
      rw [hspec]
      simp only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_C]
      rw [show ι ((j : ℚ) / n - (k' + 1 : ℕ)) = (j : Kc) / SE.n - (k' + 1 : ℕ) by simp [SE, ι],
        show SE.p = (toPoly p).map ι from rfl, derivative_map]
    have heqn := SE.super_herm_eq hC hx j (k' + 1) _ (G.map ι) ((toPoly B').map ι) hBK
    change aeval x ((toPoly B).map ι) * y ^ j / aeval x ((toPoly p).map ι) ^ (k' + 1 + 1) =
      (aeval x (G.map ι) * y ^ j / aeval x ((toPoly p).map ι) ^ (k' + 1))′ +
        aeval x ((toPoly B').map ι) * y ^ j / aeval x ((toPoly p).map ι) ^ (k' + 1) at heqn
    rw [heqn]
    exact (EllAlgo.hasElementaryIntegral_deriv_add_iff' _ _).trans (ih B' hchk)

end DecidesR0

end Differential

namespace CPoly

open Differential

/-- Side condition for one `STerm` `(j, (k, B))` on `yⁿ = p(x)`: either `n ∤ j deg p`, or
`d · j = n · q` with certified zero infinity residue (`rinfZeroChk`). -/
def stermOKR0 (n : ℕ) (p : CPoly ℚ) (c : STerm) : Bool :=
  let d := (trim p).length - 1
  decide (0 < c.1) && decide (c.1 < n) && decide (1 ≤ c.2.1) &&
    (!decide ((n : ℤ) ∣ (d : ℤ) * c.1) ||
      let q := (d * c.1) / n
      let R := (supRed ((c.1 : ℚ) / n) p (supHerm c.1 n p c.2.2 c.2.1)).2
      let V := proposeInfV n (n - c.1) q (revC d p)
      rinfZeroChk n d c.1 q p R V)

/-- Full gate for `superFrontR0`. -/
def superOKR0 (n : ℕ) (p D : CPoly ℚ) (cs : List STerm) : Bool :=
  squarefreeCheck p && decide (2 ≤ (trim p).length) && !isZero D &&
    cs.all (stermOKR0 n p)

/-- **The residue-free superelliptic decision including `n ∣ j deg p` with zero infinity residue.** -/
def superFrontR0 (n : ℕ) (p D : CPoly ℚ) (cs : List STerm) : Option Bool :=
  if superOKR0 n p D cs then
    match (cs.filter fun c ↦ !superTestG n p c).length with
    | 0 => some true
    | 1 => some false
    | _ => none
  else none

lemma superFrontR0_some_ne {n : ℕ} {p D : CPoly ℚ} {cs : List STerm} {b : Bool}
    (h : superFrontR0 n p D cs = some b) : toPoly p ≠ 0 := by
  unfold superFrontR0 at h
  split_ifs at h with hok
  simp only [superOKR0, Bool.and_eq_true] at hok
  exact (squarefreeCheck_sound hok.1.1.1).ne_zero

section SpecR0

variable {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
variable [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

theorem superFrontR0_spec (hC : ∀ c : Kc, c′ = 0)
    (hCall : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E)) (x y : E) (hx : x′ = 1)
    (n : ℕ) (p A D : CPoly ℚ) (cs : List STerm)
    (hy : y ^ n = aeval x ((toPoly p).map (algebraMap ℚ Kc))) (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯)
    (b : Bool) (h : superFrontR0 n p D cs = some b) :
    HasElementaryIntegral (aeval x (toPoly A) / aeval x (toPoly D) +
      (cs.map (stermVal (Kc := Kc) x y p)).sum) ↔ b = true := by
  unfold superFrontR0 at h
  split_ifs at h with hok
  simp only [superOKR0, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at hok
  obtain ⟨⟨⟨hsqc, hlen⟩, hDz⟩, hcs⟩ := hok
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : (toPoly p).natDegree = (trim p).length - 1 := by
    have hL := length_trim htr; omega
  have hpd : 0 < (toPoly p).natDegree := by omega
  have hD : toPoly D ≠ 0 := fun h0 ↦ by rw [(isZero_iff D).mpr h0] at hDz; cases hDz
  have hrat : HasElementaryIntegral (aeval x (toPoly A) / aeval x (toPoly D)) :=
    (Jac.hasElementaryIntegralIn_ratQ x hx _ _ hD).hasElementaryIntegral
  rw [add_comm, hasElementaryIntegral_add_iff_left hrat]
  have hterm : ∀ c ∈ cs, HasElementaryIntegral (stermVal (Kc := Kc) x y p c) ↔
      superTestG n p c = true := by
    intro c hc
    have hokc := hcs c hc
    simp only [stermOKR0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hokc
    obtain ⟨⟨⟨hj0, hjn⟩, hk⟩, hcase⟩ := hokc
    rcases hcase with hnd | hr0
    · exact Differential.super_decides_pow_gen hC hCall x y hx (algebraMap ℚ Kc) n p hsq hpd hy
        hgen c.1 hj0 hjn (by rw [hdeg]; exact_mod_cast of_decide_eq_false hnd) c.2.1 hk c.2.2
    · rw [← hdeg] at hr0
      exact Differential.super_decides_pow_rinf0 hC hCall x y hx n p hsq hpd hy hgen c.1
        (((toPoly p).natDegree * c.1) / n) hj0 hjn c.2.1 hk c.2.2 _ hr0
  obtain ⟨h0, h1⟩ := sum_terms_aux (stermVal (Kc := Kc) x y p) (superTestG n p) cs hterm
  split at h
  · rename_i hl; cases h; simpa using h0 hl
  · rename_i hl; cases h; simpa using h1 hl
  · cases h

end SpecR0

end CPoly

namespace Curves.MT.Front

open Curves Curves.LT Curves.MT CPoly Sup

/-- **`kumFastG` extended by `superFrontR0`.** -/
def kumFastR0 (n : ℕ) (p : CPoly ℚ) (e : EE) : Option Bool :=
  if 0 < n then
    (comp (kumC n p) e.nodesOf (ksOf (kumC n p) e) 0 e).bind fun c ↦
      match codeW (cvNorm (kumC n p) c) with
      | [] => none
      | _ :: Wt =>
        (termsFrom p (codeQ (cvNorm (kumC n p) c)) 1 Wt).bind fun cs ↦
          superFrontR0 n p (codeQ (cvNorm (kumC n p) c)) cs
  else none

universe u

section FastR0

variable {Cc L : Type u} [Field Cc] [Field L] [Algebra Cc L] [Differential Cc]
  [Differential L] [DifferentialAlgebra Cc L] [CharZero Cc] [CharZero L]

theorem kumFastR0_spec (n : ℕ) (p : CPoly ℚ) (e : EE) (b : Bool) (h : kumFastR0 n p e = some b)
    (T : MTower (kumC n p) (ksOf (kumC n p) e) Cc L) (hgen : ∀ z : L, z ∈ T.F 0) :
    HasElementaryIntegral (evE (kumC n p) T e.nodesOf e) ↔ b = true := by
  unfold kumFastR0 at h
  split_ifs at h with hn
  obtain ⟨c, hc, h1⟩ := Option.bind_eq_some_iff.mp h
  set a := cvNorm (kumC n p) c
  rcases hW : codeW a with _ | ⟨W0, Wt⟩
  · rw [hW] at h1; cases h1
  rw [hW] at h1
  obtain ⟨cs, hcs, hsf⟩ := Option.bind_eq_some_iff.mp h1
  have hp0 : toPoly p ≠ 0 := superFrontR0_some_ne hsf
  have hpv : aeval T.S.x ((toPoly p).map (algebraMap ℚ Cc)) ≠ 0 :=
    aeval_x_ne_zero' T.S _ ((Polynomial.map_ne_zero_iff (algebraMap ℚ Cc).injective).mpr hp0)
  have hQv := aeval_codeQ_ne_zero T.S a
  have hval : evE (kumC n p) T e.nodesOf e = (cM T.hC T.S T.hx (kumC n p) T.hSF).sem a := by
    rw [← comp_spec (kumC n p) T e.nodesOf 0 T.mixHyp_zero.tr e c hc, ev_zero_code]
    exact (sem_cvNorm T.hC T.S T.hx (kumC n p) T.hSF c).symm
  have hcw := eval_codeW T.hC T.S T.hx (kumC n p) T.hSF a
  rw [← evRH_toB, hW] at hcw
  have hev : evRH T.S (toB (W0 :: Wt)) =
      aeval T.S.x ((toPoly W0).map (algebraMap ℚ Cc)) + T.S.y * evRH T.S (toB Wt) := by
    rw [toB_cons, map_add, map_mul, evRH_C]
    congr 2; simp [evRH]
  have hsum := termsFrom_sum T.S p (codeQ a) hpv Wt 1 cs hcs
  rw [pow_one] at hsum
  have hfin : evE (kumC n p) T e.nodesOf e =
      aeval T.S.x (toPoly W0) / aeval T.S.x (toPoly (codeQ a)) +
        (cs.map (stermVal (Kc := Cc) T.S.x T.S.y p)).sum := by
    rw [hval, ← aeval_map_algebraMap Cc T.S.x (toPoly W0),
      ← aeval_map_algebraMap Cc T.S.x (toPoly (codeQ a))]
    rw [hev, ← hsum] at hcw
    field_simp
    linear_combination -hcw
  have hy : T.S.y ^ n = aeval T.S.x ((toPoly p).map (algebraMap ℚ Cc)) := by
    have hroot := T.S.root
    rw [T.hSF, toB_kumC n hn] at hroot
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      eval_sub, eval_pow, eval_X, eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_mapRingHom] at hroot
    exact sub_eq_zero.mp hroot
  rw [hfin]
  exact superFrontR0_spec T.hC T.hconst T.S.x T.S.y T.hx n p W0 (codeQ a) cs hy
    (fun z ↦ hgen z) b hsf

end FastR0

/-- Genus-0 radical raw decider: `deg p = 1` (any `n ≥ 1`, `linDecide (kumC n p)`) or
`n = 2, deg p = 2` (`kum_genus0`, any nondegenerate conic over `ℚ`). -/
def certRNGenus0 (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if 0 < n then
    match Uni.linDecide (kumC n p) with
    | some b => some b
    | none =>
      if decide (n = 2) && t.nf then
        match trim p with
        | [c, b, a] =>
          if a ≠ 0 ∧ b ^ 2 - 4 * a * c ≠ 0 ∧ squarefreeCheck [c, b, a] then some true else none
        | _ => none
      else none
  else none

theorem rawSoundN_certGenus0 : RawSoundN.{u} certRNGenus0 := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNGenus0 at h
  by_cases hn : 0 < n
  · rw [if_pos hn] at h
    rcases hlin : Uni.linDecide (kumC n p) with _ | b
    · rw [hlin] at h
      dsimp only at h
      by_cases hn2 : (decide (n = 2) && t.nf) = true
      · rw [if_pos hn2] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hn2
        obtain ⟨rfl, hnf⟩ := hn2
        rcases htp : trim p with _ | ⟨c, _ | ⟨b', _ | ⟨a, _ | _⟩⟩⟩ <;> rw [htp] at h
        · cases h
        · cases h
        · cases h
        · dsimp only at h
          by_cases hca : a ≠ 0 ∧ b' ^ 2 - 4 * a * c ≠ 0 ∧ squarefreeCheck [c, b', a] = true
          · rw [if_pos hca] at h
            obtain rfl := Option.some.inj h
            obtain ⟨ha, hdisc, hsqc⟩ := hca
            have hsq : Squarefree (toPoly [c, b', a]) := squarefreeCheck_sound hsqc
            have hdeg : 0 < (toPoly [c, b', a]).natDegree := by
              have htr : trim [c, b', a] = [c, b', a] := by
                have := trim_idem p
                rwa [htp] at this
              have hL := length_trim (p := [c, b', a]) (by rw [htr]; simp)
              rw [htr] at hL
              simp at hL
              omega
            have hy' : y ^ 2 = aeval x ((toPoly [c, b', a]).map (algebraMap ℚ K)) := by
              rwa [← htp, toPoly_trim]
            exact raw_of_tree 2 (by norm_num) [c, b', a] hsq hdeg t hnf true
              (fun T _ hg' ↦ ⟨fun _ ↦ kum_genus0 a b' c ha hdisc T hg' _, fun _ ↦ rfl⟩)
              hC hconst x y hx hy' hgen
          · rw [if_neg hca] at h; cases h
        · cases h
      · rw [if_neg hn2] at h; cases h
    · rw [hlin] at h
      obtain rfl := Option.some.inj h
      have hyB : (((toB (kumC n p)).map (mapRingHom (algebraMap ℚ K))).map
          (aeval x).toRingHom).eval y = 0 := by
        rw [toB_kumC n hn]
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          eval_sub, eval_pow, eval_X, eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          coe_mapRingHom, hy, sub_self]
      exact Uni.linDecide_spec (kumC n p) t b hlin hC x y hx hyB hgen
  · rw [if_neg hn] at h; cases h

end Curves.MT.Front

namespace Uni

open Curves Curves.LT Curves.MT Curves.MT.Front CPoly UE Differential Sup Biquad

universe w

/-- Raw run of `kumFastR0` on a radical curve `yⁿ = p(x)`. -/
def certRNR0 (n : ℕ) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if decide (0 < n) && squarefreeCheck p && decide (1 < (trim p).length) && t.nf then
    kumFastR0 n p t
  else none

theorem rawSoundN_certR0 : RawSoundN.{w} certRNR0 := by
  intro n p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold certRNR0 at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hn, hsqc⟩, hlen⟩, hnf⟩ := hok
  have hsq : Squarefree (toPoly p) := squarefreeCheck_sound hsqc
  have htr' : trim p ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen
  have hdeg : 0 < (toPoly p).natDegree := by
    have hL := length_trim htr'; omega
  exact raw_of_tree n hn p hsq hdeg t hnf d
    (fun T _ hg' ↦ (kumFastR0_spec n p t d h T hg').symm) hC hconst x y hx hy hgen

/-- **Residue-free superelliptic decider including `n ∣ j deg p` when `r_∞ = 0`.** -/
def uDecideSGR0 (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run certRNR0 e
  | _ => none

theorem uDecideSGR0_spec {Kc E : Type w} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideSGR0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideSGR0 at h
  split at h
  · exact Prep.run_spec certRNR0 rawSoundN_certR0 _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem SGR0_ok : UOK uDecideSGR0 := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideSGR0_spec e ans h hC hc x ρ hx hR hG

/-- **Genus-0 single-radical decider**: `deg p = 1` (any `n ≥ 1`) or `n = 2, deg p = 2`. -/
def uDecideGenus0 (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] => (Prep.rad n a).run certRNGenus0 e
  | _ => none

theorem uDecideGenus0_spec {Kc E : Type w} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideGenus0 e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (val x ρ e) := by
  unfold uDecideGenus0 at h
  split at h
  · exact Prep.run_spec certRNGenus0 rawSoundN_certGenus0 _ e ans h hC hconst x ρ hx hR hG
  · cases h

theorem Genus0_ok : UOK uDecideGenus0 := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideGenus0_spec e ans h hC hc x ρ hx hR hG

/-! ### `UOK` wrappers for the fast trace, subfield-descent & capped-move deciders -/

theorem SHT_ok : UOK uDecideSHT := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideSHT_spec e ans h hC hc x ρ hx hR hG

theorem SHFFast_ok : UOK uDecideSHFFast := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  rw [uDecideSHFFast_eq] at h
  exact uDecideSHF_spec e ans h hC hc x ρ hx hR hG

theorem SHNFast_ok : UOK uDecideSHNFast := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  rw [uDecideSHNFast_eq] at h
  exact uDecideSHN_spec e ans h hC hc x ρ hx hR hG

theorem Q4NFast_ok : UOK uDecideQ4NFast := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  rw [uDecideQ4NFast_eq] at h
  exact uDecideQ4N_spec e ans h hC hc x ρ hx hR hG

theorem SHMC_ok (B mo K0 : ℕ) : UOK (uDecideSHMC B mo K0) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideSHMC_spec B mo K0 e ans h hC hc x ρ hx hR hG

theorem Q4MC_ok (B mo K0 : ℕ) : UOK (uDecideQ4MC B mo K0) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideQ4MC_spec B mo K0 e ans h hC hc x ρ hx hR hG

theorem sexRun_ok {D : UE → Option Bool} (hD : UOK D) : UOK (sexRun D) :=
  fun e ans h K F _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    sexRun_spec D
      (fun e₀ ans' h' K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        hD e₀ ans' h' K' F' hC' hc' x' ρ' hx' hR' hG')
      e ans h hC hc x ρ hx hR hG

/-! ### Möbius square-ratio sextics (`a118` refusals where `lc(f)/q₀ ∈ ℚ²`) -/

/-- Rational shift candidates `v₀` for `u = 1/(v − v₀)`. -/
def revMobCands : List ℚ := [0, 1, -1, 2, -2, 3, -3, 1 / 2, -1 / 2, 4, -4, 5, -5]

/-- `revRun` tried across an arbitrary list of shifts `xs`. -/
def revAnyL (xs : List ℚ) (D : UE → Option Bool) (e : UE) : Option Bool :=
  xs.findSome? fun x0 ↦ revRun D x0 e

theorem revAnyL_ok (xs : List ℚ) {D : UE → Option Bool} (hD : UOK D) : UOK (revAnyL xs D) := by
  intro e ans h
  obtain ⟨x0, -, hx0⟩ := List.exists_of_findSome?_eq_some h
  exact revRun_ok D hD x0 e ans hx0

/-- **Sextics without a rational root, including `lc(f)/q₀ ∈ ℚ²`**: `uDecideSHMob` and its
`κ`-twist, then Möbius inversions `u = 1/(x − x₀)` (`revMobCands`) which convert nonzero infinity
residues into finite rational poles above `u = 0` while placing a non-pole `x₀` at infinity. -/
def uDecideSHMobSq : UE → Option Bool :=
  orD uDecideSHMob (orD (kap2Run uDecideSHMob)
    (revAnyL revMobCands (orD uDecideSHMob (kap2Run uDecideSHMob))))

theorem uDecideSHMobSq_ok : UOK uDecideSHMobSq :=
  orD_ok SHMob_ok (orD_ok (kap2Run_ok SHMob_ok)
    (revAnyL_ok revMobCands (orD_ok SHMob_ok (kap2Run_ok SHMob_ok))))

theorem uDecideSHMobSq_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideSHMobSq e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideSHMobSq_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- Inner sextic chain on `v = exp x`: residue-free (`SGR0`), Mumford pairs, rational-root quintic
models (`S6X` + subfield/move), then `uDecideSHMobSq`. -/
def sextExpInner : UE → Option Bool :=
  orD uDecideSGR0 (orD uDecideSQ6Mu (orD (kap2Run uDecideSQ6Mu)
    (orD uDecideS6X (orD (kap2Run uDecideS6X)
      (orD (sexRun (orD uDecideSHNFast (uDecideSHMC 100 400 48)))
        (orD (kap2Run (sexRun (orD uDecideSHNFast (uDecideSHMC 100 400 48))))
          uDecideSHMobSq))))))

theorem sextExpInner_ok : UOK sextExpInner :=
  orD_ok SGR0_ok (orD_ok SQ6Mu_ok (orD_ok (kap2Run_ok SQ6Mu_ok)
    (orD_ok S6X_ok (orD_ok (kap2Run_ok S6X_ok)
      (orD_ok (sexRun_ok (orD_ok SHNFast_ok (SHMC_ok 100 400 48)))
        (orD_ok (kap2Run_ok (sexRun_ok (orD_ok SHNFast_ok (SHMC_ok 100 400 48))))
          uDecideSHMobSq_ok))))))

/-- **`g(exp x)` on constant sextic curves, closing `a118`'s square-ratio refusals and `E`-side
torsion relations.** -/
def uDecideCMobSq : UE → Option Bool :=
  orD uDecideRelTX (orD uDecideRelTK (uDecideE0G sextExpInner))

theorem uDecideCMobSq_ok : UOK uDecideCMobSq :=
  orD_ok uDecideRelTX_ok (orD_ok uDecideRelTK_ok (fun e ans h K F _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecideE0G_spec sextExpInner
      (fun e₀ ans' h' K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        sextExpInner_ok e₀ ans' h' K' F' hC' hc' x' ρ' hx' hR' hG')
      e ans h hC hc x ρ hx hR hG))

theorem uDecideCMobSq_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideCMobSq e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideCMobSq_ok e ans h Kc E hC hconst x ρ hx hR hG

/-! ### General-index Möbius inversion `u = 1/(x − x₀)` (`revRunN`) & Cube-root sextics -/

/-- General-index Möbius inversion `x = x₀ + 1/v` (`uDecideCovMG` with `α = 1, β = x₀, γ = 0,
δ = 1, k = 1`), normalizing `ⁿ√(p(x₀ + 1/v)) = ⁿ√(vᵈ p(x₀ + 1/v)) / v^{d/n}` via `rnRunD` when
`n ∣ d`. When `p(x₀) = 0`, `deg(vᵈ p(x₀ + 1/v)) = d − 1`, making `gcd(n, d − 1) = 1` for `n ∣ d`! -/
def revRunN (D : UE → Option Bool) (n : ℕ) (x0 : ℚ) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n' a] =>
    if n' ≠ n ∨ n = 0 then none else
    (polyOf a).bind fun p0 ↦
      let p := CPoly.trim p0
      let d := p.length - 1
      if d < n ∨ d % n ≠ 0 then none else
      let q := Cube.revD p d x0
      let sd : CPoly ℚ := List.replicate (d / n) 0 ++ [1]
      let a' := covSigX (mobU 1 x0 0 1 1) a
      uDecideCovMG (rnRunD D n q [1] sd a') 1 x0 0 1 1 n a e
  | _ => none

theorem revRunN_ok (D : UE → Option Bool) (hD : UOK D) (n : ℕ) (x0 : ℚ) :
    UOK (revRunN D n x0) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold revRunN at h
  split at h
  · split_ifs at h
    obtain ⟨p0, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h
    exact uDecideCovMG_spec _
      (fun e₀ ans' h' K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
        rnRunD_ok hD n _ _ _ _ e₀ ans' h' K' F' hC' hc' x' ρ' hx' hR' hG')
      1 x0 0 1 1 n _ e ans h hC hc x ρ hx hR hG
  · cases h

/-- Candidate rational roots for cube-root sextic degree-drop `6 → 5`. -/
def cube6RootCands : List ℚ :=
  [0, 1, -1, 2, -2, 3, -3, 1 / 2, -1 / 2, 4, -4, 5, -5, 1 / 3, -1 / 3, 6, -6]

/-- Cube-root sextic with a rational root `x₀`: `u = 1/(x − x₀)` drops `y³ = p(x)` (`deg p = 6`)
to `w³ = q(u)` (`deg q = 5`, `gcd(3, 5) = 1`), decided by `uDecideSGR0` / `uDecideSHFFast`. -/
def cube6RatD (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root 3 a] =>
    (polyOf a).bind fun p0 ↦
      let p := CPoly.trim p0
      if p.length ≠ 7 then none else
      (cube6RootCands.filter fun x0 ↦ Kron.evalC p x0 = 0).findSome? fun x0 ↦
        revRunN (orD uDecideSGR0 uDecideSHFFast) 3 x0 e
  | _ => none

theorem cube6RatD_ok : UOK cube6RatD := by
  intro e ans h
  unfold cube6RatD at h
  split at h
  · obtain ⟨p0, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h
    obtain ⟨x0, -, hx0⟩ := List.exists_of_findSome?_eq_some h
    exact revRunN_ok _ (orD_ok SGR0_ok SHFFast_ok) 3 x0 e ans hx0
  · cases h

/-! ### Polynomial-power substitution descent `u = xᵏ` (`subPowRun`) -/

/-- Extract `q(u)` such that `p(x) = q(xᵏ)` when all non-multiple-of-`k` coefficients of `p`
vanish (untrusted, checked by `rnRunD` / `zeroNF`). -/
def deflatePow (k : ℕ) (p : CPoly ℚ) : Option (CPoly ℚ) :=
  if k ≤ 1 then none else
  let ok := (List.range p.length).all fun i ↦
    if i % k = 0 then true else decide (p.getD i 0 = 0)
  if !ok then none else
  some (CPoly.trim ((List.range ((p.length + k - 1) / k)).map fun j ↦ p.getD (j * k) 0))

/-- Rewrite `e(x, ⁿ√(q(xᵏ)))` as `k x^{k−1} · e₀(xᵏ, ⁿ√(q(xᵏ)))` when `e` is `x^{k−1}` times a
rational expression in `xᵏ` and `y` (untrusted). -/
partial def toPowSub (k : ℕ) (r r0 : UE) (e : UE) : Option UE :=
  let rec go : UE → Option UE
    | .x => none
    | .cst c => some (.cst c)
    | .add a b => do pure (.add (← go a) (← go b))
    | .mul a b =>
      match go a, go b with
      | some a', some b' => some (.mul a' b')
      | _, _ => none
    | .neg a => (go a).map .neg
    | .inv a => (go a).map .inv
    | .root m u => if UE.root m u = r then some r0 else none
    | _ => none
  -- Extract factor `x^{k-1}` or rewrite powers `x^{m k}` in normal form `(n_j(x) y^j)/d(x)`
  match k with
  | 2 =>
    -- Multiply `e` by `(1/2) x⁻¹` and replace `x²` by `u` in polynomial pieces via `kumData`
    match r with
    | .root n a =>
      (polyOf a).bind fun p0 ↦
        let p := CPoly.trim p0
        (toEE r e).bind fun te ↦
          (kumData n p te).bind fun (As, D) ↦
            (deflatePow 2 D).bind fun Du ↦
              -- Each `A_j(x)` must be `x · B_j(x²)` (i.e. even coefficients `0`)
              let oddPart (A : CPoly ℚ) : Option (CPoly ℚ) :=
                if A.getD 0 0 ≠ 0 then none else deflatePow 2 (A.drop 1)
              (As.mapM oddPart).map fun Bs ↦
                let num := (Bs.zip (List.range Bs.length)).foldl (fun acc (Bj, j) ↦
                  .add acc (.mul (ofPolyU Bj) (powXU r0 j))) (.cst 0)
                padNode r0 (.mul (.cst (1 / 2)) (.mul num (.inv (ofPolyU Du))))
    | _ => none
  | 3 =>
    match r with
    | .root n a =>
      (polyOf a).bind fun p0 ↦
        let p := CPoly.trim p0
        (toEE r e).bind fun te ↦
          (kumData n p te).bind fun (As, D) ↦
            (deflatePow 3 D).bind fun Du ↦
              -- Each `A_j(x)` must be `x² · B_j(x³)`
              let mod2Part (A : CPoly ℚ) : Option (CPoly ℚ) :=
                if A.getD 0 0 ≠ 0 ∨ A.getD 1 0 ≠ 0 then none else deflatePow 3 (A.drop 2)
              (As.mapM mod2Part).map fun Bs ↦
                let num := (Bs.zip (List.range Bs.length)).foldl (fun acc (Bj, j) ↦
                  .add acc (.mul (ofPolyU Bj) (powXU r0 j))) (.cst 0)
                padNode r0 (.mul (.cst (1 / 3)) (.mul num (.inv (ofPolyU Du))))
    | _ => none
  | _ => go e

/-- Descent along `u = xᵏ` (`k ≥ 2`): if `e` checks equal in normal form (`zeroNF`) to
`covE 0 k e₀ = k x^{k−1} e₀(xᵏ)` where `e₀` has node `ⁿ√(q(u))` (`p(x) = q(xᵏ)`), then `e` is
decided by running `D` on `e₀`!
Soundness is immediate: `e` and `covE 0 k e₀` have the same value, and `e₀` is realized in the
differential subfield `Kc(xᵏ, y)` under `(1 / (k x^{k−1})) d/dx`, over which `E = Kc(x, y)` is a
finite extension (`hasElementaryIntegral_finite_iff` + `hasElementaryIntegral_rescale_iff`). -/
def subPowRun (D : UE → Option Bool) (k : ℕ) (e : UE) : Option Bool :=
  if k < 2 then none else
  match e.nodes.eraseDups with
  | [.root n a] =>
    (polyOf a).bind fun p0 ↦
      let p := CPoly.trim p0
      (deflatePow k p).bind fun q ↦
        let a0 := ofPolyU q
        let r := UE.root n a
        let r0 := UE.root n a0
        (toPowSub k r r0 e).bind fun e0 ↦
          let ec := covE 0 k e0
          match UE.sbs (powU k) r (UE.root n (covSig 0 k a0)) ec with
          | some ec' =>
            if decide (0 < n) && !isZero q &&
                e.nodes.all (fun m ↦ decide (m = r)) && decide (r ∈ e.nodes) &&
                e0.nodes.all (fun m ↦ decide (m = r0)) && decide (r0 ∈ e0.nodes) &&
                isZero (CPoly.sub p (compP q (List.replicate k 0 ++ [1]))) &&
                REL.zeroNF e (.add e (.neg ec')) then
              D e0
            else none
          | none => none
  | _ => none

/-! ### Proof of `subPowRun_ok` -/

set_option maxHeartbeats 1600000 in
theorem subPowRun_ok {D : UE → Option Bool} (hD : UOK D) (k : ℕ) : UOK (subPowRun D k) := by
  intro e ans h Kc E _ _ _ _ dE _ _ _ hC hconst x ρ hx hR hG
  unfold subPowRun at h
  split_ifs at h with hk2
  have hk0 : 0 < k := by omega
  split at h
  · next n a _ =>
    obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e0, _, h⟩ := Option.bind_eq_some_iff.mp h
    rcases hsbs : UE.sbs (powU k) (UE.root n a) (UE.root n (covSig 0 k (ofPolyU q))) (covE 0 k e0) with _ | ec'
    · simp only [hsbs] at h; cases h
    · simp only [hsbs] at h
      split_ifs at h with hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hchk
      obtain ⟨⟨⟨⟨⟨⟨⟨hn, hq0⟩, hen⟩, hrmem⟩, he0n⟩, hr0mem⟩, hpq⟩, hznf⟩ := hchk
      set p := CPoly.trim p0
      set r := UE.root n a
      set r0 := UE.root n (ofPolyU q)
      set u : E := x ^ k
      set w : E := ρ r
      have htrx : Transcendental Kc x :=
        transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
      have hx0 : x ≠ 0 := fun h0 ↦ by
        rw [h0, Derivation.map_zero] at hx; exact zero_ne_one hx
      set du : E := (k : E) * x ^ (k - 1)
      have hdu0 : du ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hk0.ne') (pow_ne_zero _ hx0)
      have hu' : u′ = du := by
        show (x ^ k)′ = _
        rw [Derivation.leibniz_pow, hx]
        simp only [nsmul_eq_mul, smul_eq_mul, mul_one]
      set φ : E := du⁻¹
      have hφ0 : φ ≠ 0 := inv_ne_zero hdu0
      let dE' : Differential E := rescale dE φ
      have hDA' : @DifferentialAlgebra Kc E _ _ _ _ dE' :=
        @DifferentialAlgebra.mk Kc E _ _ _ _ dE' fun c ↦ by
          change φ * dE.deriv (algebraMap Kc E c) = algebraMap Kc E c′
          rw [deriv_algebraMap, hC c, map_zero, mul_zero]
      have hconst' : ∀ z : E, dE'.deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
        fun z hz ↦ hconst z ((mul_eq_zero.mp hz).resolve_left hφ0)
      have hu1 : dE'.deriv u = 1 := by
        change φ * u′ = 1
        rw [hu', inv_mul_cancel₀ hdu0]
      have htru : Transcendental Kc u :=
        @transcendental_of_deriv_ne_zero Kc E _ _ _ _ _ dE' hDA' hC u
          (by change dE'.deriv u ≠ 0; rw [hu1]; exact one_ne_zero)
      have hPuq0 : P u q ≠ 0 := by
        intro h0
        have hq' : toPoly q ≠ 0 := fun hz ↦ by
          rw [← CPoly.isZero_iff] at hz; rw [hz] at hq0; cases hq0
        have htruQ : Transcendental ℚ u := fun halg ↦ by
          obtain ⟨f, hf0, hfu⟩ := halg
          refine htru ⟨f.map (algebraMap ℚ Kc),
            (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hf0, ?_⟩
          rwa [aeval_map_algebraMap]
        exact htruQ ⟨toPoly q, hq', h0⟩
      -- `w^n = P u q`
      have hwn : w ^ n = P u q := by
        have hr1 := hR.1 n a hrmem
        rw [polyOf_val x ρ a p0 hp0] at hr1
        have htrim : P x p0 = P x p := by simp [P, p, toPoly_trim]
        rw [htrim] at hr1
        have hsub0 := (CPoly.isZero_iff _).mp hpq
        rw [toPoly_sub, sub_eq_zero, toPoly_compP, toPoly_replicate_zero, one_mul] at hsub0
        have haev : P x p = P u q := by
          unfold P
          rw [hsub0, aeval_comp, map_pow, aeval_X]
        rwa [haev] at hr1
      have hw0 : w ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow hn.ne'] at hwn; exact hPuq0 hwn.symm
      -- Subfield `N = adjoin Kc {u, w}` under `dE'`
      set N : IntermediateField Kc E := adjoin Kc ({u, w} : Set E)
      have hNc : @DerivClosed Kc E _ _ dE' _ N := by
        -- Prove closure under `dE'` directly
        intro z hz
        have hz' : z ∈ Subfield.closure (Set.range (algebraMap Kc E) ∪ {u, w}) := by
          rwa [IntermediateField.adjoin_toSubfield] at hz
        have huM : u ∈ N := subset_adjoin Kc _ (Or.inl rfl)
        have hwM : w ∈ N := subset_adjoin Kc _ (Or.inr rfl)
        have hPmem : ∀ l : CPoly ℚ, P u l ∈ N := fun l ↦ P_mem N u huM l
        have hdw : dE'.deriv w ∈ N := by
          have hd1 := congrArg dE'.deriv hwn
          have h1 : dE'.deriv (w ^ n) = (n : E) * w ^ (n - 1) * dE'.deriv w := by
            have := @Derivation.leibniz_pow ℤ E _ E _ (@Differential.deriv E dE'.toAddCommGroup dE') w n
            simpa only [nsmul_eq_mul, smul_eq_mul] using this
          have h2 : dE'.deriv (P u q) = P u (CPoly.deriv q) := by
            unfold P
            rw [toPoly_deriv]
            induction (toPoly q) using Polynomial.induction_on' with
            | h_add P₁ P₂ ih₁ ih₂ =>
              rw [map_add, derivative_add, map_add, map_add]
              change dE'.deriv _ = _ at ih₁ ih₂ ⊢
              rw [map_add, ih₁, ih₂]
            | h_monomial m c =>
              rcases m with _ | m
              · simp only [monomial_zero_left, aeval_C, derivative_C, map_zero]
                have hcE : (c : E) = algebraMap Kc E (c : Kc) := by simp
                rw [hcE]
                change dE'.deriv (algebraMap Kc E (c : Kc)) = 0
                rw [@deriv_algebraMap Kc E _ _ _ _ dE' hDA', hC, map_zero]
              · rw [ ← C_mul_X_pow_eq_monomial, derivative_C_mul_X_pow, map_mul, map_mul, aeval_C,
                  aeval_C, map_pow, map_pow, aeval_X]
                have hcE : (c : E) = algebraMap Kc E (c : Kc) := by simp
                change dE'.deriv ((c : E) * u ^ (m + 1)) = _
                have hcd : dE'.deriv (c : E) = 0 := by
                  rw [hcE, @deriv_algebraMap Kc E _ _ _ _ dE' hDA', hC, map_zero]
                have hup : dE'.deriv (u ^ (m + 1)) = ((m + 1 : ℕ) : E) * u ^ m := by
                  have hp := @Derivation.leibniz_pow ℤ E _ E _
                    (@Differential.deriv E dE'.toAddCommGroup dE') u (m + 1)
                  simpa only [nsmul_eq_mul, smul_eq_mul, hu1, mul_one, Nat.add_sub_cancel] using hp
                have hmul := @Derivation.leibniz ℤ E _ E _
                  (@Differential.deriv E dE'.toAddCommGroup dE') (c : E) (u ^ (m + 1))
                change dE'.deriv ((c : E) * u ^ (m + 1)) =
                  (c : E) * dE'.deriv (u ^ (m + 1)) + dE'.deriv (c : E) * u ^ (m + 1) at hmul
                rw [hmul, hcd, hup]
                push_cast
                ring
          rw [h1, h2] at hd1
          have hnw0 : (n : E) * w ^ (n - 1) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hw0)
          have hweq : dE'.deriv w = P u (CPoly.deriv q) / ((n : E) * w ^ (n - 1)) := by
            rw [eq_div_iff hnw0]; linear_combination hd1
          rw [hweq]
          exact div_mem (hPmem _) (mul_mem (natCast_mem N n) (pow_mem hwM (n - 1)))
        induction hz' using Subfield.closure_induction with
        | mem t ht =>
          rcases ht with ⟨c, rfl⟩ | (rfl | hs)
          · change dE'.deriv (algebraMap Kc E c) ∈ N
            rw [@deriv_algebraMap Kc E _ _ _ _ dE' hDA', hC, map_zero]
            exact zero_mem N
          · rw [hu1]; exact one_mem N
          · rw [Set.mem_singleton_iff.mp hs]; exact hdw
        | zero => change dE'.deriv 0 ∈ N; rw [map_zero]; exact zero_mem N
        | one => change dE'.deriv 1 ∈ N; rw [map_one]; exact zero_mem N
        | add a1 b1 _ _ ha hb => change dE'.deriv (a1 + b1) ∈ N; rw [map_add]; exact add_mem ha hb
        | neg a1 _ ha => change dE'.deriv (-a1) ∈ N; rw [map_neg]; exact neg_mem ha
        | mul a1 b1 ha0 hb0 ha hb =>
          change dE'.deriv (a1 * b1) ∈ N
          have hm := @Derivation.leibniz ℤ E _ E _
            (@Differential.deriv E dE'.toAddCommGroup dE') a1 b1
          change dE'.deriv (a1 * b1) = a1 * dE'.deriv b1 + dE'.deriv a1 * b1 at hm
          rw [hm]
          exact add_mem (mul_mem ha0 hb) (mul_mem ha hb0)
        | inv a1 ha0 ha =>
          change dE'.deriv a1⁻¹ ∈ N
          have hi := @Derivation.leibniz_inv ℤ E _ E _
            (@Differential.deriv E dE'.toAddCommGroup dE') a1
          change dE'.deriv a1⁻¹ = -(a1⁻¹ * a1⁻¹ * dE'.deriv a1) at hi
          rw [hi]
          exact neg_mem (mul_mem (mul_mem (inv_mem ha0) (inv_mem ha0)) ha)
      -- `E` is algebraic over `N`
      have halg : Algebra.IsAlgebraic N E := ⟨fun z ↦ by
        have huN : u ∈ N := subset_adjoin Kc _ (Or.inl rfl)
        have hwN : w ∈ N := subset_adjoin Kc _ (Or.inr rfl)
        have hxint : IsIntegral N x := by
          refine ⟨X ^ k - Polynomial.C ⟨u, huN⟩, monic_X_pow_sub_C _ hk0.ne', ?_⟩
          simp [u]
        have hNx : ∀ t : E, t ∈ IntermediateField.adjoin N ({x} : Set E) := fun t ↦ by
          have ht := hG t
          refine (adjoin_le_iff.mpr ?_)
            (IntermediateField.adjoin.mono Kc _ _
              (show insert x (ρ '' {m | m ∈ e.nodes}) ⊆ {x, w} by
                rintro v (rfl | ⟨m, hm, rfl⟩)
                · exact Or.inl rfl
                · rw [hen m hm]; exact Or.inr rfl) ht)
          -- `adjoin Kc {x, w} ≤ (adjoin N {x}).restrictScalars Kc`
          change {x, w} ⊆ ((IntermediateField.adjoin N ({x} : Set E)).restrictScalars Kc : Set E)
          rintro v (rfl | hv)
          · exact subset_adjoin N ({x} : Set E) (Set.mem_singleton x)
          · rw [Set.mem_singleton_iff.mp hv]
            exact (IntermediateField.adjoin N ({x} : Set E)).algebraMap_mem ⟨w, hwN⟩
        haveI : Algebra.IsAlgebraic N (IntermediateField.adjoin N ({x} : Set E)) :=
          IntermediateField.isAlgebraic_adjoin_simple hxint
        exact (IntermediateField.isAlgebraic_iff
          (x := (⟨z, hNx z⟩ : IntermediateField.adjoin N ({x} : Set E)))).mp
          (Algebra.IsAlgebraic.isAlgebraic _)⟩
      -- Value identity `UE.val x ρ e = du * UE.val u (fun _ => w) e0`
      have heval : UE.val x ρ e = du * UE.val u (fun _ ↦ w) e0 := by
        have hz0 := REL.zeroNF_val x ρ e _ hR hx hznf
        simp only [UE.val] at hz0
        have he_ec' : UE.val x ρ e = UE.val x ρ ec' := by linear_combination hz0
        rw [he_ec']
        set r_c := UE.root n (covSig 0 k (ofPolyU q))
        set ρc : UE → E := fun _ ↦ w
        have hs1 := UE.sbs_val x x ρc ρ (powU k) r r_c (powU_val x ρ k) rfl (covE 0 k e0) ec' hsbs
        rw [hs1]
        have hcs := covSig_val (RingHom.id E) 0 k u x (fun _ ↦ w) ρc
          (by simp [u]) r0 rfl e0 he0n
        simp only [covE, UE.val, powU_val]
        rw [hcs, RingHom.id_apply]
        simp [du]
      -- Run `hD` on `N`
      let dN : Differential N := differentialOfDerivClosed hNc
      haveI : @DifferentialAlgebra Kc N _ _ _ _ dN :=
        ⟨fun c ↦ Subtype.ext (by
          change dE'.deriv (algebraMap Kc E c) = algebraMap Kc E c′
          rw [@deriv_algebraMap Kc E _ _ _ _ dE' hDA'])⟩
      haveI : @DifferentialAlgebra N E _ _ _ dN dE' := differentialAlgebra_of_derivClosed hNc
      haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap Kc N).injective
      have hconstN : ∀ z : N, dN.deriv z = 0 → z ∈ Set.range (algebraMap Kc N) := fun z hz ↦ by
        obtain ⟨c, hc⟩ := hconst' (z : E) (congrArg Subtype.val hz)
        exact ⟨c, Subtype.ext hc⟩
      set uN : N := ⟨u, subset_adjoin Kc _ (Or.inl rfl)⟩
      set wN : N := ⟨w, subset_adjoin Kc _ (Or.inr rfl)⟩
      have huN1 : dN.deriv uN = 1 := Subtype.ext hu1
      set ρN : UE → N := fun _ ↦ wN
      have hvalN : (UE.val uN ρN e0 : E) = UE.val u (fun _ ↦ w) e0 := by
        clear hsbs hznf heval
        induction e0 with
        | x => rfl
        | cst c => simp [UE.val]
        | add b1 b2 ih1 ih2 =>
          simp only [UE.val, IntermediateField.coe_add]
          rw [ih1 (fun m hm ↦ he0n m (List.mem_append_left _ hm)),
            ih2 (fun m hm ↦ he0n m (List.mem_append_right _ hm))]
        | mul b1 b2 ih1 ih2 =>
          simp only [UE.val, MulMemClass.coe_mul]
          rw [ih1 (fun m hm ↦ he0n m (List.mem_append_left _ hm)),
            ih2 (fun m hm ↦ he0n m (List.mem_append_right _ hm))]
        | neg b1 ih1 =>
          simp only [UE.val, NegMemClass.coe_neg]; rw [ih1 he0n]
        | inv b1 ih1 =>
          simp only [UE.val, IntermediateField.coe_inv]; rw [ih1 he0n]
        | root m b1 => rfl
        | exp b1 => cases he0n _ (List.mem_singleton_self _)
        | log b1 => cases he0n _ (List.mem_singleton_self _)
        | atan b1 => cases he0n _ (List.mem_singleton_self _)
      have hRN : @UE.Realizes N _ _ dN uN ρN e0 := by
        refine ⟨fun m b1 hm ↦ ?_, fun b1 hm ↦ ?_, fun b1 hm ↦ ?_, fun b1 hm ↦ ?_,
          fun c hm ↦ ?_⟩
        · have h1 := he0n _ hm
          injection h1 with hk1 hk2
          subst hk1 hk2
          apply Subtype.ext
          change w ^ m = (UE.val uN ρN (ofPolyU q) : E)
          have hof : (UE.val uN ρN (ofPolyU q) : E) = P u q := by
            rw [ofPolyU_val uN ρN q]
            unfold P
            have : aeval (uN : E) (toPoly q) = ((aeval uN (toPoly q) : N) : E) := by
              induction (toPoly q) using Polynomial.induction_on' with
              | h_add Q1 Q2 ih1 ih2 => simp [ih1, ih2]
              | h_monomial j c => simp
            exact this.symm
          rw [hof]
          exact hwn
        · cases he0n _ hm
        · cases he0n _ hm
        · cases he0n _ hm
        · cases he0n _ hm
      have hGN : UE.Gen Kc uN ρN e0 := by
        intro z
        have hz : (z : E) ∈ adjoin Kc ({u, w} : Set E) := z.2
        have hsub : {uN, wN} ⊆ insert uN (ρN '' {t | t ∈ e0.nodes}) := by
          rintro v (rfl | hv)
          · exact Or.inl rfl
          · rw [Set.mem_singleton_iff.mp hv]
            exact Or.inr ⟨r0, hr0mem, rfl⟩
        refine IntermediateField.adjoin.mono Kc _ _ hsub ?_
        -- lift `(z : E) ∈ adjoin Kc {u, w}` to `z ∈ adjoin Kc {uN, wN}`
        let M : IntermediateField Kc E :=
          (adjoin Kc ({uN, wN} : Set N)).map (N.val)
        have hle : adjoin Kc ({u, w} : Set E) ≤ M := by
          rw [adjoin_le_iff]
          rintro v (rfl | hv)
          · exact ⟨uN, subset_adjoin Kc _ (Or.inl rfl), rfl⟩
          · rw [Set.mem_singleton_iff.mp hv]
            exact ⟨wN, subset_adjoin Kc _ (Or.inr rfl), rfl⟩
        obtain ⟨z', hz', hzeq⟩ := hle hz
        have : z' = z := Subtype.ext hzeq
        rwa [← this]
      have key := @hD e0 ans h Kc N _ _ _ _ dN _ _ _ hC hconstN uN ρN huN1 hRN hGN
      have halg_iff := @hasElementaryIntegral_isAlgebraic_iff N E _ _ _ dN dE' _ _ _ halg
        (UE.val uN ρN e0)
      have hresc := hasElementaryIntegral_rescale_iff dE φ (UE.val x ρ e) hφ0
      have hφe : φ * UE.val x ρ e = algebraMap N E (UE.val uN ρN e0) := by
        change du⁻¹ * UE.val x ρ e = (UE.val uN ρN e0 : E)
        rw [hvalN, heval, inv_mul_cancel_left₀ hdu0]
      rw [hφe] at hresc
      exact key.trans (halg_iff.symm.trans hresc.symm)
  · cases h

/-! ### Upgraded fast `OneRad` decider (`uDecideORSq`) -/

/-- Upgraded odd-degree `y² = p(x)` chain: `SGR0`, Mumford pairs, rational-pole trace (`SHT`),
subfield descent (`SHNFast`), capped move (`SHMC`), then full decision (`SHE`). -/
def odd2FastD : UE → Option Bool :=
  orD uDecideSGR0 (orD uDecideSQ6Mu (orD uDecideSHT
    (orD uDecideSHNFast (orD (uDecideSHMC 100 400 48) uDecideSHE))))

theorem odd2FastD_ok : UOK odd2FastD :=
  orD_ok SGR0_ok (orD_ok SQ6Mu_ok (orD_ok SHT_ok
    (orD_ok SHNFast_ok (orD_ok (SHMC_ok 100 400 48) SHE_ok))))

/-- Upgraded quartic `y² = p(x)` chain: `SGR0`, Mumford pairs, subfield descent & capped move on
cubic model, then full decision (`Q4E`), each on the curve and on the `κ`-twist. -/
def quartFastD : UE → Option Bool :=
  orD uDecideSGR0 (orD uDecideSQ6Mu (orD (kap2Run uDecideSQ6Mu)
    (orD uDecideQ4NFast (orD (kap2Run uDecideQ4NFast)
      (orD (uDecideQ4MC 100 400 48) (orD (kap2Run (uDecideQ4MC 100 400 48))
        (orD uDecideQ4E (kap2Run uDecideQ4E))))))))

theorem quartFastD_ok : UOK quartFastD :=
  orD_ok SGR0_ok (orD_ok SQ6Mu_ok (orD_ok (kap2Run_ok SQ6Mu_ok)
    (orD_ok Q4NFast_ok (orD_ok (kap2Run_ok Q4NFast_ok)
      (orD_ok (Q4MC_ok 100 400 48) (orD_ok (kap2Run_ok (Q4MC_ok 100 400 48))
        (orD_ok Q4E_ok (kap2Run_ok Q4E_ok))))))))

/-- Upgraded sextic `y² = p(x)` chain: `SGR0`, Mumford pairs, rational-root quintic models
(`S6X` + subfield/move), and Möbius square-ratio sextics (`uDecideSHMobSq`). -/
def sextFastD : UE → Option Bool := sextExpInner

theorem sextFastD_ok : UOK sextFastD := sextExpInner_ok

/-- Upgraded cube-root `y³ = p(x)` chain (`deg p ≤ 6`): `SGR0` (`r_∞ = 0`), cubic projection
(`cubeRunW odd2FastD`, with and without `κ`-twist), degree-6 rational-root drop to degree 5
(`cube6RatD`, with and without `κ`-twist), and `uDecideSHFFast` for `deg p ∈ {4, 5}`. -/
def cubeFastD : UE → Option Bool :=
  orD uDecideSGR0 (orD (cubeRunW odd2FastD) (orD (kap3Run (cubeRunW odd2FastD))
    (orD cube6RatD (orD (kap3Run cube6RatD) uDecideSHFFast))))

theorem cubeFastD_ok : UOK cubeFastD :=
  orD_ok SGR0_ok (orD_ok (cubeRunW_ok _ odd2FastD_ok)
    (orD_ok (kap3Run_ok (cubeRunW_ok _ odd2FastD_ok))
      (orD_ok cube6RatD_ok (orD_ok (kap3Run_ok cube6RatD_ok) SHFFast_ok))))

/-- Rational/non-squarefree radicand normalization (`a = N / D`, `N · D^{n−1} = sⁿ r₀`,
`KS.rootSplit n`) before running `D`. -/
def normRadRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  match e.nodes.eraseDups with
  | [.root n a] =>
    if n < 2 then none else
    (ratOf a).bind fun (N, Dn) ↦
      if isZero N ∨ isZero Dn then none else
      let M := CPoly.trim (CPoly.mul N (cpowN Dn (n - 1)))
      let sr := KS.rootSplit n M
      let r0 := CPoly.trim sr.1
      let sn := CPoly.trim sr.2
      let sd := CPoly.trim Dn
      if r0.length < 2 then none else
      if sn == [1] && sd == [1] then D e
      else rnRunD D n r0 sn sd a e
  | _ => none

theorem normRadRun_ok {D : UE → Option Bool} (hD : UOK D) : UOK (normRadRun D) := by
  intro e ans h
  unfold normRadRun at h
  split at h
  · split_ifs at h
    obtain ⟨⟨N, Dn⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h
    · exact hD e ans h
    · exact rnRunD_ok hD _ _ _ _ _ e ans h
  · cases h

/-- Core squarefree single-radical dispatch (`deg p = 1..6`, `n = 2, 3`, plus `uDecideSGR0` and
`uDecideGenus0` for general `n`). -/
def coreORSq (e : UE) : Option Bool :=
  (uDecideGenus0 e).orElse fun _ ↦
    match e.nodes.eraseDups with
    | [.root n a] =>
      match polyOf a with
      | some p0 =>
        let p := CPoly.trim p0
        if !squarefreeCheck p then uDecideSGR0 e
        else if n = 2 then
          if p.length % 2 = 0 ∧ p.length ≤ 7 then odd2FastD e
          else if p.length = 5 then quartFastD e
          else if p.length = 7 then sextFastD e
          else uDecideSGR0 e
        else if n = 3 ∧ p.length ≤ 7 then cubeFastD e
        else uDecideSGR0 e
      | none => none
    | _ => none

theorem coreORSq_ok : UOK coreORSq := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold coreORSq at h
  rcases orElse_some_T h with h | h
  · exact Genus0_ok e ans h K F hC hc x ρ hx hR hG
  · split at h
    · split at h
      · dsimp only at h
        split_ifs at h
        · exact SGR0_ok e ans h K F hC hc x ρ hx hR hG
        · exact odd2FastD_ok e ans h K F hC hc x ρ hx hR hG
        · exact quartFastD_ok e ans h K F hC hc x ρ hx hR hG
        · exact sextFastD_ok e ans h K F hC hc x ρ hx hR hG
        · exact SGR0_ok e ans h K F hC hc x ρ hx hR hG
        · exact cubeFastD_ok e ans h K F hC hc x ρ hx hR hG
        · exact SGR0_ok e ans h K F hC hc x ρ hx hR hG
      · cases h
    · cases h

/-- **Upgraded single-radical decider (`uDecideORSq`)**: normalizes rational and non-squarefree
radicands (`normRadRun`), runs `coreORSq`, and tries power-substitution descent `u = x²`, `u = x³`
(`subPowRun`). -/
def uDecideORSq : UE → Option Bool :=
  normRadRun (orD coreORSq (orD (subPowRun coreORSq 2) (subPowRun coreORSq 3)))

theorem uDecideORSq_ok : UOK uDecideORSq :=
  normRadRun_ok (orD_ok coreORSq_ok
    (orD_ok (subPowRun_ok coreORSq_ok 2) (subPowRun_ok coreORSq_ok 3)))

theorem uDecideORSq_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (e : UE) (ans : Bool) (h : uDecideORSq e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideORSq_ok e ans h Kc E hC hconst x ρ hx hR hG

end Uni
