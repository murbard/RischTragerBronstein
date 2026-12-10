import RischTragerBronstein.Mixed.MobLog
import RischTragerBronstein.Mixed.MobBase

/-!
# A sextic read on its quintic model at a root, inside the proof (a118)

`y² = f(x)`, `deg f = 6`, `f(θ) = 0` with `θ` in a field `F₀` (`κ : F₀ →+* F`, never computed):
`t = 1/(x − θ)`, `w = y t³`, `w² = P(t)` with `P = mobC f θ` (a91's `mobData` curve, `deg P = 5`,
`P(0) = lc f`). With the derivation divided by `t′ = −t²` (`hasElementaryIntegral_rescale_iff`)
the logarithmic part `(B(x) + B₁(x)/f(x) + ∑ cᵢ/(x − aᵢ)) y` becomes an integrand on the model
with simple poles at `aᵢ' = 1/(aᵢ − θ)` (residues `cᵢ bᵢ`) and a pole at `t = 0` (the images
`(0, ±√lc)` of the two points at infinity), whose residue lies in `√lc · F₀`.

* `mobC`, `revS`, `eval_revS`, `mobPtA`, `mobPtB`, `mobZ`;
* **`mobLog_sound`**: if `ℓ` vanishes on `√lc · κ(F₀)` and no multiple of the divisor on the
  model is principal, the logarithmic part is not elementary (`superLogR_sound`).
-/

open Polynomial CPoly CPoly.Kron EllAlgo EllQuad Jac Differential IntermediateField

namespace Sup

section Model

variable {F₀ : Type*} [Field F₀] [DecidableEq F₀]

/-- `t^{deg A} A(e + 1/t)`. -/
def revS [CharZero F₀] (A : CPoly ℚ) (e : F₀) : CPoly F₀ := (trim (shiftPoly (liftK A) e)).reverse

/-- The length exponent of `revS`. -/
def revE [CharZero F₀] (A : CPoly ℚ) (e : F₀) : ℕ := (trim (shiftPoly (liftK A) e)).length - 1

lemma eval_revS [CharZero F₀] {L : Type*} [Field L] [CharZero L] (ι₀ : F₀ →+* L) (A : CPoly ℚ) (e : F₀) {t : L}
    (ht : t ≠ 0) : ((toPoly (revS A e)).map ι₀).eval t =
      t ^ revE A e * ((toPoly A).map (algebraMap ℚ L)).eval (t⁻¹ + ι₀ e) := by
  rw [revS, eval_reverse ι₀ _ ht, eval_shift_map, toPoly_liftK, Polynomial.map_map, revE,
    show ι₀.comp (algebraMap ℚ F₀) = algebraMap ℚ L from RingHom.ext_rat _ _]

end Model

section Pts

variable {F : Type*} [Field F]

/-- The points on the model: `1/(aᵢ − e)`, and `0` last (the image of infinity). -/
def mobPtA {m : ℕ} (a : Fin m → F) (e : F) : Fin (m + 1) → F :=
  Fin.lastCases 0 fun i ↦ (a i - e)⁻¹

/-- Their ordinates: `bᵢ/(aᵢ − e)³`, and `βi` last. -/
def mobPtB {m : ℕ} (a b : Fin m → F) (e βi : F) : Fin (m + 1) → F :=
  Fin.lastCases βi fun i ↦ b i * ((a i - e)⁻¹) ^ 3

/-- The multiplicities, `0` at the image of infinity. -/
def mobZ {m : ℕ} (zv : Fin m → ℕ → ℤ) : Fin (m + 1) → ℕ → ℤ :=
  Fin.lastCases (fun _ ↦ 0) zv

end Pts

section Ids

variable {E : Type*} [Field E]

lemma pole_id (c x a e t w y τ : E) (hxt : x = t⁻¹ + e) (ht0 : t ≠ 0) (hτ : τ = -t ^ 2)
    (hw : w = y * t ^ 3) (hae : a - e ≠ 0) (hta : t - (a - e)⁻¹ ≠ 0) (hxa : x - a ≠ 0) :
    1 / τ * (c / (x - a) * y) = c * (a - e)⁻¹ / (t ^ 4 * (t - (a - e)⁻¹)) * w := by
  have hta' : t * (a - e) - 1 ≠ 0 := by
    intro h0; apply hta
    field_simp
    linear_combination h0
  subst hxt hτ hw
  have h2 : 1 - t * a + t * e ≠ 0 := by intro h; apply hta'; linear_combination -h
  field_simp
  linear_combination (c * y) * (inv_mul_cancel₀ h2)

lemma split_id (c a' t : E) (ha' : a' ≠ 0) (ht0 : t ≠ 0) (hta : t - a' ≠ 0) :
    c * a' / (t ^ 4 * (t - a')) = c / a' ^ 3 / (t - a') +
      -(c / a' ^ 3 * (t ^ 3 + a' * t ^ 2 + a' ^ 2 * t + a' ^ 3)) / t ^ 4 := by
  field_simp
  ring

lemma termB_id (Q t w y τ R : E) (eB : ℕ) (hR : R = t ^ eB * Q) (ht0 : t ≠ 0)
    (hτ : τ = -t ^ 2) (hw : w = y * t ^ 3) :
    1 / τ * (Q * y) = -R / t ^ (eB + 5) * w := by
  subst hR hτ hw
  rw [pow_add]
  first | (field_simp; done) | (field_simp; ring)

lemma termB1_id (Q1 Qf t w y τ R1 Pt : E) (e1 : ℕ) (hR1 : R1 = t ^ e1 * Q1)
    (hPt : Pt = t ^ 6 * Qf) (hQf : Qf ≠ 0) (ht0 : t ≠ 0) (hτ : τ = -t ^ 2) (hw : w = y * t ^ 3) :
    1 / τ * (Q1 / Qf * y) = -R1 * t / (t ^ e1 * Pt) * w := by
  subst hR1 hPt hτ hw
  first | (field_simp; done) | (field_simp; ring)

lemma termL_id (QL QS t w y τ RL RS : E) (eL eS : ℕ) (hRL : RL = t ^ eL * QL)
    (hRS : RS = t ^ eS * QS) (hQS : QS ≠ 0) (ht0 : t ≠ 0) (hτ : τ = -t ^ 2) (hw : w = y * t ^ 3) :
    1 / τ * (QL / QS * y) = -RL * t ^ eS / (t ^ (eL + 5) * RS) * w := by
  subst hRL hRS hτ hw
  rw [pow_add]
  first | (field_simp; done) | (field_simp; ring)

end Ids

section Fac

lemma revS_fac {F₀ F : Type*} [Field F₀] [DecidableEq F₀] [CharZero F₀] [Field F] [CharZero F]
    (κ : F₀ →+* F) (S : CPoly ℚ) (θ₀ : F₀) {m : ℕ} (a : Fin m → F) (ha : Function.Injective a)
    (κS : F) (hκS : κS ≠ 0)
    (hSa : (toPoly S).map (algebraMap ℚ F) = Polynomial.C κS * ∏ i, (X - Polynomial.C (a i)))
    (hae : ∀ i, a i - κ θ₀ ≠ 0) (hS0 : toPoly S ≠ 0) (hRS0 : toPoly (revS S θ₀) ≠ 0) :
    ∃ r : F, r ≠ 0 ∧ (toPoly (revS S θ₀)).map κ =
      Polynomial.C r * ∏ i, (X - Polynomial.C ((a i - κ θ₀)⁻¹)) := by
  set R := (toPoly (revS S θ₀)).map κ with hR
  have hR0 : R ≠ 0 := (Polynomial.map_ne_zero_iff κ.injective).mpr hRS0
  have hroot : ∀ i, R.eval (a i - κ θ₀)⁻¹ = 0 := by
    intro i
    rw [hR, eval_revS κ S θ₀ (inv_ne_zero (hae i)), inv_inv, sub_add_cancel, hSa, eval_mul,
      eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero, mul_zero]
  have hinj : Function.Injective fun i ↦ (a i - κ θ₀)⁻¹ := fun i j h ↦ by
    simp only [inv_inj, sub_left_inj] at h
    exact ha h
  have hdvd : ∏ i, (X - Polynomial.C ((a i - κ θ₀)⁻¹)) ∣ R :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ Polynomial.pairwise_coprime_X_sub_C hinj hij)
      (fun i _ ↦ dvd_iff_isRoot.mpr (hroot i))
  obtain ⟨Q, hQ⟩ := hdvd
  have hSd : (toPoly S).natDegree = m := by
    rw [← natDegree_map (algebraMap ℚ F), hSa, natDegree_C_mul hκS,
      natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]
    simp
  have hSL0 : toPoly (liftK (K := F₀) S) ≠ 0 := by
    rw [toPoly_liftK]; exact (Polynomial.map_ne_zero_iff (algebraMap ℚ F₀).injective).mpr hS0
  have hlenS : (revS S θ₀).length = m + 1 := by
    rw [revS, List.length_reverse, length_trimShift θ₀ hSL0, toPoly_liftK, natDegree_map, hSd]
  have hRdeg : R.natDegree ≤ m := by
    refine natDegree_map_le.trans ((natDegree_toPoly_le' _).trans ?_)
    rw [hlenS]; omega
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hR0 hQ
  have hpm : (∏ i, (X - Polynomial.C ((a i - κ θ₀)⁻¹))).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _)]; simp
  have hQd : Q.natDegree = 0 := by
    have := congrArg natDegree hQ
    rw [natDegree_mul (Monic.ne_zero (monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _)) hQ0,
      hpm] at this
    omega
  have hQc : Q = Polynomial.C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hQd
  refine ⟨Q.coeff 0, fun h0 ↦ hQ0 ?_, ?_⟩
  · rw [hQc, h0, map_zero]
  · rw [hQ]
    conv_lhs => rw [hQc]
    exact mul_comm _ _

lemma dvd3 {F : Type*} [Field F] (P' : F[X]) (eB e1 eL Ex : ℕ) (h1 : eB + 5 ≤ Ex) (h2 : e1 ≤ Ex)
    (h3 : eL + 5 ≤ Ex) (h4 : 1 ≤ Ex) {m : ℕ} (ap : Fin m → F) (r : F) (hr : r ≠ 0) :
    X ^ (eB + 5) ∣ X ^ Ex * P' ^ Ex * ((∏ i, (X - Polynomial.C (ap i))) * X) ∧
    X ^ e1 * P' ∣ X ^ Ex * P' ^ Ex * ((∏ i, (X - Polynomial.C (ap i))) * X) ∧
    X ^ (eL + 5) * (Polynomial.C r * ∏ i, (X - Polynomial.C (ap i))) ∣
      X ^ Ex * P' ^ Ex * ((∏ i, (X - Polynomial.C (ap i))) * X) := by
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X h1) _) _,
    dvd_mul_of_dvd_left (mul_dvd_mul (pow_dvd_pow X h2) (dvd_pow_self _ (by omega))) _, ?_⟩
  have h1' : X ^ (eL + 5) ∣ X ^ Ex * P' ^ Ex * X :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X h3) _) _
  have h2' : Polynomial.C r * ∏ i, (X - Polynomial.C (ap i)) ∣ ∏ i, (X - Polynomial.C (ap i)) :=
    (Polynomial.isUnit_C.mpr (Ne.isUnit hr)).mul_left_dvd.mpr dvd_rfl
  refine (mul_dvd_mul h1' h2').trans (dvd_of_eq ?_)
  ring

end Fac

section Log

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [EllQuad.QCoords F]
variable {F₀ : Type*} [Field F₀] [DecidableEq F₀] [CharZero F₀]

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [dE : Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- The model facts (`SupMobComplete`) for `f` over `ℚ` at a root `e ∈ F₀`. -/
lemma mob_facts (f : CPoly ℚ) (hf6 : (toPoly f).natDegree = 6) (hsqf : Squarefree (toPoly f))
    (e : F₀) (he : aeval e (toPoly f) = 0) :
    Squarefree (toPoly (mobC (liftK f) e)) ∧ (mobC (liftK f) e).length = 6 ∧
      (mobC (liftK f) e).getD ((mobC (liftK f) e).length - 1) 0 ≠ 0 ∧
      (toPoly (mobC (liftK f) e)).coeff 0 = algebraMap ℚ F₀ (toPoly f).leadingCoeff ∧
      ∀ {L : Type*} [Field L] (ι' : F₀ →+* L) {β : L}, β ≠ 0 →
        ((toPoly (mobC (liftK f) e)).map ι').eval β =
          β ^ 6 * ((toPoly f).map (ι'.comp (algebraMap ℚ F₀))).eval (β⁻¹ + ι' e) := by
  have hfd : (toPoly (liftK (K := F₀) f)).natDegree = 6 := by
    rw [toPoly_liftK, natDegree_map]; exact hf6
  have he' : (toPoly (liftK (K := F₀) f)).eval e = 0 := by
    rw [toPoly_liftK, eval_map, ← aeval_def]; exact he
  have hsq : Squarefree (toPoly (liftK (K := F₀) f)) := by
    rw [toPoly_liftK]
    exact ((PerfectField.separable_iff_squarefree.mpr hsqf).map).squarefree
  refine ⟨squarefree_P _ e hfd (by norm_num) he' hsq, ?_, P_last_ne _ e hfd (by norm_num) he' hsq,
    ?_, ?_⟩
  · rw [mobC, List.length_reverse, length_R _ e hfd (by norm_num) he']
  · rw [mobC, P_coeff_zero _ e hfd (by norm_num) he', toPoly_liftK, leadingCoeff_map]
  · intro L _ ι' β hβ
    rw [mobC, P_eval ι' _ e hfd (by norm_num) he' hβ, toPoly_liftK, Polynomial.map_map]


/-- The numerators near the `i`-th pole (`j < m`: the other poles and the rest of the `i`-th;
`j = m`: the polynomial part; `j = m + 1`: the part over `f`). -/
noncomputable def mobNs {m : ℕ} (i : Fin m) (cRi ai' : F) (cp : Fin m → F) (NB NB1 : F[X]) :
    Fin (m + 2) → F[X] := fun j ↦
  if hj : j.val < m then
    (if (⟨j.val, hj⟩ : Fin m) = i then
      -(Polynomial.C cRi * (X ^ 3 + Polynomial.C ai' * X ^ 2 + Polynomial.C (ai' ^ 2) * X +
        Polynomial.C (ai' ^ 3)))
    else Polynomial.C (cp ⟨j.val, hj⟩))
  else if j.val = m then NB else NB1

/-- The denominators near the `i`-th pole. -/
noncomputable def mobHs {m : ℕ} (i : Fin m) (ap : Fin m → F) (HB HB1 : F[X]) :
    Fin (m + 2) → F[X] := fun j ↦
  if hj : j.val < m then
    (if (⟨j.val, hj⟩ : Fin m) = i then X ^ 4 else X ^ 4 * (X - Polynomial.C (ap ⟨j.val, hj⟩)))
  else if j.val = m then HB else HB1

lemma sum_fin_add_two {M : Type*} [AddCommMonoid M] {m : ℕ} (g : Fin (m + 2) → M) :
    ∑ j, g j = ∑ j : Fin m, g ⟨j.val, by omega⟩ + g ⟨m, by omega⟩ + g ⟨m + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

open Classical in
set_option maxHeartbeats 16000000 in
/-- **The logarithmic part of a sextic, not elementary**: read on the quintic model at a root
`θ` (`F₀`), with the residue at the images of the points at infinity killed by `ℓ`. -/
theorem mobLog_sound (κ : F₀ →+* F) (hC : ∀ c : Kc, c′ = 0) (x y : E) (hx : x′ = 1)
    (ι : F →+* Kc) (f : CPoly ℚ) (hf6 : (toPoly f).natDegree = 6)
    (hsqf : Squarefree (toPoly f)) (hy : y ^ 2 = aeval x ((toPoly f).map (algebraMap ℚ Kc)))
    (hgen : ∀ z : E, z ∈ Kc⟮x⟯⟮y⟯) (θ₀ : F₀) (hθ : aeval θ₀ (toPoly f) = 0)
    (Bq B₁q L S : CPoly ℚ) {m : ℕ} (a : Fin m → F) (ha : Function.Injective a) (c : Fin m → F)
    (κS : F) (hκS : κS ≠ 0)
    (hSa : (toPoly S).map (algebraMap ℚ F) = Polynomial.C κS * ∏ i, (X - Polynomial.C (a i)))
    (hLag : (toPoly L).map (algebraMap ℚ F) = ∑ i, Polynomial.C (c i) *
      (Polynomial.C κS * ∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (a j))))
    (b : Fin m → F) (hb : ∀ i, b i ^ 2 = aeval (a i) (toPoly f)) (hb0 : ∀ i, b i ≠ 0)
    (βi : F) (hβi : βi ^ 2 = algebraMap ℚ F (toPoly f).leadingCoeff)
    (ℓ : F →ₗ[ℚ] ℚ) (zv : Fin m → ℕ → ℤ)
    (hz : ∀ i k, k < 2 → ℓ (c i * ((-1) ^ k * b i)) = zv i k)
    (hℓ0 : ∀ s : F₀, ℓ (βi * κ s) = 0)
    (hnt : ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly ((mobC (liftK f) θ₀).map κ)) 2 5
      (ptA 2 (mobPtA a (κ θ₀))) (ptB 2 (-1) (mobPtB a b (κ θ₀) βi)) (mqZ 2 (mobZ zv)) N) :
    ¬ HasElementaryIntegral ((aeval x ((toPoly Bq).map (algebraMap ℚ Kc)) +
      aeval x ((toPoly B₁q).map (algebraMap ℚ Kc)) / aeval x ((toPoly f).map (algebraMap ℚ Kc)) +
      ∑ i, algebraMap Kc E (ι (c i)) / (x - algebraMap Kc E (ι (a i)))) * y) := by
  -- notation
  set ιF : F →+* E := (algebraMap Kc E).comp ι with hιF
  set ι₀ : F₀ →+* E := ιF.comp κ with hι₀
  set e : E := ι₀ θ₀ with he_def
  have hconstE : ∀ r : Kc, (algebraMap Kc E r)′ = 0 := fun r ↦ by
    rw [deriv_algebraMap, hC, map_zero]
  have hxe : x - e ≠ 0 := x_sub_const_ne hC x hx (ι (κ θ₀))
  set t : E := 1 / (x - e) with ht_def
  have ht0 : t ≠ 0 := one_div_ne_zero hxe
  have hxt : x = t⁻¹ + e := by rw [ht_def, one_div, inv_inv]; ring
  set w : E := y * t ^ 3 with hw_def
  have hQ : ∀ A : CPoly ℚ, aeval x ((toPoly A).map (algebraMap ℚ Kc)) =
      ((toPoly A).map (algebraMap ℚ E)).eval x := fun A ↦ by
    rw [aeval_map_algebraMap, aeval_def, eval_map]
  have htr : Transcendental Kc x :=
    transcendental_of_deriv_ne_zero hC (by rw [hx]; exact one_ne_zero)
  have hQ0 : ∀ A : CPoly ℚ, toPoly A ≠ 0 → ((toPoly A).map (algebraMap ℚ E)).eval x ≠ 0 := by
    intro A hA h0
    rw [← hQ] at h0
    exact htr ⟨_, (Polynomial.map_ne_zero_iff (algebraMap ℚ Kc).injective).mpr hA, h0⟩
  have hιQ : ι₀.comp (algebraMap ℚ F₀) = algebraMap ℚ E := RingHom.ext_rat _ _
  have hιQF : κ.comp (algebraMap ℚ F₀) = algebraMap ℚ F := RingHom.ext_rat _ _
  -- the model
  obtain ⟨hsqP, hlenP, hlastP, hP0, hPev⟩ := mob_facts f hf6 hsqf θ₀ hθ
  set P₀ := mobC (liftK (K := F₀) f) θ₀ with hP₀def
  set P : CPoly F := P₀.map κ with hPdef
  have hPt : toPoly P = (toPoly P₀).map κ := toPoly_mapK κ P₀
  have hevt : ∀ q : F₀[X], aeval t (q.map (ι.comp κ)) = (q.map ι₀).eval t := fun q ↦ by
    rw [aeval_def, eval₂_map, eval_map]; rfl
  have hrevt : ∀ A : CPoly ℚ, aeval t ((toPoly (revS A θ₀)).map (ι.comp κ)) =
      t ^ revE A θ₀ * ((toPoly A).map (algebraMap ℚ E)).eval x := fun A ↦ by
    rw [hevt, eval_revS ι₀ A θ₀ ht0, ← hxt]
  have hPtx : aeval t ((toPoly P₀).map (ι.comp κ)) =
      t ^ 6 * ((toPoly f).map (algebraMap ℚ E)).eval x := by
    rw [hevt, hPev ι₀ ht0, hιQ, ← hxt]
  have hfx0 : ((toPoly f).map (algebraMap ℚ E)).eval x ≠ 0 := hQ0 f hsqf.ne_zero
  have hwP : w ^ 2 = aeval t ((toPoly P).map ι) := by
    rw [hPt, Polynomial.map_map, hPtx, hw_def, mul_pow, hy, hQ, ← pow_mul]
    ring
  -- the rescaled derivation
  have ht' : t′ = -t ^ 2 := by
    rw [ht_def, Derivation.leibniz_div, map_sub, hx, he_def, show ι₀ θ₀ = algebraMap Kc E (ι (κ θ₀))
      from rfl, hconstE]
    simp only [Derivation.map_one_eq_zero, smul_eq_mul, mul_zero, sub_zero, mul_one, zero_sub]
    field_simp
  set τ : E := -t ^ 2 with hτ
  have hτ0 : τ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ ht0)
  have hgen' : ∀ z : E, z ∈ Kc⟮t⟯⟮w⟯ := by
    intro z
    have hz := hgen z
    rw [← IntermediateField.mem_restrictScalars Kc, adjoin_simple_adjoin_simple] at hz ⊢
    refine (adjoin_le_iff.mpr ?_) hz
    have htm : t ∈ Kc⟮t, w⟯ := subset_adjoin _ _ (by simp)
    have hwm : w ∈ Kc⟮t, w⟯ := subset_adjoin _ _ (by simp)
    intro v hv
    rcases hv with hv | hv
    · rw [hv, hxt]
      exact add_mem (inv_mem htm) (IntermediateField.algebraMap_mem _ _)
    · rw [Set.mem_singleton_iff] at hv
      have : y = w / t ^ 3 := by rw [hw_def]; field_simp
      rw [hv, this]
      exact div_mem hwm (pow_mem htm _)
  -- the points on the model
  set e' : F := κ θ₀ with he'
  have hfe' : ((toPoly f).map (algebraMap ℚ F)).eval e' = 0 := by
    rw [he', ← hιQF, ← Polynomial.map_map, eval_map, eval₂_hom, eval_map_algebraMap, hθ,
      map_zero]
  have hae : ∀ i, a i - e' ≠ 0 := by
    intro i h0
    have h1 := hb i
    rw [sub_eq_zero.mp h0, aeval_def, ← eval_map, hfe'] at h1
    exact hb0 i (pow_eq_zero_iff (by norm_num) |>.mp h1)
  set a' := mobPtA a e' with ha'def
  set b' := mobPtB a b e' βi with hb'def
  have ha'c : ∀ i, a' (Fin.castSucc i) = (a i - e')⁻¹ := fun i ↦ by
    simp [ha'def, mobPtA]
  have ha'l : a' (Fin.last m) = 0 := by simp [ha'def, mobPtA]
  have hb'c : ∀ i, b' (Fin.castSucc i) = b i * ((a i - e')⁻¹) ^ 3 := fun i ↦ by
    simp [hb'def, mobPtB]
  have hb'l : b' (Fin.last m) = βi := by simp [hb'def, mobPtB]
  have hlc0 : algebraMap ℚ F (toPoly f).leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ F).injective).mpr (leadingCoeff_ne_zero.mpr hsqf.ne_zero)
  have hβi0 : βi ≠ 0 := fun h0 ↦ hlc0 (by rw [← hβi, h0]; ring)
  have ha'inj : Function.Injective a' := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [ha'l, ha'c] at hij
        exact absurd hij.symm (inv_ne_zero (hae j))
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [ha'l, ha'c] at hij
        exact absurd hij (inv_ne_zero (hae i))
      | cast j =>
        rw [ha'c, ha'c, inv_inj, sub_left_inj] at hij
        rw [ha hij]
  have hb'0 : ∀ i, b' i ≠ 0 := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [hb'l]; exact hβi0
    | cast i => rw [hb'c]; exact mul_ne_zero (hb0 i) (pow_ne_zero _ (inv_ne_zero (hae i)))
  have hPF : ∀ {β : F}, β ≠ 0 → (toPoly P).eval β =
      β ^ 6 * ((toPoly f).map (algebraMap ℚ F)).eval (β⁻¹ + e') := by
    intro β hβ
    rw [hPt, (mob_facts f hf6 hsqf θ₀ hθ).2.2.2.2 κ hβ, hιQF]
  have hbf' : ∀ i, b' i ^ 2 = (toPoly P).eval (a' i) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [hb'l, ha'l, hβi, ← coeff_zero_eq_eval_zero, hPt, coeff_map, hP0]
      rw [← RingHom.comp_apply, hιQF]
    | cast i =>
      rw [hb'c, ha'c, hPF (inv_ne_zero (hae i)), inv_inv, sub_add_cancel, mul_pow, hb i,
        aeval_def, eval_map]
      ring
  -- Lagrange in `E`
  have hιQE : ιF.comp (algebraMap ℚ F) = algebraMap ℚ E := RingHom.ext_rat _ _
  have hSx : ((toPoly S).map (algebraMap ℚ E)).eval x = ιF κS * ∏ i, (x - ιF (a i)) := by
    have h := congrArg (fun q : F[X] ↦ (q.map ιF).eval x) hSa
    simp only [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_X, eval_mul, eval_C, eval_prod, eval_sub, eval_X] at h
    rwa [hιQE] at h
  have hLx : ((toPoly L).map (algebraMap ℚ E)).eval x =
      ∑ i, ιF (c i) * (ιF κS * ∏ j ∈ Finset.univ.erase i, (x - ιF (a j))) := by
    have h := congrArg (fun q : F[X] ↦ (q.map ιF).eval x) hLag
    simp only [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_sum, eval_mul, eval_C, eval_prod,
      eval_sub, eval_X, eval_finset_sum] at h
    rwa [hιQE] at h
  have hxa : ∀ i, x - ιF (a i) ≠ 0 := fun i ↦ x_sub_const_ne hC x hx (ι (a i))
  have hS0 : toPoly S ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hSa
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hκS) (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      X_sub_C_ne_zero (a i))) hSa.symm
  have hSx0 : ((toPoly S).map (algebraMap ℚ E)).eval x ≠ 0 := hQ0 S hS0
  have hLagE : ∑ i, algebraMap Kc E (ι (c i)) / (x - algebraMap Kc E (ι (a i))) =
      ((toPoly L).map (algebraMap ℚ E)).eval x / ((toPoly S).map (algebraMap ℚ E)).eval x := by
    rw [hLx, hSx, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hp : ∏ j ∈ Finset.univ.erase i, (x - ιF (a j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxa j
    have hk : ιF κS ≠ 0 := (map_ne_zero_iff _ ιF.injective).mpr hκS
    have hxi := hxa i
    change ιF (c i) / (x - ιF (a i)) = _
    field_simp
  -- the integrand and its two forms
  set QB := ((toPoly Bq).map (algebraMap ℚ E)).eval x with hQB
  set QB1 := ((toPoly B₁q).map (algebraMap ℚ E)).eval x with hQB1
  set Qf := ((toPoly f).map (algebraMap ℚ E)).eval x with hQf
  set QL := ((toPoly L).map (algebraMap ℚ E)).eval x with hQL
  set QS := ((toPoly S).map (algebraMap ℚ E)).eval x with hQS
  set ω₀ : E := (aeval x ((toPoly Bq).map (algebraMap ℚ Kc)) +
      aeval x ((toPoly B₁q).map (algebraMap ℚ Kc)) / aeval x ((toPoly f).map (algebraMap ℚ Kc)) +
      ∑ i, algebraMap Kc E (ι (c i)) / (x - algebraMap Kc E (ι (a i)))) * y with hω₀
  have hω₀' : ω₀ = QB * y + QB1 / Qf * y + QL / QS * y := by
    rw [hω₀, hQ, hQ, hQ, hLagE]; ring
  have hhτ : τ = -t ^ 2 := rfl
  set N : Fin 3 → F₀[X] := ![-(toPoly (revS Bq θ₀)), -(toPoly (revS B₁q θ₀)) * X,
    -(toPoly (revS L θ₀)) * X ^ revE S θ₀] with hNdef
  set H : Fin 3 → F₀[X] := ![X ^ (revE Bq θ₀ + 5), X ^ revE B₁q θ₀ * toPoly P₀,
    X ^ (revE L θ₀ + 5) * toPoly (revS S θ₀)] with hHdef
  have hRS0 : toPoly (revS S θ₀) ≠ 0 := by
    intro h0
    have := hrevt S
    rw [h0, Polynomial.map_zero, map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ ht0) hSx0 this.symm
  have hH0 : ∀ j, H j ≠ 0 := by
    intro j
    fin_cases j
    · exact pow_ne_zero _ X_ne_zero
    · exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hsqP.ne_zero
    · exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hRS0
  have hz0 : 1 / τ * ω₀ = ∑ j, aeval t ((N j).map (ι.comp κ)) / aeval t ((H j).map (ι.comp κ)) * w := by
    rw [Fin.sum_univ_three, hω₀', mul_add, mul_add]
    simp only [hNdef, hHdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Polynomial.map_neg, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, map_neg, map_mul, map_pow, aeval_X]
    rw [hrevt, hrevt, hrevt, hrevt, hPtx]
    rw [termB_id QB t w y τ _ (revE Bq θ₀) rfl ht0 hhτ rfl,
      termB1_id QB1 Qf t w y τ _ _ (revE B₁q θ₀) rfl rfl hfx0 ht0 hhτ rfl,
      termL_id QL QS t w y τ _ _ (revE L θ₀) (revE S θ₀) rfl rfl hSx0 ht0 hhτ rfl]
  -- the factor `t^{deg S} S(θ + 1/t)` over `F`: a multiple of `∏ (t − aᵢ')`
  have hRSfac := revS_fac κ S θ₀ a ha κS hκS hSa hae hS0 hRS0
  obtain ⟨rS, hrS0, hrS⟩ := hRSfac
  obtain ⟨Ex, hEx⟩ : ∃ Ex, Ex = revE Bq θ₀ + revE B₁q θ₀ + revE L θ₀ + 6 := ⟨_, rfl⟩
  have hprodA : ∏ q, (X - Polynomial.C (a' q)) =
      (∏ i : Fin m, (X - Polynomial.C ((a i - e')⁻¹))) * X := by
    rw [Fin.prod_univ_castSucc, ha'l, map_zero, sub_zero]
    simp only [ha'c]
  obtain ⟨hd1, hd2, hd3⟩ := dvd3 (toPoly P) (revE Bq θ₀) (revE B₁q θ₀) (revE L θ₀) Ex
    (by omega) (by omega) (by omega) (by omega) (fun i : Fin m ↦ (a i - e')⁻¹) rS hrS0
  have hHdvd : ∀ j, (H j).map κ ∣ X ^ Ex * (toPoly P) ^ Ex * ∏ q, (X - Polynomial.C (a' q)) := by
    intro j
    rw [hprodA]
    match j with
    | 0 =>
      simp only [hHdef, Matrix.cons_val_zero, Polynomial.map_pow, Polynomial.map_X]
      exact hd1
    | 1 =>
      simp only [hHdef, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, ← hPt]
      exact hd2
    | 2 =>
      simp only [hHdef, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hrS]
      exact hd3
  -- the forms near each pole
  set cR : Fin (m + 1) → F := Fin.lastCases 0 fun i ↦ c i * (a i - e') ^ 3 with hcRdef
  set Ns : Fin (m + 1) → Fin (m + 2) → F[X] := Fin.lastCases (fun _ ↦ 0) fun i ↦
    mobNs i (c i * (a i - e') ^ 3) (a i - e')⁻¹ (fun j ↦ c j * (a j - e')⁻¹) ((N 0).map κ)
      ((N 1).map κ) with hNsdef
  set Hs : Fin (m + 1) → Fin (m + 2) → F[X] := Fin.lastCases (fun _ ↦ 1) fun i ↦
    mobHs i (fun j ↦ (a j - e')⁻¹) ((H 0).map κ) ((H 1).map κ) with hHsdef
  have hιFa' : ∀ j, ιF ((a j - e')⁻¹) = (ιF (a j) - e)⁻¹ := fun j ↦ by
    rw [map_inv₀, map_sub]; rfl
  have htc : ∀ k : Kc, t - algebraMap Kc E k ≠ 0 := by
    intro k h0
    have := congrArg (fun z : E ↦ z′) h0
    simp only [map_sub, ht', hconstE, sub_zero, map_zero] at this
    exact ht0 (pow_eq_zero_iff (by norm_num) |>.mp (neg_eq_zero.mp this))
  have hta : ∀ j, t - (ιF (a j) - e)⁻¹ ≠ 0 := fun j ↦ by
    rw [← hιFa']; exact htc _
  have hae' : ∀ j, ιF (a j) - e ≠ 0 := fun j h0 ↦ hae j (by
    have : ιF (a j - e') = 0 := by rw [map_sub]; exact h0
    exact (map_eq_zero_iff _ ιF.injective).mp this)
  have hPJ : ∀ j, 1 / τ * (algebraMap Kc E (ι (c j)) / (x - algebraMap Kc E (ι (a j))) * y) =
      ιF (c j) * (ιF (a j) - e)⁻¹ / (t ^ 4 * (t - (ιF (a j) - e)⁻¹)) * w := fun j ↦
    pole_id _ x _ e t w y τ hxt ht0 hhτ rfl (hae' j) (hta j) (hxa j)
  have hTB : 1 / τ * (QB * y) = aeval t (((N 0).map κ).map ι) / aeval t (((H 0).map κ).map ι) * w := by
    simp only [Polynomial.map_map, hNdef, hHdef, Matrix.cons_val_zero, Polynomial.map_neg,
      Polynomial.map_pow, Polynomial.map_X, map_neg, map_pow, aeval_X]
    rw [show ι.comp κ = ι.comp κ from rfl, hrevt]
    exact termB_id QB t w y τ _ (revE Bq θ₀) rfl ht0 hhτ rfl
  have hTB1 : 1 / τ * (QB1 / Qf * y) =
      aeval t (((N 1).map κ).map ι) / aeval t (((H 1).map κ).map ι) * w := by
    simp only [Polynomial.map_map, hNdef, hHdef, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.head_cons, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_neg,
      map_mul, map_pow, aeval_X]
    rw [hrevt, hPtx]
    exact termB1_id QB1 Qf t w y τ _ _ (revE B₁q θ₀) rfl rfl hfx0 ht0 hhτ rfl
  have hzi : ∀ i, i ≠ Fin.last m → 1 / τ * ω₀ = algebraMap Kc E (ι (cR i)) * w /
      (t - algebraMap Kc E (ι (a' i))) + ∑ j, aeval t ((Ns i j).map ι) / aeval t ((Hs i j).map ι) * w := by
    intro i hi
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    simp only [hcRdef, hNsdef, hHsdef, Fin.lastCases_castSucc, ha'c]
    rw [sum_fin_add_two]
    simp only [mobNs, mobHs, Fin.is_lt, dite_true, lt_irrefl, dite_false, show ¬ (m + 1 < m) by omega,
      if_true, show m + 1 ≠ m by omega, if_false]
    have hω : 1 / τ * ω₀ = 1 / τ * (QB * y) + 1 / τ * (QB1 / Qf * y) +
        ∑ j, 1 / τ * (algebraMap Kc E (ι (c j)) / (x - algebraMap Kc E (ι (a j))) * y) := by
      rw [hω₀, hQ, hQ, hQ, add_mul, add_mul, Finset.sum_mul, mul_add, mul_add, Finset.mul_sum]
    rw [hω, hTB, hTB1]
    simp only [hPJ]
    -- the `i'`-th pole split
    have hsp := split_id (ιF (c i')) (ιF (a i') - e)⁻¹ t (inv_ne_zero (hae' i')) ht0 (hta i')
    have hsum1 : ∑ j, ιF (c j) * (ιF (a j) - e)⁻¹ / (t ^ 4 * (t - (ιF (a j) - e)⁻¹)) * w =
        ιF (c i') * (ιF (a i') - e)⁻¹ / (t ^ 4 * (t - (ιF (a i') - e)⁻¹)) * w +
        ∑ j ∈ Finset.univ.erase i', ιF (c j) * (ιF (a j) - e)⁻¹ / (t ^ 4 * (t - (ιF (a j) - e)⁻¹)) * w :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i')).symm
    simp only [Fin.eta]
    have hιe : ιF e' = e := rfl
    have hgx : ∀ x : Fin m, aeval t (Polynomial.map ι (if x = i' then
        -(Polynomial.C (c i' * (a i' - e') ^ 3) * (X ^ 3 + Polynomial.C (a i' - e')⁻¹ * X ^ 2 +
          Polynomial.C ((a i' - e')⁻¹ ^ 2) * X + Polynomial.C ((a i' - e')⁻¹ ^ 3)))
        else Polynomial.C (c x * (a x - e')⁻¹))) /
        aeval t (Polynomial.map ι (if x = i' then X ^ 4 else X ^ 4 * (X - Polynomial.C (a x - e')⁻¹))) * w =
        if x = i' then -(ιF (c i' * (a i' - e') ^ 3) * (t ^ 3 + ιF (a i' - e')⁻¹ * t ^ 2 +
          ιF ((a i' - e')⁻¹ ^ 2) * t + ιF ((a i' - e')⁻¹ ^ 3))) / t ^ 4 * w
        else ιF (c x) * (ιF (a x) - e)⁻¹ / (t ^ 4 * (t - (ιF (a x) - e)⁻¹)) * w := by
      intro x
      split_ifs with hx
      · simp only [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, map_neg, map_mul, map_add, map_pow, aeval_C,
          aeval_X]
        rfl
      · simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
          Polynomial.map_sub, map_mul, map_pow, map_sub, aeval_C, aeval_X]
        rw [show algebraMap Kc E (ι (a x - e')⁻¹) = (ιF (a x) - e)⁻¹ from hιFa' x]
        rfl
    rw [Finset.sum_congr rfl (fun x _ ↦ hgx x)]
    have hsplit2 : ∀ (A : E) (B : Fin m → E), ∑ x, (if x = i' then A else B x) =
        A + ∑ x ∈ Finset.univ.erase i', B x := by
      intro A B
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i'), if_pos rfl]
      congr 1
      exact Finset.sum_congr rfl fun x hx ↦ if_neg (Finset.ne_of_mem_erase hx)
    rw [hsplit2, hsum1]
    have hfin : ιF (c i') * (ιF (a i') - e)⁻¹ / (t ^ 4 * (t - (ιF (a i') - e)⁻¹)) * w =
        algebraMap Kc E (ι (c i' * (a i' - e') ^ 3)) * w /
          (t - algebraMap Kc E (ι (a i' - e')⁻¹)) +
        -(ιF (c i' * (a i' - e') ^ 3) * (t ^ 3 + ιF (a i' - e')⁻¹ * t ^ 2 +
          ιF ((a i' - e')⁻¹ ^ 2) * t + ιF ((a i' - e')⁻¹ ^ 3))) / t ^ 4 * w := by
      rw [hsp]
      have h1 : algebraMap Kc E (ι (c i' * (a i' - e') ^ 3)) = ιF (c i') * (ιF (a i') - e) ^ 3 := by
        show ιF (c i' * (a i' - e') ^ 3) = _
        rw [map_mul, map_pow, map_sub, hιe]
      have h2 : algebraMap Kc E (ι (a i' - e')⁻¹) = (ιF (a i') - e)⁻¹ := hιFa' i'
      have h3 : ιF (c i' * (a i' - e') ^ 3) = ιF (c i') * (ιF (a i') - e) ^ 3 := h1
      have h4 : ιF ((a i' - e')⁻¹ ^ 2) = ((ιF (a i') - e)⁻¹) ^ 2 := by rw [map_pow, hιFa']
      have h5 : ιF ((a i' - e')⁻¹ ^ 3) = ((ιF (a i') - e)⁻¹) ^ 3 := by rw [map_pow, hιFa']
      rw [h1, h2, h3, h4, h5, hιFa']
      have := hae' i'
      field_simp
    rw [hfin]
    ring
  have hHs : ∀ i, i ≠ Fin.last m → ∀ j, (Hs i j).eval (a' i) ≠ 0 := by
    intro i hi j
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    have ha0 : (a i' - e')⁻¹ ≠ 0 := inv_ne_zero (hae i')
    simp only [hHsdef, Fin.lastCases_castSucc, ha'c, mobHs]
    split_ifs with h1 h2 h3
    · rw [eval_pow, eval_X]; exact pow_ne_zero _ ha0
    · rw [eval_mul, eval_pow, eval_X, eval_sub, eval_X, eval_C]
      refine mul_ne_zero (pow_ne_zero _ ha0) (sub_ne_zero.mpr fun h ↦ h2 ?_)
      rw [inv_inj, sub_left_inj] at h
      exact (ha h).symm
    · simp only [hHdef, Matrix.cons_val_zero, Polynomial.map_pow, Polynomial.map_X, eval_pow,
        eval_X]
      exact pow_ne_zero _ ha0
    · simp only [hHdef, Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_pow, eval_X, ← hPt]
      refine mul_ne_zero (pow_ne_zero _ ha0) ?_
      rw [← ha'c, ← hbf']
      exact pow_ne_zero _ (hb'0 _)
  have hlenPF : P.length = 6 := by rw [hPdef, List.length_map, hlenP]
  have hsqPF : Squarefree (toPoly P) := by
    rw [hPt]; exact ((PerfectField.separable_iff_squarefree.mpr hsqP).map).squarefree
  have hdegP : (toPoly P).natDegree = P.length - 1 := by
    apply natDegree_of_last
    rw [hlenPF] at *
    rw [hPdef, List.getD_eq_getElem _ _ (by rw [List.length_map, hlenP]; omega), List.getElem_map]
    rw [hlenP, List.getD_eq_getElem _ _ (by rw [hlenP]; omega)] at hlastP
    exact (map_ne_zero_iff _ κ.injective).mpr hlastP
  have hz' : ∀ i, i ≠ Fin.last m → ∀ k, k < 2 → ℓ (cR i * ((-1) ^ k * b' i)) = mobZ zv i k := by
    intro i hi k hk
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    simp only [hcRdef, Fin.lastCases_castSucc, hb'c, mobZ]
    rw [← hz i' k hk]
    congr 1
    have := hae i'
    field_simp
  have hzi₀ : ∀ k, mobZ zv (Fin.last m) k = 0 := fun k ↦ by simp [mobZ]
  have hℓ0' : ∀ s : F₀, ℓ (b' (Fin.last m) * κ s) = 0 := fun s ↦ by rw [hb'l]; exact hℓ0 s
  have hnt' : ∀ N, 1 ≤ N → ¬ PrincipalMulN (toPoly P) 2 (P.length - 1) (ptA 2 a') (ptB 2 (-1) b')
      (mqZ 2 (mobZ zv)) N := by
    rw [hlenPF]; exact hnt
  -- the rescaled derivation (last: its instance would be found by the elaborator)
  let d0 : Derivation ℤ E E := Differential.deriv
  have hd0 : ∀ z : E, d0 z = z′ := fun _ ↦ rfl
  have hconst : ∀ r : Kc, d0 (algebraMap Kc E r) = 0 := fun r ↦ hconstE r
  let D' : Differential E := rescale ⟨d0⟩ (1 / τ)
  have hT' : D'.deriv t = 1 := by
    show 1 / τ * d0 t = 1
    rw [hd0, ht']; exact one_div_mul_cancel hτ0
  have hDA' : @DifferentialAlgebra Kc E _ _ _ _ D' :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ D' (fun r ↦ by
      show 1 / τ * d0 (algebraMap Kc E r) = algebraMap Kc E r′
      rw [hconst, hC, map_zero, mul_zero])
  intro hel
  have hel' : @HasElementaryIntegral E _ D' (1 / τ * ω₀) :=
    (hasElementaryIntegral_rescale_iff ⟨d0⟩ (1 / τ) ω₀ (one_div_ne_zero hτ0)).mpr hel
  exact @superLogR_sound F _ _ _ _ F₀ _ _ Kc E _ _ _ _ D' hDA' _ _ κ hC t w hT' ι P hsqPF hdegP
    (by rw [hlenPF]; norm_num) (by rw [hlenPF]; decide) hwP hgen' (toPoly P₀) hPt (m + 1) a' b'
    ha'inj hb'0 hbf' (Fin.last m) ha'l cR (1 / τ * ω₀) 3 N H hH0 hz0 Ex hHdvd (m + 2) Ns Hs hzi
    hHs ℓ (mobZ zv) hz' hzi₀ hℓ0' hnt' hel'

end Log

end Sup
