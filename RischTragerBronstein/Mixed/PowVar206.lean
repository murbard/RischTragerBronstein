import RischTragerBronstein.Mixed.Read196

/-!
# A root of `x` as the variable: `x = t^L` in the function semantics (a206)

`∫ f(x) dx` with `f` built from `x`, its roots `x^{1/n}` (`n ∣ L`) and other nodes is, with
`x = t^L`, `∫ f(t^L) L t^{L−1} dt`, where every `x^{1/n}` is `t^{L/n}` near a positive real `t`
(survey194 o015: `x^{1/3}/(1 − 3x^{3/2})^{1/6}` is `6 t⁷ (1 − 3t⁹)^{−1/6}` in `t = x^{1/6}`, a single
radical over `ℚ(t)` instead of a tower of two).

* `pwM`: `g ↦ g ∘ (y ↦ y^L)` from the meromorphic germs at `w = z^L` to those at `z ≠ 0`, a ring
  map with `(g ∘ P)′ = P′ · (g′ ∘ P)`, `P′ = L y^{L−1}` (`pwM_deriv`);
* `psF`: the local inverse `u ↦ z (u/w)^{1/L}` (analytic at `w`): a function whose composition with
  `y ↦ y^L` is meromorphic at `z` is meromorphic at `w` (`mer_of_pw`), and its germ `ρ₀` at `w`
  satisfies `ρ₀^L = u`, `pwM ρ₀ = y` (`rho0_pow`, `pwM_rho0`);
* `hei_rootStep`: the field generated over `DF S₁` by a root of one of its elements has the same
  elementary integrals (`Differential.hei_iff_steps`);
* `hei_map_rescaled`: along a ring isomorphism `j` with `(j a)′ = κ · j(a′)`, `κ ≠ 0` any element,
  `∫ f` is elementary iff `∫ κ · j(f)` is (`hasElementaryIntegral_map_iff` for the derivation
  rescaled by `1/κ`, `hasElementaryIntegral_rescale_iff`);
* **`hei_powX`**: `∫ f(x) dx` is elementary at `z^L` iff `∫ L y^{L−1} f(y^L) dy` is at `z`, each over
  the differential field of the germs of its own node functions (`substX (mkNat x L)`);
* `powSub L e`: `e` with `x` replaced by `x^L` and `root(x, n)` by `x^{L/n}` (`n ∣ L`); `fv_powSub`:
  the same function as `substX (mkNat x L) e` near a positive real point;
* **`hei_powRead`**: `∫ f(x) dx` is elementary at `t^L` iff `∫ powRead L e` is at `t` (`t > 0`
  rational, both readings good at `t`), `powRead L e = L x^{L−1} · powSub L e`.

No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Set Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace Uni.PW

open Uni.RM Uni.GE

/-! ### The power map and its germ map -/

/-- `y ↦ y^L`. -/
def pwF (L : ℕ) : ℂ → ℂ := fun y ↦ y ^ L

lemma pwF_hasDerivAt (L : ℕ) (y : ℂ) : HasDerivAt (pwF L) ((L : ℂ) * y ^ (L - 1)) y := by
  unfold pwF; simpa using hasDerivAt_pow L y

lemma pwF_analytic (L : ℕ) (y : ℂ) : AnalyticAt ℂ (pwF L) y := by
  unfold pwF; fun_prop

lemma pwF_tendsto {L : ℕ} (hL : 0 < L) {z w : ℂ} (hz : z ≠ 0) (h : pwF L z = w) :
    Tendsto (pwF L) (𝓝[≠] z) (𝓝[≠] w) := by
  subst h
  refine (pwF_hasDerivAt L z).tendsto_nhdsNE ?_
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hL.ne') (pow_ne_zero _ hz)

lemma pwF_mer {L : ℕ} {z w : ℂ} (h : pwF L z = w) {f : ℂ → ℂ} (hf : MeromorphicAt f w) :
    MeromorphicAt (f ∘ pwF L) z := by
  subst h
  exact hf.comp_analyticAt (pwF_analytic L z)

/-- The germ map `g ↦ g ∘ (y ↦ y^L)`. -/
def pwFun {L : ℕ} (hL : 0 < L) {z w : ℂ} (hz : z ≠ 0) (h : pwF L z = w) (a : Mer w) : Mer z :=
  ⟨a.1.compTendsto (pwF L) (pwF_tendsto hL hz h), by
    rcases a with ⟨g, f, hf, rfl⟩
    exact ⟨f ∘ pwF L, pwF_mer h hf, rfl⟩⟩

lemma pwFun_mk {L : ℕ} (hL : 0 < L) {z w : ℂ} (hz : z ≠ 0) (h : pwF L z = w) (f : ℂ → ℂ)
    (hf : MeromorphicAt f w) : pwFun hL hz h (mk f hf) = mk (f ∘ pwF L) (pwF_mer h hf) :=
  rfl

/-- **The germ map of `y ↦ y^L`**, a ring map. -/
def pwM {L : ℕ} (hL : 0 < L) {z w : ℂ} (hz : z ≠ 0) (h : pwF L z = w) : Mer w →+* Mer z where
  toFun := pwFun hL hz h
  map_one' := by
    rw [mk_one, pwFun_mk, mk_one, mk_eq_mk]
    exact Eventually.of_forall fun _ ↦ rfl
  map_mul' a b := by
    obtain ⟨f, hf, rfl⟩ := exists_mk a
    obtain ⟨g, hg, rfl⟩ := exists_mk b
    rw [mk_mul, pwFun_mk, pwFun_mk, pwFun_mk, mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun _ ↦ rfl
  map_zero' := by
    rw [mk_zero, pwFun_mk, mk_zero, mk_eq_mk]
    exact Eventually.of_forall fun _ ↦ rfl
  map_add' a b := by
    obtain ⟨f, hf, rfl⟩ := exists_mk a
    obtain ⟨g, hg, rfl⟩ := exists_mk b
    rw [mk_add, pwFun_mk, pwFun_mk, pwFun_mk, mk_add, mk_eq_mk]
    exact Eventually.of_forall fun _ ↦ rfl

section Germs

variable {L : ℕ} (hL : 0 < L) {z w : ℂ} (hz : z ≠ 0) (h : pwF L z = w)

lemma pwM_mk (f : ℂ → ℂ) (hf : MeromorphicAt f w) :
    pwM hL hz h (mk f hf) = mk (f ∘ pwF L) (pwF_mer h hf) := rfl

lemma pwM_const (c : ℂ) : pwM hL hz h (algebraMap ℂ (Mer w) c) = algebraMap ℂ (Mer z) c := by
  rw [algebraMap_eq, algebraMap_eq, pwM_mk, mk_eq_mk]
  exact Eventually.of_forall fun _ ↦ rfl

/-- `P′ = L y^{L−1}` as a germ. -/
def kapM (L : ℕ) (z : ℂ) : Mer z :=
  algebraMap ℂ (Mer z) (L : ℂ) * xM z ^ (L - 1)

lemma xM_ne (z : ℂ) : xM z ≠ 0 := fun h0 ↦ by
  have h1 := xM_deriv (z₀ := z)
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

include hL in
lemma kapM_ne (z : ℂ) : kapM L z ≠ 0 := by
  unfold kapM
  refine mul_ne_zero ?_ (pow_ne_zero _ (xM_ne z))
  exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hL.ne')

lemma kapM_eq (z : ℂ) :
    kapM L z = mk (fun y ↦ (L : ℂ) * y ^ (L - 1))
      (((analyticAt_const.mul (analyticAt_id.pow _))).meromorphicAt) := by
  rw [kapM, algebraMap_eq, xM, mk_pow, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun _ ↦ rfl

/-- **`(g ∘ P)′ = P′ · (g′ ∘ P)`.** -/
lemma pwM_deriv (a : Mer w) : (pwM hL hz h a)′ = kapM L z * pwM hL hz h a′ := by
  obtain ⟨f, hf, rfl⟩ := exists_mk a
  rw [pwM_mk, deriv_mk, deriv_mk, pwM_mk, kapM_eq, mk_mul, mk_eq_mk]
  have hev : ∀ᶠ y in 𝓝[≠] z, DifferentiableAt ℂ f (pwF L y) :=
    (pwF_tendsto hL hz h).eventually (eventually_differentiableAt hf)
  filter_upwards [hev] with y hy
  change deriv (f ∘ pwF L) y = (L : ℂ) * y ^ (L - 1) * deriv f (pwF L y)
  rw [deriv_comp y hy (pwF_analytic L y).differentiableAt, (pwF_hasDerivAt L y).deriv]
  ring

/-! ### The local inverse -/

/-- `u ↦ z (u/w)^{1/L}`. -/
def psF (L : ℕ) (z w : ℂ) : ℂ → ℂ := fun u ↦ z * (u / w) ^ ((L : ℂ)⁻¹)

include hz h in
lemma w_ne : w ≠ 0 := by
  rw [← h]; exact pow_ne_zero _ hz

include hz h in
lemma psF_analytic : AnalyticAt ℂ (psF L z w) w := by
  have hw := w_ne hz h
  unfold psF
  refine analyticAt_const.mul ?_
  refine AnalyticAt.cpow (analyticAt_id.div analyticAt_const hw) analyticAt_const ?_
  simp [div_self hw]

include hL h in
lemma pwF_psF (u : ℂ) (hw : w ≠ 0) : pwF L (psF L z w u) = u := by
  unfold pwF psF
  rw [mul_pow, Complex.cpow_nat_inv_pow _ hL.ne', ← h]
  unfold pwF
  field_simp [show z ^ L ≠ 0 from by rw [show z ^ L = w from h]; exact hw]

include hz h in
lemma psF_w : psF L z w w = z := by
  unfold psF; rw [div_self (w_ne hz h), Complex.one_cpow, mul_one]

include hL hz h in
/-- **A function whose composition with `y ↦ y^L` is meromorphic at `z` is meromorphic at
`w = z^L`.** -/
lemma mer_of_pw {f : ℂ → ℂ} (hm : MeromorphicAt (f ∘ pwF L) z) : MeromorphicAt f w := by
  have hw := w_ne hz h
  have hm' : MeromorphicAt (f ∘ pwF L) (psF L z w w) := by rw [psF_w hz h]; exact hm
  have h2 := hm'.comp_analyticAt (psF_analytic hz h)
  have e2 : (f ∘ pwF L) ∘ psF L z w = f := by
    funext u; simp only [Function.comp_apply]; rw [pwF_psF hL h u hw]
  rwa [e2] at h2

/-- The germ `ρ₀` of `u ↦ z (u/w)^{1/L}` at `w`. -/
def rho0 : Mer w := mk (psF L z w) (psF_analytic hz h).meromorphicAt

include hL in
lemma rho0_pow : rho0 hz h ^ L = xM w := by
  rw [rho0, xM, mk_pow, mk_eq_mk]
  exact Eventually.of_forall fun u ↦ pwF_psF hL h u (w_ne hz h)

/-- Near a positive real point, `arg` is small. -/
lemma ev_arg_small {n : ℕ} (hn : n ≠ 0) {g : ℂ → ℂ} {z₀ : ℂ} (hg : ContinuousAt g z₀)
    (hpos : 0 < (g z₀).re) (him : (g z₀).im = 0) :
    ∀ᶠ y in 𝓝 z₀, -(Real.pi / n) < Complex.arg (g y) ∧ Complex.arg (g y) ≤ Real.pi / n := by
  have hs : g z₀ ∈ Complex.slitPlane := Or.inl hpos
  have harg : Complex.arg (g z₀) = 0 := by
    rw [Complex.arg_eq_zero_iff]; exact ⟨hpos.le, him⟩
  have hc : ContinuousAt (fun y ↦ Complex.arg (g y)) z₀ :=
    (Complex.continuousAt_arg hs).comp hg
  have hpn : 0 < Real.pi / n := div_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hmem : Ioo (-(Real.pi / n)) (Real.pi / n) ∈ 𝓝 (Complex.arg (g z₀)) := by
    rw [harg]; exact Ioo_mem_nhds (neg_lt_zero.mpr hpn) hpn
  filter_upwards [hc.preimage_mem_nhds hmem] with y hy
  exact ⟨hy.1, hy.2.le⟩

include hL hz h in
lemma pwM_rho0 : pwM hL hz h (rho0 hz h) = xM z := by
  rw [rho0, pwM_mk, xM, mk_eq_mk]
  have hev := ev_arg_small hL.ne' (g := fun y ↦ y / z) (z₀ := z)
    ((continuous_id.div_const z).continuousAt) (by simp [div_self hz]) (by simp [div_self hz])
  refine (hev.filter_mono nhdsWithin_le_nhds).mono fun y hy ↦ ?_
  simp only [Function.comp_apply, id]
  unfold psF pwF
  rw [← h]
  unfold pwF
  rw [← div_pow, Complex.pow_cpow_nat_inv hL.ne' hy.1 hy.2]
  field_simp

end Germs

/-! ### A root step over a differential subfield -/

/-- **A root step keeps elementary integrability**: `DS S₂` generated over `DS S₁` by `ρ` with
`ρ^L ∈ DS S₁`, `ρ ≠ 0`. -/
theorem hei_rootStep {z₀ : ℂ} {S₁ S₂ : Set (Mer z₀)} {L : ℕ} (hL : 0 < L) (ρ : Mer z₀)
    (hρ0 : ρ ≠ 0) (hρL : ρ ^ L ∈ DS S₁) (hρ : ρ ∈ DS S₂)
    (h₁₂ : ∀ t ∈ S₁, t ∈ DS S₂)
    (h₂₁ : ∀ t ∈ S₂, t ∈ IntermediateField.adjoin ℂ ((DS S₁ : Set (Mer z₀)) ∪ {ρ}))
    (f₁ : DF S₁) (f₂ : DF S₂) (hf : (f₁ : Mer z₀) = (f₂ : Mer z₀)) :
    HasElementaryIntegral f₁ ↔ HasElementaryIntegral f₂ := by
  letI := cDiff
  haveI := DF_diffAlg S₂
  have hle : DS S₁ ≤ DS S₂ := DS_le_of_mem h₁₂
  let N : IntermediateField ℂ (DF S₂) :=
    { carrier := {a : DF S₂ | (a : Mer z₀) ∈ DS S₁}
      mul_mem' := fun ha hb ↦ (DS S₁).mul_mem ha hb
      add_mem' := fun ha hb ↦ (DS S₁).add_mem ha hb
      algebraMap_mem' := fun c ↦ (DS S₁).algebraMap_mem c
      inv_mem' := fun _ ha ↦ (DS S₁).inv_mem ha }
  have hNc : DerivClosed N := fun a ha ↦ DS_closed S₁ a.1 ha
  letI : Differential N := differentialOfDerivClosed hNc
  let j : DF S₁ →+* N :=
    { toFun := fun a ↦ ⟨⟨a.1, hle a.2⟩, a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hj : ∀ a, (j a)′ = 1 * j a′ := fun a ↦ by rw [one_mul]; rfl
  have hjs : Function.Surjective j := fun b ↦ ⟨⟨b.1.1, b.2⟩, rfl⟩
  have hmap : HasElementaryIntegral (j f₁) ↔ HasElementaryIntegral f₁ :=
    hei_map_scaled j 1 one_ne_zero (Derivation.map_one_eq_zero _) hj hjs f₁
  let ρD : DF S₂ := ⟨ρ, hρ⟩
  let gs : List (DF S₂ × DF S₂) := [(ρD, 0)]
  have hSteps : Differential.Steps (⊥ : IntermediateField N (DF S₂)) gs := by
    refine ⟨?_, trivial⟩
    let aN : N := ⟨⟨ρ ^ L, hle hρL⟩, hρL⟩
    refine Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨algebraMap N (DF S₂) aN, (⊥ : IntermediateField N (DF S₂)).algebraMap_mem aN, L, hL,
        ?_⟩)))⟩
    apply Subtype.ext
    change ρ ^ L = ρ ^ L
    rfl
  have htop : ∀ z : DF S₂, z ∈ Differential.stepTop (⊥ : IntermediateField N (DF S₂)) gs := by
    set K := Differential.stepTop (⊥ : IntermediateField N (DF S₂)) gs
    let MK : IntermediateField ℂ (Mer z₀) := (K.restrictScalars ℂ).map (DS S₂).val
    set U : Set (Mer z₀) := (DS S₁ : Set (Mer z₀)) ∪ {ρ}
    have hU : U ⊆ (MK : Set (Mer z₀)) := by
      rintro u (hu | hu)
      · let uN : N := ⟨⟨u, hle hu⟩, hu⟩
        have huK : (uN : DF S₂) ∈ K :=
          stepTop_le N gs ⊥ ((⊥ : IntermediateField N (DF S₂)).algebraMap_mem uN)
        exact ⟨(uN : DF S₂), huK, rfl⟩
      · rw [Set.mem_singleton_iff] at hu
        rw [hu]
        have hmem : (ρD, (0 : DF S₂)) ∈ gs := List.mem_singleton.mpr rfl
        exact ⟨ρD, mem_stepTop_fst N gs ⊥ hmem, rfl⟩
    set A := IntermediateField.adjoin ℂ U
    have hAMK : A ≤ MK := IntermediateField.adjoin_le_iff.mpr hU
    have hρA : ρ ∈ A := IntermediateField.subset_adjoin ℂ U (Or.inr rfl)
    have hAd : ∀ u ∈ U, u′ ∈ A := by
      rintro u (hu | hu)
      · exact IntermediateField.subset_adjoin ℂ U (Or.inl (DS_closed S₁ u hu))
      · rw [Set.mem_singleton_iff] at hu
        rw [hu]
        -- `L ρ^{L-1} ρ′ = (ρ^L)′`
        have hd : (ρ ^ L)′ = (L : Mer z₀) * ρ ^ (L - 1) * ρ′ := by
          rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; ring
        have hc : (L : Mer z₀) * ρ ^ (L - 1) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hL.ne') (pow_ne_zero _ hρ0)
        have hρ' : ρ′ = (ρ ^ L)′ / ((L : Mer z₀) * ρ ^ (L - 1)) := by
          rw [hd, mul_div_cancel_left₀ _ hc]
        rw [hρ']
        refine A.div_mem (IntermediateField.subset_adjoin ℂ U (Or.inl (DS_closed S₁ _ hρL)))
          (A.mul_mem (natCast_mem A L) (pow_mem hρA (L - 1)))
    have hDS_A : DS S₂ ≤ A := sInf_le ⟨h₂₁, deriv_mem_adjoin U hAd⟩
    intro z
    obtain ⟨w, hwK, hwz⟩ := hAMK (hDS_A z.2)
    have : w = z := Subtype.ext hwz
    rwa [← this]
  have hst := Differential.hei_iff_steps N hNc gs hSteps htop (j f₁)
  have hjf : ((j f₁ : N) : DF S₂) = f₂ := Subtype.ext hf
  rw [hjf] at hst
  exact hmap.symm.trans hst.symm

/-! ### Along an isomorphism rescaling the derivation by any element -/

/-- **Along a ring isomorphism `j` with `(j a)′ = κ · j(a′)` (`κ ≠ 0`), `∫ f` is elementary iff
`∫ κ · j(f)` is.** -/
theorem hei_map_rescaled {K : Type} {L : Type} [Field K] [Differential K] [CharZero K]
    [Field L] [Differential L] (j : K →+* L) (κ : L) (hκ0 : κ ≠ 0)
    (hj : ∀ a, (j a)′ = κ * j a′) (hs : Function.Surjective j) (f : K) :
    HasElementaryIntegral (κ * j f) ↔ HasElementaryIntegral f := by
  have hj' : ∀ a, (rescale ‹Differential L› κ⁻¹).deriv (j a) = j a′ := by
    intro a
    rw [rescale_deriv]
    change κ⁻¹ * (j a)′ = j a′
    rw [hj, ← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]
  have h1 := @hasElementaryIntegral_map_iff K _ _ _ L _ (rescale ‹Differential L› κ⁻¹) j hj'
    (fun z ↦ Subfield.subset_closure (Or.inl (hs z))) f
  have h2 := hasElementaryIntegral_rescale_iff ‹Differential L› κ⁻¹ (κ * j f) (inv_ne_zero hκ0)
  rw [← mul_assoc, inv_mul_cancel₀ hκ0, one_mul] at h2
  rw [← h1, h2]

/-! ### Substituting `x = y^L` -/

lemma good_mkNat_x (z₀ : ℂ) (ov : UE → Option ℂ) : ∀ k : ℕ, Good z₀ ov (mkNat .x k)
  | 0 => trivial
  | k + 1 => by
    unfold mkNat
    split_ifs
    · trivial
    · exact ⟨good_mkNat_x z₀ ov k, trivial⟩

lemma nodes_mkNat_x : ∀ k : ℕ, (mkNat .x k).nodes = []
  | 0 => rfl
  | k + 1 => by
    unfold mkNat
    split_ifs
    · rfl
    · simp [UE.nodes, nodes_mkNat_x k]

lemma val_mkNat {E : Type*} [Field E] (x : E) (ρ : UE → E) (a : UE) :
    ∀ k : ℕ, UE.val x ρ (mkNat a k) = UE.val x ρ a ^ k
  | 0 => by simp [mkNat, UE.val]
  | k + 1 => by
    unfold mkNat
    split_ifs with hk
    · subst hk; simp
    · rw [pow_succ, ← val_mkNat x ρ a k]; rfl

lemma fv_mkNat_x (o : UE → Option ℂ) : ∀ k : ℕ, fv o (mkNat .x k) = pwF k
  | 0 => by funext y; simp [mkNat, fv, pwF]
  | k + 1 => by
    unfold mkNat
    split_ifs with hk
    · subst hk; funext y; simp [fv, pwF]
    · funext y
      change fv o (mkNat .x k) y * y = y ^ (k + 1)
      rw [fv_mkNat_x o k, pow_succ]; rfl

/-- `L x^{L−1}`. -/
def kapE (L : ℕ) : UE := .mul (.cst (L : ℚ)) (mkNat .x (L - 1))

lemma nodes_kapE (L : ℕ) : (kapE L).nodes = [] := by
  simp [kapE, UE.nodes, nodes_mkNat_x]

lemma good_kapE (z₀ : ℂ) (ov : UE → Option ℂ) (L : ℕ) : Good z₀ ov (kapE L) :=
  ⟨trivial, good_mkNat_x z₀ ov _⟩

/-- `L y^{L−1}` in the field of the functions of the substituted expression. -/
def kapR (L : ℕ) (z : ℂ) (e₁ : UE) : RM.RF z ov0 e₁ :=
  ⟨kapM L z, (DS _).mul_mem ((DS _).algebraMap_mem _)
    (pow_mem (subset_DS (T z ov0 e₁) (Set.mem_insert _ _)) (L - 1))⟩

lemma kapR_coe (L : ℕ) (z : ℂ) (e₁ : UE) : ((kapR L z e₁ : RM.RF z ov0 e₁) : Mer z) = kapM L z :=
  rfl

section Subst

variable {L : ℕ} (hL : 0 < L) {z w : ℂ} (hz : z ≠ 0) (h : pwF L z = w)

include hL hz h in
/-- **The node germs of `substX (x^L) e` are the images of those of `e`.** -/
lemma ρM_substP (s : UE) :
    ρM z ov0 (substX (mkNat .x L) s) = pwM hL hz h (ρM w ov0 s) := by
  classical
  have hfv : fv ov0 (substX (mkNat .x L) s) = fv ov0 s ∘ pwF L := by
    rw [fv_substX (ov := ov0) (ov' := ov0) (fun _ ↦ rfl) s, fv_mkNat_x]
  by_cases hm : MeromorphicAt (fv ov0 s) w
  · rw [ρM_eq hm, pwM_mk]
    have hm' : MeromorphicAt (fv ov0 (substX (mkNat .x L) s)) z := by
      rw [hfv]; exact pwF_mer h hm
    rw [ρM_eq hm', mk_eq_mk, hfv]
  · have hm' : ¬ MeromorphicAt (fv ov0 (substX (mkNat .x L) s)) z := by
      intro hm'
      rw [hfv] at hm'
      exact hm (mer_of_pw hL hz h hm')
    rw [show ρM w ov0 s = 0 by simp [ρM, hm],
      show ρM z ov0 (substX (mkNat .x L) s) = 0 by simp [ρM, hm'], map_zero]

lemma pwM_xM : pwM hL hz h (xM w) = xM z ^ L := by
  rw [xM, pwM_mk, xM, mk_pow, mk_eq_mk]
  exact Eventually.of_forall fun _ ↦ rfl

/-- The generators at `w`, with `ρ₀`. -/
abbrev S2 (e : UE) : Set (Mer w) := insert (rho0 hz h) (T w ov0 e)

include hL in
lemma pw_mem (e : UE) :
    ∀ a ∈ DS (S2 hz h e), pwM hL hz h a ∈ DS (T z ov0 (substX (mkNat .x L) e)) := by
  set E := DS (T z ov0 (substX (mkNat .x L) e))
  have hxE : xM z ∈ E := subset_DS _ (Set.mem_insert _ _)
  have hκE : kapM L z ∈ E := E.mul_mem (E.algebraMap_mem _) (pow_mem hxE (L - 1))
  let C : IntermediateField ℂ (Mer w) :=
    { carrier := {a | pwM hL hz h a ∈ E}
      mul_mem' := fun {a b} ha hb ↦ by
        change pwM hL hz h (a * b) ∈ E; rw [map_mul]; exact E.mul_mem ha hb
      add_mem' := fun {a b} ha hb ↦ by
        change pwM hL hz h (a + b) ∈ E; rw [map_add]; exact E.add_mem ha hb
      algebraMap_mem' := fun c ↦ by
        change pwM hL hz h (algebraMap ℂ (Mer w) c) ∈ E
        rw [pwM_const]; exact E.algebraMap_mem c
      inv_mem' := fun a ha ↦ by
        change pwM hL hz h a⁻¹ ∈ E; rw [map_inv₀]; exact E.inv_mem ha }
  have hle : DS (S2 hz h e) ≤ C := by
    refine sInf_le ⟨?_, ?_⟩
    · rintro t (rfl | rfl | ⟨s, hs, rfl⟩)
      · change pwM hL hz h (rho0 hz h) ∈ E
        rw [pwM_rho0]; exact hxE
      · change pwM hL hz h (xM w) ∈ E
        rw [pwM_xM]; exact pow_mem hxE L
      · change pwM hL hz h (ρM w ov0 s) ∈ E
        rw [← ρM_substP hL hz h]
        refine subset_DS _ (Set.mem_insert_of_mem _ ⟨substX (mkNat .x L) s, ?_, rfl⟩)
        change substX (mkNat .x L) s ∈ (substX (mkNat .x L) e).nodes
        rw [nodes_substX (nodes_mkNat_x L)]
        exact List.mem_map_of_mem hs
    · intro a ha
      change pwM hL hz h a′ ∈ E
      have h1 : (pwM hL hz h a)′ ∈ E := DS_closed _ _ ha
      rw [pwM_deriv] at h1
      have e1 : pwM hL hz h a′ = (kapM L z)⁻¹ * (kapM L z * pwM hL hz h a′) := by
        rw [← mul_assoc, inv_mul_cancel₀ (kapM_ne hL z), one_mul]
      rw [e1]
      exact E.mul_mem (E.inv_mem hκE) h1
  exact fun a ha ↦ hle ha

include hL hz h in
/-- **The map of the fields of the functions**: `a ↦ a ∘ (y ↦ y^L)`. -/
def pwR (e : UE) : DF (S2 hz h e) →+* RM.RF z ov0 (substX (mkNat .x L) e) where
  toFun a := ⟨pwM hL hz h a.1, pw_mem hL hz h e a.1 a.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (pwM hL hz h) a.1 b.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add (pwM hL hz h) a.1 b.1)

lemma pwR_coe (e : UE) (a : DF (S2 hz h e)) :
    ((pwR hL hz h e a : RM.RF z ov0 (substX (mkNat .x L) e)) : Mer z) = pwM hL hz h a.1 := rfl

lemma rho0_mem (e : UE) : rho0 hz h ∈ DS (S2 hz h e) := subset_DS _ (Set.mem_insert _ _)

lemma pwR_surj (e : UE) : Function.Surjective (pwR hL hz h e) := by
  set E := DS (T z ov0 (substX (mkNat .x L) e))
  let Φa : Mer w →ₐ[ℂ] Mer z := { pwM hL hz h with commutes' := pwM_const hL hz h }
  let I : IntermediateField ℂ (Mer z) := (DS (S2 hz h e)).map Φa
  have hI : ∀ a ∈ DS (S2 hz h e), pwM hL hz h a ∈ I := fun a ha ↦ ⟨a, ha, rfl⟩
  have hκ : kapM L z ∈ I := by
    have : kapM L z = pwM hL hz h (algebraMap ℂ (Mer w) (L : ℂ) * rho0 hz h ^ (L - 1)) := by
      rw [kapM, map_mul, map_pow, pwM_const, pwM_rho0]
    rw [this]
    exact hI _ ((DS _).mul_mem ((DS _).algebraMap_mem _) (pow_mem (rho0_mem hz h e) (L - 1)))
  have hle : E ≤ I := by
    refine sInf_le ⟨?_, ?_⟩
    · rintro t (rfl | ⟨s', hs', rfl⟩)
      · rw [← pwM_rho0 hL hz h]; exact hI _ (rho0_mem hz h e)
      · change s' ∈ (substX (mkNat .x L) e).nodes at hs'
        rw [nodes_substX (nodes_mkNat_x L)] at hs'
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        rw [ρM_substP hL hz h]
        exact hI _ (subset_DS _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)))
    · rintro b ⟨a, ha, rfl⟩
      change (pwM hL hz h a)′ ∈ I
      rw [pwM_deriv]
      exact I.mul_mem hκ (hI _ (DS_closed _ _ ha))
  intro b
  obtain ⟨a, ha, hab⟩ := hle b.2
  exact ⟨⟨a, ha⟩, Subtype.ext hab⟩

lemma pwR_deriv (e : UE) (a : DF (S2 hz h e)) :
    (pwR hL hz h e a)′ = kapR L z (substX (mkNat .x L) e) * pwR hL hz h e a′ := by
  apply Subtype.ext
  rw [DF_deriv, pwR_coe, pwM_deriv hL hz h a.1]
  change _ = ((kapR L z (substX (mkNat .x L) e) : RM.RF z ov0 (substX (mkNat .x L) e)) : Mer z) *
    ((pwR hL hz h e a′ : RM.RF z ov0 (substX (mkNat .x L) e)) : Mer z)
  rw [kapR_coe, pwR_coe, DF_deriv]

end Subst

/-- **`x = y^L`**: `∫ f(x) dx` is elementary at `z^L` iff `∫ L y^{L−1} f(y^L) dy` is at `z ≠ 0`,
each over the differential field of the germs of its own node functions (the substituted
expression good at `z`). -/
theorem hei_powX {L : ℕ} (hL : 0 < L) {z : ℂ} (hz : z ≠ 0) (e : UE)
    (hg : Good z ov0 (substX (mkNat .x L) e)) :
    HasElementaryIntegral (gR (z ^ L) ov0 e) ↔
      HasElementaryIntegral (gR z ov0 (.mul (kapE L) (substX (mkNat .x L) e))) := by
  have h : pwF L z = z ^ L := rfl
  -- the root step at `z^L`
  have hρ0 : rho0 hz h ≠ 0 := by
    intro h0
    have h1 := rho0_pow hL hz h
    rw [h0, zero_pow hL.ne'] at h1
    exact xM_ne _ h1.symm
  have h₁₂ : ∀ t ∈ T (z ^ L) ov0 e, t ∈ DS (S2 hz h e) :=
    fun t ht ↦ subset_DS _ (Set.mem_insert_of_mem _ ht)
  let f₂ : DF (S2 hz h e) := ⟨(gR (z ^ L) ov0 e : Mer (z ^ L)), DS_le_of_mem h₁₂ (gR _ _ e).2⟩
  have hstep : HasElementaryIntegral (gR (z ^ L) ov0 e) ↔ HasElementaryIntegral f₂ := by
    refine hei_rootStep hL (rho0 hz h) hρ0 ?_ (rho0_mem hz h e) h₁₂ ?_ _ _ rfl
    · rw [rho0_pow hL hz h]; exact subset_DS _ (Set.mem_insert _ _)
    · rintro t (rfl | ht)
      · exact IntermediateField.subset_adjoin ℂ _ (Or.inr rfl)
      · exact IntermediateField.subset_adjoin ℂ _ (Or.inl (subset_DS _ ht))
  -- the map of the fields
  have hκ0 : kapR L z (substX (mkNat .x L) e) ≠ 0 := by
    intro h0
    have h1 := congrArg Subtype.val h0
    rw [kapR_coe] at h1
    exact kapM_ne hL z h1
  have hmap := hei_map_rescaled (pwR hL hz h e) (kapR L z (substX (mkNat .x L) e)) hκ0
    (pwR_deriv hL hz h e) (pwR_surj hL hz h e) f₂
  have hgr : pwR hL hz h e f₂ = gR z ov0 (substX (mkNat .x L) e) := by
    apply Subtype.ext
    rw [pwR_coe]
    change pwM hL hz h ((gR (z ^ L) ov0 e : Mer (z ^ L))) =
      ((gR z ov0 (substX (mkNat .x L) e) : RM.RF z ov0 (substX (mkNat .x L) e)) : Mer z)
    rw [gR, val_R_coe e e (fun _ h ↦ h), gR,
      val_R_coe (substX (mkNat .x L) e) (substX (mkNat .x L) e) (fun _ h ↦ h), val_substX,
      val_mkNat, ← val_map (pwM hL hz h) (xM (z ^ L)) (ρM (z ^ L) ov0)
        (fun s ↦ ρM z ov0 (substX (mkNat .x L) s)) e (fun s _ ↦ ρM_substP hL hz h s),
      pwM_xM]
    rfl
  -- `L y^{L−1}` as a factor of the expression
  have hn := hei_gR_nodes (e₁ := .mul (kapE L) (substX (mkNat .x L) e))
    (e := substX (mkNat .x L) e) hg (fun s hs ↦ by
      simpa [UE.nodes, nodes_kapE] using hs)
  have hv : UE.val (xR z ov0 (substX (mkNat .x L) e)) (ρR z ov0 (substX (mkNat .x L) e))
      (.mul (kapE L) (substX (mkNat .x L) e)) =
        kapR L z (substX (mkNat .x L) e) * gR z ov0 (substX (mkNat .x L) e) := by
    change UE.val _ _ (kapE L) * gR z ov0 (substX (mkNat .x L) e) = _
    congr 1
    apply Subtype.ext
    rw [kapR_coe]
    simp [kapE, UE.val, val_mkNat, kapM, xR]
  rw [hstep, ← hmap, hgr, hn, hv]

/-! ### The reading: roots of `x` as powers of `t` -/

/-- `e` with `x` replaced by `x^L` and `root(x, n)` by `x^{L/n}` (`n ∣ L`). -/
def powSub (L : ℕ) : UE → UE
  | .x => mkNat .x L
  | .cst q => .cst q
  | .add a b => .add (powSub L a) (powSub L b)
  | .mul a b => .mul (powSub L a) (powSub L b)
  | .neg a => .neg (powSub L a)
  | .inv a => .inv (powSub L a)
  | .root n a => if a = .x ∧ n ≠ 0 ∧ n ∣ L then mkNat .x (L / n) else .root n (powSub L a)
  | .exp a => .exp (powSub L a)
  | .log a => .log (powSub L a)
  | .atan a => .atan (powSub L a)

/-- **The read integrand** `L x^{L−1} · powSub L e` (in the variable `t`, written `x`). -/
def powRead (L : ℕ) (e : UE) : UE := .mul (kapE L) (powSub L e)

/-- At a point where `(y^L)^{1/n} = y^{L/n}` for every `n ∣ L`, `powSub L e` and
`substX (x^L) e` have the same value. -/
lemma fv_powSub_pt (L : ℕ) (y : ℂ)
    (hy : ∀ n : ℕ, n ≠ 0 → n ∣ L → (y ^ L) ^ ((n : ℂ)⁻¹) = y ^ (L / n)) :
    ∀ e : UE, fv ov0 (powSub L e) y = fv ov0 (substX (mkNat .x L) e) y
  | .x => rfl
  | .cst _ => rfl
  | .add a b => by
    change fv ov0 (powSub L a) y + fv ov0 (powSub L b) y =
      fv ov0 (substX (mkNat .x L) a) y + fv ov0 (substX (mkNat .x L) b) y
    rw [fv_powSub_pt L y hy a, fv_powSub_pt L y hy b]
  | .mul a b => by
    change fv ov0 (powSub L a) y * fv ov0 (powSub L b) y =
      fv ov0 (substX (mkNat .x L) a) y * fv ov0 (substX (mkNat .x L) b) y
    rw [fv_powSub_pt L y hy a, fv_powSub_pt L y hy b]
  | .neg a => by
    change -fv ov0 (powSub L a) y = -fv ov0 (substX (mkNat .x L) a) y
    rw [fv_powSub_pt L y hy a]
  | .inv a => by
    change (fv ov0 (powSub L a) y)⁻¹ = (fv ov0 (substX (mkNat .x L) a) y)⁻¹
    rw [fv_powSub_pt L y hy a]
  | .root n a => by
    by_cases hc : a = .x ∧ n ≠ 0 ∧ n ∣ L
    · simp only [powSub]
      rw [if_pos hc]
      obtain ⟨rfl, hn, hd⟩ := hc
      change fv ov0 (mkNat .x (L / n)) y = fv ov0 (mkNat .x L) y ^ ((n : ℂ)⁻¹)
      rw [fv_mkNat_x, fv_mkNat_x]
      exact (hy n hn hd).symm
    · simp only [powSub]
      rw [if_neg hc]
      change fv ov0 (powSub L a) y ^ ((n : ℂ)⁻¹) =
        fv ov0 (substX (mkNat .x L) a) y ^ ((n : ℂ)⁻¹)
      rw [fv_powSub_pt L y hy a]
  | .exp a => by
    change Complex.exp (fv ov0 (powSub L a) y) = Complex.exp (fv ov0 (substX (mkNat .x L) a) y)
    rw [fv_powSub_pt L y hy a]
  | .log a => by
    change Complex.log (fv ov0 (powSub L a) y) = Complex.log (fv ov0 (substX (mkNat .x L) a) y)
    rw [fv_powSub_pt L y hy a]
  | .atan a => by
    change Complex.arctan (fv ov0 (powSub L a) y) =
      Complex.arctan (fv ov0 (substX (mkNat .x L) a) y)
    rw [fv_powSub_pt L y hy a]

/-- **Near a positive real point `t`, `(y^L)^{1/n} = y^{L/n}` for every `n ∣ L`.** -/
lemma ev_root_id {t : ℚ} (ht : 0 < t) (L : ℕ) :
    ∀ᶠ y in 𝓝 (t : ℂ), ∀ n : ℕ, n ≠ 0 → n ∣ L → (y ^ L) ^ ((n : ℂ)⁻¹) = y ^ (L / n) := by
  have hall : ∀ n ∈ Finset.range (L + 1), ∀ᶠ y in 𝓝 (t : ℂ),
      n ≠ 0 → n ∣ L → (y ^ L) ^ ((n : ℂ)⁻¹) = y ^ (L / n) := by
    intro n _
    by_cases hn : n = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hn h
    have hpos : 0 < (((t : ℂ)) ^ (L / n)).re ∧ (((t : ℂ)) ^ (L / n)).im = 0 := by
      have : ((t : ℂ)) ^ (L / n) = (((t : ℝ) ^ (L / n) : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨pow_pos (by exact_mod_cast ht) _, rfl⟩
    have hev := ev_arg_small hn (g := fun y : ℂ ↦ y ^ (L / n)) (z₀ := (t : ℂ))
      (continuous_pow _).continuousAt hpos.1 hpos.2
    filter_upwards [hev] with y hy
    intro _ hd
    have hL : y ^ L = (y ^ (L / n)) ^ n := by
      rw [← pow_mul, Nat.div_mul_cancel hd]
    rw [hL, Complex.pow_cpow_nat_inv hn hy.1 hy.2]
  have h2 := (Filter.eventually_all_finset (Finset.range (L + 1))).mpr hall
  filter_upwards [h2] with y hy
  intro n hn hd
  by_cases hL0 : L = 0
  · subst hL0
    simp
  exact hy n (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd)))
    hn hd

/-- **`x = t^L` with the roots of `x` read as powers of `t`**: at a positive rational `t` where
the substituted expression and the reading are good, `∫ f(x) dx` is elementary at `t^L` iff
`∫ powRead L e` is elementary at `t`, each over the differential field of the germs of its own
node functions. -/
theorem hei_powRead {L : ℕ} (hL : 0 < L) {t : ℚ} (ht : 0 < t) (e : UE)
    (hg₁ : Good (t : ℂ) ov0 (substX (mkNat .x L) e)) (hg₂ : Good (t : ℂ) ov0 (powSub L e)) :
    HasElementaryIntegral (gR ((t : ℂ) ^ L) ov0 e) ↔
      HasElementaryIntegral (gR (t : ℂ) ov0 (powRead L e)) := by
  have hz : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [hei_powX hL hz e hg₁]
  refine hei_germ_eq' ⟨good_kapE _ _ L, hg₁⟩ ⟨good_kapE _ _ L, hg₂⟩ ?_
  filter_upwards [ev_root_id ht L] with y hy
  change fv ov0 (kapE L) y * fv ov0 (substX (mkNat .x L) e) y =
    fv ov0 (kapE L) y * fv ov0 (powSub L e) y
  rw [fv_powSub_pt L y hy e]

end Uni.PW
