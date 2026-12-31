import RischTragerBronstein.Mixed.RealModel
import RischTragerBronstein.Mixed.RealAntiSqrt271

/-!
# From the derivative in the field of germs to the derivative of the real function (a271, G9-B)

`Mixed/RealModel.lean` gives, at a point `z₀`, the differential field `Mer z₀` of germs of
meromorphic functions, the values `xM`, `ρM` (the germs of `z` and of the node functions) and
`val_M`: the value of an expression is the germ of its function `fv`.  At real points the
functions are the real functions `rv` (`fv_ofReal`).

* `hasDerivAt_rv` (**the transfer**): if `F` is regular at the real point `t` (`Reg`: analytic
  arguments, no division by a function vanishing at `t`), the arguments of its logarithms and
  roots are positive at `t` (`PosAt`), and the derivative of the value of `F` in `Mer t` is the
  germ of a function `g` continuous at `t`, then `HasDerivAt (rv F) (g t).re t`.
  This lemma is about any expression: it turns every certified antiderivative
  "`(val F)′ = val f` in every differential field realizing the nodes" into a statement about
  the real function, once the nodes are realized in `Mer t`.
* `LA_M`: in `Mer z₀` the logarithms and arctangents of a regular expression have their
  derivatives.  (This is the part of `RM.realizes_M` that needs no transcendence statement, proved
  again here so that the theorems below depend on no axiom but the three standard ones.)
* `integrateRealQ_hasDerivAt`, `integrateRealSqrt_hasDerivAt`: for the real antiderivative `F`
  of `A/D` over `ℚ` or `ℚ(√d)` (`RA271.integrateRealQ`, `RA271.integrateRealSqrt`),
  `HasDerivAt (rv F) (A(t)/D(t)) t` at every real `t` with `D(t) ≠ 0` where `F` has no division
  by zero (`RegR`) and the arguments of its logarithms and roots are positive (`PosAt`).
-/

open Filter Topology Set Polynomial Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

noncomputable section

namespace Uni

namespace RT271

open RM

/-- No placeholder. -/
abbrev ovN : UE → Option ℂ := fun _ ↦ none

/-- **Regular at `z₀`**: every function met in the expression is analytic at `z₀`. -/
def Reg (z₀ : ℂ) : UE → Prop
  | .x => True
  | .cst _ => True
  | .add a b => Reg z₀ a ∧ Reg z₀ b
  | .mul a b => Reg z₀ a ∧ Reg z₀ b
  | .neg a => Reg z₀ a
  | .inv a => Reg z₀ a ∧ fv ovN a z₀ ≠ 0
  | .root n a => Reg z₀ a ∧ n ≠ 0 ∧ fv ovN a z₀ ∈ Complex.slitPlane
  | .exp a => Reg z₀ a
  | .log a => Reg z₀ a ∧ fv ovN a z₀ ∈ Complex.slitPlane
  | .atan a => Reg z₀ a ∧
      (1 + fv ovN a z₀ * Complex.I) / (1 - fv ovN a z₀ * Complex.I) ∈ Complex.slitPlane

/-- The real conditions of regularity: no division by zero at `t`, no root of order zero. -/
def RegR (t : ℝ) : UE → Prop
  | .x => True
  | .cst _ => True
  | .add a b => RegR t a ∧ RegR t b
  | .mul a b => RegR t a ∧ RegR t b
  | .neg a => RegR t a
  | .inv a => RegR t a ∧ rv a t ≠ 0
  | .root n a => RegR t a ∧ n ≠ 0
  | .exp a => RegR t a
  | .log a => RegR t a
  | .atan a => RegR t a

variable {z₀ : ℂ}

theorem an : ∀ e : UE, Reg z₀ e → AnalyticAt ℂ (fv ovN e) z₀
  | .x, _ => analyticAt_id
  | .cst _, _ => analyticAt_const
  | .add a b, h => (an a h.1).add (an b h.2)
  | .mul a b, h => (an a h.1).mul (an b h.2)
  | .neg a, h => (an a h).neg
  | .inv a, h => (an a h.1).inv h.2
  | .root n a, h => (an a h.1).cpow analyticAt_const h.2.2
  | .exp a, h => by
    rw [fv_exp_none rfl]
    exact (an a h).cexp'
  | .log a, h => (an a h.1).clog h.2
  | .atan a, h => atan_analytic (an a h.1) h.2

theorem good_of_reg : ∀ e : UE, Reg z₀ e → Good z₀ ovN e
  | .x, _ => trivial
  | .cst _, _ => trivial
  | .add a b, h => ⟨good_of_reg a h.1, good_of_reg b h.2⟩
  | .mul a b, h => ⟨good_of_reg a h.1, good_of_reg b h.2⟩
  | .neg a, h => good_of_reg a h
  | .inv a, h => good_of_reg a h.1
  | .root n a, h => ⟨good_of_reg a h.1, h.2.1, Or.inl ⟨an a h.1, h.2.2⟩⟩
  | .exp a, h => ⟨good_of_reg a h, fun c hc ↦ absurd hc (by simp), fun _ ↦ an a h⟩
  | .log a, h => ⟨good_of_reg a h.1, Or.inl ⟨an a h.1, h.2⟩⟩
  | .atan a, h => ⟨good_of_reg a h.1, an a h.1, h.2⟩

/-- For a real `w`, `(1 + wi)/(1 − wi)` is not on the cut. -/
lemma atan_slit (w : ℝ) :
    (1 + (w : ℂ) * Complex.I) / (1 - (w : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  have hd : (1 - (w : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hw : (1 + (w : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + w ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  have hz : (1 + (w : ℂ) * Complex.I) / (1 - (w : ℂ) * Complex.I) =
      (((1 - w ^ 2) / (1 + w ^ 2) : ℝ) : ℂ) + ((2 * w / (1 + w ^ 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [div_eq_iff hd]
    field_simp
    linear_combination (2 * (w : ℂ) ^ 2) * hI
  rw [hz, Complex.mem_slitPlane_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  by_cases h0 : w = 0
  · left
    rw [h0]
    norm_num
  · right
    have : (0 : ℝ) < 1 + w ^ 2 := by positivity
    exact div_ne_zero (mul_ne_zero two_ne_zero h0) this.ne'

theorem reg_of {t : ℝ} : ∀ e : UE, PosAt t e → RegR t e → Reg (t : ℂ) e
  | .x, _, _ => trivial
  | .cst _, _, _ => trivial
  | .add a b, hp, hr => ⟨reg_of a hp.1 hr.1, reg_of b hp.2 hr.2⟩
  | .mul a b, hp, hr => ⟨reg_of a hp.1 hr.1, reg_of b hp.2 hr.2⟩
  | .neg a, hp, hr => reg_of a hp hr
  | .inv a, hp, hr => ⟨reg_of a hp hr.1, by
      rw [fv_ofReal t a hp]
      exact_mod_cast hr.2⟩
  | .root n a, hp, hr => ⟨reg_of a hp.1 hr.1, hr.2, by
      rw [fv_ofReal t a hp.1]
      exact Complex.ofReal_mem_slitPlane.mpr hp.2⟩
  | .exp a, hp, hr => reg_of a hp hr
  | .log a, hp, hr => ⟨reg_of a hp.1 hr, by
      rw [fv_ofReal t a hp.1]
      exact Complex.ofReal_mem_slitPlane.mpr hp.2⟩
  | .atan a, hp, hr => ⟨reg_of a hp hr, by
      rw [fv_ofReal t a hp]
      exact atan_slit _⟩

lemma rv_cont {t : ℝ} (e : UE) (hreg : Reg (t : ℂ) e) (hpos : ∀ᶠ s in 𝓝 t, PosAt s e) :
    ContinuousAt (rv e) t := by
  have h1 : ContinuousAt (fun s : ℝ ↦ (fv ovN e (s : ℂ)).re) t :=
    Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ)) (an e hreg).continuousAt
        Complex.continuous_ofReal.continuousAt)
  refine h1.congr (hpos.mono fun s hs ↦ ?_)
  simp only [fv_ofReal s e hs, Complex.ofReal_re]

theorem ev_pos {t : ℝ} : ∀ e : UE, Reg (t : ℂ) e → PosAt t e → ∀ᶠ s in 𝓝 t, PosAt s e
  | .x, _, _ => Eventually.of_forall fun _ ↦ trivial
  | .cst _, _, _ => Eventually.of_forall fun _ ↦ trivial
  | .add a b, hr, hp => (ev_pos a hr.1 hp.1).and (ev_pos b hr.2 hp.2)
  | .mul a b, hr, hp => (ev_pos a hr.1 hp.1).and (ev_pos b hr.2 hp.2)
  | .neg a, hr, hp => ev_pos a hr hp
  | .inv a, hr, hp => ev_pos a hr.1 hp
  | .root _ a, hr, hp => (ev_pos a hr.1 hp.1).and
      ((rv_cont a hr.1 (ev_pos a hr.1 hp.1)).eventually_mem (isOpen_Ioi.mem_nhds hp.2))
  | .exp a, hr, hp => ev_pos a hr hp
  | .log a, hr, hp => (ev_pos a hr.1 hp.1).and
      ((rv_cont a hr.1 (ev_pos a hr.1 hp.1)).eventually_mem (isOpen_Ioi.mem_nhds hp.2))
  | .atan a, hr, hp => ev_pos a hr.1 hp

/-- **The transfer.**  If the derivative of the value of `F` in the field of germs at the real
point `t` is the germ of `g`, continuous at `t`, then the real function `rv F` has derivative
`(g t).re` at `t`. -/
theorem hasDerivAt_rv (F : UE) (t : ℝ) (hreg : Reg (t : ℂ) F) (hpos : PosAt t F)
    (g : ℂ → ℂ) (hg : MeromorphicAt g (t : ℂ)) (hgc : ContinuousAt g (t : ℂ))
    (hd : (UE.val (xM (t : ℂ)) (ρM (t : ℂ) ovN) F)′ = mk g hg) :
    HasDerivAt (rv F) (g t).re t := by
  have han := an F hreg
  rw [val_M F (good_of_reg F hreg), deriv_mk, mk_eq_mk] at hd
  have hdc : ContinuousAt (deriv (fv ovN F)) (t : ℂ) := han.deriv.continuousAt
  have heq : deriv (fv ovN F) (t : ℂ) = g t :=
    tendsto_nhds_unique_of_eventuallyEq (hdc.tendsto.mono_left nhdsWithin_le_nhds)
      (hgc.tendsto.mono_left nhdsWithin_le_nhds) hd
  have hc : HasDerivAt (fv ovN F) (g t) (t : ℂ) := heq ▸ han.differentiableAt.hasDerivAt
  refine hc.real_of_complex.congr_of_eventuallyEq ((ev_pos F hreg hpos).mono fun s hs ↦ ?_)
  simp only [fv_ofReal s F hs, Complex.ofReal_re]

/-- **In the field of germs the logarithms and arctangents of a regular expression have their
derivatives** (the clauses of `realizes_M` that need no transcendence statement). -/
theorem LA_M (e : UE) (hreg : Reg z₀ e) : RA271.LA (xM z₀) (ρM z₀ ovN) e.nodes := by
  have hg := good_of_reg e hreg
  refine ⟨?_, ?_⟩
  · intro a hn
    have hgs : Good z₀ ovN (.log a) := good_of_node e hg _ hn
    rw [ρM_eq (mer _ hgs), val_M a hgs.1]
    rcases hgs.2 with ⟨ha, hs⟩ | ⟨c, hc, rfl⟩
    · refine ⟨?_, mk_ne_zero_of_continuousAt _ _ ha.continuousAt (Complex.slitPlane_ne_zero hs)⟩
      rw [deriv_mk, deriv_mk, div_eq_mul_inv, mk_inv, mk_mul, mk_eq_mk]
      filter_upwards [eventually_an ha, eventually_mem_of ha.continuousAt
        Complex.isOpen_slitPlane hs] with z hz hz'
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [show fv ovN (.log a) = fun t ↦ Complex.log (fv ovN a t) from rfl,
        (hz.differentiableAt.hasDerivAt.clog hz').deriv, div_eq_mul_inv]
    · refine ⟨?_, ?_⟩
      · rw [mk_const_deriv _ (fun z ↦ rfl), mk_const_deriv _ (fun z ↦ rfl), zero_div]
      · refine mk_ne_zero_of_eventually _ _ (Eventually.of_forall fun z ↦ ?_)
        show ((c : ℚ) : ℂ) ≠ 0
        exact_mod_cast hc
  · intro a hn
    have hgs : Good z₀ ovN (.atan a) := good_of_node e hg _ hn
    obtain ⟨hga, ha, hs⟩ := id hgs
    rw [ρM_eq (mer _ hgs), val_M a hga]
    have hcont : ContinuousAt
        (fun z ↦ (1 + fv ovN a z * Complex.I) / (1 - fv ovN a z * Complex.I)) z₀ :=
      (continuousAt_const.add (ha.continuousAt.mul continuousAt_const)).div
        (continuousAt_const.sub (ha.continuousAt.mul continuousAt_const)) (denom_ne hs)
    have hsq : MeromorphicAt (fun z ↦ 1 + fv ovN a z ^ 2) z₀ :=
      (MeromorphicAt.const 1 z₀).add ((mer a hga).pow 2)
    have hone : (1 : Mer z₀) + mk (fv ovN a) (mer a hga) ^ 2 = mk _ hsq := by
      rw [mk_pow, mk_one, mk_add]; rfl
    refine ⟨?_, ?_⟩
    · rw [hone, deriv_mk, deriv_mk, div_eq_mul_inv, mk_inv, mk_mul, mk_eq_mk]
      filter_upwards [eventually_an ha, eventually_mem_of hcont Complex.isOpen_slitPlane hs]
        with z hz hz'
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [show fv ovN (.atan a) = fun t ↦ Complex.arctan (fv ovN a t) from rfl,
        (hasDerivAt_arctan_comp hz.differentiableAt.hasDerivAt hz').deriv, div_eq_mul_inv]
    · rw [hone]
      refine mk_ne_zero_of_continuousAt _ _
        (continuousAt_const.add (ha.continuousAt.pow 2)) ?_
      rw [one_add_sq]
      exact mul_ne_zero (numer_ne hs) (denom_ne hs)

/-! ### The real antiderivatives of rational functions -/

open RA271 CPoly

lemma posAt_polyQ (t : ℝ) (p : CPoly ℚ) : PosAt t (polyUE UE.cst p) := by
  induction p with
  | nil => trivial
  | cons c p ih => exact ⟨trivial, trivial, ih⟩

lemma regR_polyQ (t : ℝ) (p : CPoly ℚ) : RegR t (polyUE UE.cst p) := by
  induction p with
  | nil => trivial
  | cons c p ih => exact ⟨trivial, trivial, ih⟩

lemma rv_polyQ (t : ℝ) (p : CPoly ℚ) : rv (polyUE UE.cst p) t = aeval t (toPoly p) := by
  induction p with
  | nil => simp [polyUE, rv]
  | cons c p ih => simp [polyUE, rv, ih]

/-- The integrand `A/D` as an expression. -/
def ratE (A D : CPoly ℚ) : UE := .mul (polyUE UE.cst A) (.inv (polyUE UE.cst D))

/-- **The real antiderivative over `ℚ` is an antiderivative of the real function**: at a real
point `t` with `D(t) ≠ 0`, where the arguments of the logarithms of `F` are positive and `F` has
no division by zero. -/
theorem integrateRealQ_hasDerivAt {A D : CPoly ℚ} {lc : ℚ} {as : List ℚ} {uvs : List (ℚ × ℚ)}
    {F : UE} (h : integrateRealQ A D lc as uvs = some F) (t : ℝ) (hp : PosAt t F)
    (hr : RegR t F) (hD : aeval t (toPoly D) ≠ 0) :
    HasDerivAt (rv F) (aeval t (toPoly A) / aeval t (toPoly D)) t := by
  have hreg := reg_of F hp hr
  have hpe : PosAt t (ratE A D) := ⟨posAt_polyQ t A, posAt_polyQ t D⟩
  have hre : RegR t (ratE A D) :=
    ⟨regR_polyQ t A, regR_polyQ t D, by rw [rv_polyQ]; exact hD⟩
  have hrege := reg_of (ratE A D) hpe hre
  have hspec := integrateRealQ_specLA h (xM (t : ℂ)) (ρM (t : ℂ) ovN) xM_deriv (LA_M F hreg)
  have hval : UE.val (xM (t : ℂ)) (ρM (t : ℂ) ovN) (ratE A D) =
      aeval (xM (t : ℂ)) (toPoly A) / aeval (xM (t : ℂ)) (toPoly D) := by
    simp only [ratE, UE.val, val_polyQ, div_eq_mul_inv]
  rw [← hval, val_M (ratE A D) (good_of_reg _ hrege)] at hspec
  have := hasDerivAt_rv F t hreg hp _ _ (an _ hrege).continuousAt hspec
  rw [fv_ofReal t (ratE A D) hpe, Complex.ofReal_re] at this
  simpa only [ratE, rv, Pi.mul_apply, Pi.inv_apply, rv_polyQ, div_eq_mul_inv] using this

/-- **The real antiderivative over `ℚ(√d)` is an antiderivative of the real function.** -/
theorem integrateRealSqrt_hasDerivAt {d : ℚ} {A D lc : CPoly ℚ} {as : List (CPoly ℚ)}
    {uvs : List (CPoly ℚ × CPoly ℚ)} {F : UE} (h : integrateRealSqrt d A D lc as uvs = some F)
    (t : ℝ) (hp : PosAt t F) (hr : RegR t F) (hD : aeval t (toPoly D) ≠ 0) :
    HasDerivAt (rv F) (aeval t (toPoly A) / aeval t (toPoly D)) t := by
  have hreg := reg_of F hp hr
  have hpe : PosAt t (ratE A D) := ⟨posAt_polyQ t A, posAt_polyQ t D⟩
  have hre : RegR t (ratE A D) :=
    ⟨regR_polyQ t A, regR_polyQ t D, by rw [rv_polyQ]; exact hD⟩
  have hrege := reg_of (ratE A D) hpe hre
  have hroot : ρM (t : ℂ) ovN (.root 2 (.cst d)) ^ 2 = ((d : ℚ) : Mer (t : ℂ)) := by
    have hm : MeromorphicAt (fv ovN (.root 2 (.cst d))) (t : ℂ) := by
      show MeromorphicAt (fun _ ↦ ((d : ℚ) : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹)) (t : ℂ)
      exact MeromorphicAt.const _ _
    rw [ρM_eq hm, mk_pow, ratCast_eq, mk_eq_mk]
    refine Eventually.of_forall fun z ↦ ?_
    show (((d : ℚ) : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹)) ^ 2 = ((d : ℚ) : ℂ)
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have hspec := integrateRealSqrt_specLA h (xM (t : ℂ)) (ρM (t : ℂ) ovN) xM_deriv (LA_M F hreg)
    hroot
  have hval : UE.val (xM (t : ℂ)) (ρM (t : ℂ) ovN) (ratE A D) =
      aeval (xM (t : ℂ)) (toPoly A) / aeval (xM (t : ℂ)) (toPoly D) := by
    simp only [ratE, UE.val, val_polyQ, div_eq_mul_inv]
  rw [← hval, val_M (ratE A D) (good_of_reg _ hrege)] at hspec
  have := hasDerivAt_rv F t hreg hp _ _ (an _ hrege).continuousAt hspec
  rw [fv_ofReal t (ratE A D) hpe, Complex.ofReal_re] at this
  simpa only [ratE, rv, Pi.mul_apply, Pi.inv_apply, rv_polyQ, div_eq_mul_inv] using this

end RT271

end Uni
