import RischTragerBronstein.Mixed.RadTow287
import RischTragerBronstein.Mixed.RadReal285

/-!
# Towers with radicals, for the function typed: more radicands (a287)

`Mixed/RadReal285.lean` (a285) proves the reading of a tower with radicals when every radical
has a prime degree and a radicand that is a squarefree polynomial over `ℚ` in one generator
added after the last radical. Here the condition on the radicals is the recursive check of
`Mixed/RadTow287.lean` (`nrC`): radicands in several generators, quotients, radicals after
radicals, radicands containing a square root, radicands that are not squarefree.

* `shOf`: the shape of a tower; `RadNZ z₀ ov d`: every radical of `d` passes `radC` over the
  tower below it (a prime degree and a radicand accepted by `nrC`, or the degree four and
  neither the radicand nor its opposite a square), the side conditions of the check (some
  expressions are not the zero function near `z₀`) holding;
* **`rd_tow287`**: at a good point the germs of the generators have a formal model
  (`HasFormalN`) — hence `HasFormal`, the hypothesis of the transfer theorem of a276;
* `radNZB t ds : Bool`: `RadNZ` at a rational point, the side conditions by rational
  intervals (`meIv`, outward rounding); **`tower_real287`**, `certPre287`, **`cert_real287`**:
  the statements of `tower_realR`, `certPreR`, `cert_realR` of a285 with this check.

As in a285 a radical is the principal root `z ↦ a(z) ^ (1/n)` of `Complex.cpow` and the point
check asks for a rational interval of the radicand with a positive lower end: near the point,
on the real axis, the radical is the positive real root of a positive radicand. Nothing is
claimed where a radicand is negative or zero.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Polynomial Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

noncomputable section

namespace GenAnti.R287

open CPoly Uni Uni.RM Uni.GE GenAnti.T285 GenAnti.R285 GenAnti.N287

variable {z₀ : ℂ} {ov : UE → Option ℂ}

/-- The shape of a tower. -/
def shOf : List (ℕ × RG) → Sh
  | [] => []
  | (k, .tg _) :: d => (k, none) :: shOf d
  | (k, .rad n a) :: d => (k, some (n, a)) :: shOf d

lemma inv_cons_none {K : Type} [Field K] [Differential K] [CharZero K] {gK : ℕ → K} {sh : Sh}
    {k : ℕ} (h : Inv (nrT (nrC sh) k) K gK) : Inv (nrC ((k, none) :: sh)) K gK :=
  fun q hq a nz hh ↦ h q hq a nz (by rw [nrC] at hh; exact hh)

lemma inv_cons_some {K : Type} [Field K] [Differential K] [CharZero K] {gK : ℕ → K} {sh : Sh}
    {k n : ℕ} {E : ME} (h : Inv (nrR (nrC sh) k n E) K gK) :
    Inv (nrC ((k, some (n, E)) :: sh)) K gK :=
  fun q hq a nz hh ↦ h q hq a nz (by rw [nrC] at hh; exact hh)

/-- **The radicals of the tower pass the recursive check** near `z₀`: a degree and a radicand
accepted by `radC` over the tower below (a prime degree, or the degree four), and the
expressions that the check asks to be
non-zero are not the zero function near `z₀` (nor are their denominators). -/
def RadNZ (z₀ : ℂ) (ov : UE → Option ℂ) : List (ℕ × RG) → Prop
  | [] => True
  | (_, .tg _) :: d => RadNZ z₀ ov d
  | (_, .rad n a) :: d => RadNZ z₀ ov d ∧ ∃ nz : List ME,
      radC (shOf d) n a = some nz ∧ ∀ c ∈ nz,
        (∀ D ∈ c.dens, ¬ fv ov (D.toUE (rdσ d)) =ᶠ[𝓝[≠] z₀] 0) ∧
          ¬ fv ov (c.toUE (rdσ d)) =ᶠ[𝓝[≠] z₀] 0

/-- **The germs of the generators have a formal model**, at a good point of a tower whose
radicals pass the recursive check; the field of the model satisfies the invariant `Inv`. -/
theorem rd_tow287 : ∀ (d : List (ℕ × RG)), RDGood z₀ ov d → RadNZ z₀ ov d →
    HasFormalN (rdClev d) (fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (rdσ d i)) (Inv (nrC (shOf d)))
  | [], _, _ => HasFormalN.base (xM z₀) xM_deriv inv_base
  | (k, .tg tg) :: d, h, hr => by
    have ih := rd_tow287 d h.1 hr
    have hσ := rdσ_good d h.1
    have e : (fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (rdσ ((k, RG.tg tg) :: d) i)) = fun i ↦
        if i = k then UE.val (xM z₀) (ρM z₀ ov) (tg.node (rdσ d))
        else UE.val (xM z₀) (ρM z₀ ov) (rdσ d i) := by
      funext i
      simp only [rdσ, RG.node]
      split_ifs <;> rfl
    rw [e]
    have hG : Good z₀ ov (tg.node (rdσ d)) := h.2.1
    have hden : ∀ D ∈ tg.densU (rdσ d), ¬ fv ov D =ᶠ[𝓝[≠] z₀] 0 := h.2.2.1
    have hR := real4_M _ hG
    change HasFormalN (tg.clev k (rdClev d)) _ (Inv (nrC ((k, none) :: shOf d)))
    have hN : ∀ (K : Type) [Field K] [Differential K] [CharZero K] [Differential (RatFunc K)]
        (gK : ℕ → K), Inv (nrC (shOf d)) K gK → Inv (nrC ((k, none) :: shOf d)) (RatFunc K)
          (fun i ↦ if i = k then (RatFunc.X : RatFunc K)
            else algebraMap K (RatFunc K) (gK i)) :=
      fun K _ _ _ _ gK hI ↦ inv_cons_none (inv_mono hI k)
    cases tg with
    | const q =>
      have h3 := (hR.2.2.1 (.cst q) (by simp [TG.node, UE.nodes])).1
      refine ih.const k _ ?_ hN
      change (ρM z₀ ov (.log (.cst q)))′ = 0
      rw [h3]
      change ((q : Mer z₀))′ / _ = 0
      rw [deriv_ratCast', zero_div]
    | exp a =>
      have h2 := (hR.2.1 (a.toUE (rdσ d)) (by simp [TG.node, UE.nodes])).1
      rw [val_toUE] at h2
      exact ih.exp k a _ (good_me hσ a fun D hD ↦ hden _ (List.mem_map_of_mem hD)) h2 hN
    | log a =>
      obtain ⟨h3, h3'⟩ := hR.2.2.1 (a.toUE (rdσ d)) (by simp [TG.node, UE.nodes])
      rw [val_toUE] at h3 h3'
      exact ih.log k a _ (good_me hσ a fun D hD ↦ hden _ (List.mem_map_of_mem hD)) h3' h3 hN
    | atan a =>
      obtain ⟨h4, h4'⟩ := hR.2.2.2.1 (a.toUE (rdσ d)) (by simp [TG.node, UE.nodes])
      rw [val_toUE] at h4 h4'
      exact ih.atan k a _ (good_me hσ a fun D hD ↦ hden _ (List.mem_map_of_mem hD)) h4' h4 hN
    | tan a =>
      have hI := hR.1 2 (.cst (-1)) (by simp [TG.node, tanE, uI, UE.nodes])
      have hE := (hR.2.1 (.mul uI (a.toUE (rdσ d))) (by simp [TG.node, tanE, uI, UE.nodes])).1
      have hgE : Good z₀ ov (.add (tanE (rdσ d) a) (.cst 1)) := ⟨hG.1.1, trivial⟩
      have h1 : UE.val (xM z₀) (ρM z₀ ov) (.add (tanE (rdσ d) a) (.cst 1)) ≠ 0 := by
        rw [val_M _ hgE]
        exact (mk_ne_zero_iff _ _).mpr
          (hden _ (List.mem_append_right _ (List.mem_singleton_self _)))
      simp only [UE.val, tanE, uI, val_toUE, Rat.cast_neg, Rat.cast_one] at hI hE h1
      have hv := tan_deriv _ _ _ hI hE h1
      refine ih.tan k a _
        (good_me hσ a fun D hD ↦ hden _ (List.mem_append_left _ (List.mem_map_of_mem hD))) ?_ hN
      simp only [TG.node, UE.val, tanE, uI, Rat.cast_neg, Rat.cast_one]
      exact hv
  | (k, .rad n a) :: d, h, hr => by
    obtain ⟨hr0, nz, hnz, hcs⟩ := hr
    have ih := rd_tow287 d h.1 hr0
    have hσ := rdσ_good d h.1
    have e : (fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (rdσ ((k, RG.rad n a) :: d) i)) = fun i ↦
        if i = k then UE.val (xM z₀) (ρM z₀ ov) (.root n (a.toUE (rdσ d)))
        else UE.val (xM z₀) (ρM z₀ ov) (rdσ d i) := by
      funext i
      simp only [rdσ, RG.node]
      split_ifs <;> rfl
    rw [e]
    have hG : Good z₀ ov (.root n (a.toUE (rdσ d))) := h.2.1
    have hden : ∀ D ∈ a.dens.map (ME.toUE (rdσ d)), ¬ fv ov D =ᶠ[𝓝[≠] z₀] 0 := h.2.2.1
    have hreg : AnalyticAt ℂ (fv ov (a.toUE (rdσ d))) z₀ ∧ fv ov (a.toUE (rdσ d)) z₀ ≠ 0 :=
      h.2.2.2
    have hR := real4_M _ hG
    have hy := hR.1 n (a.toUE (rdσ d)) (by simp [UE.nodes])
    rw [val_toUE] at hy
    have h0 : a.ev (fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (rdσ d i)) ≠ 0 := by
      rw [← val_toUE, val_M _ hG.1]
      exact (mk_ne_zero_iff _ _).mpr (not_eventually_zero_of_ne hreg.1.continuousAt hreg.2)
    change HasFormalN (cRad k n a (rdClev d)) _ (Inv (nrC ((k, some (n, a)) :: shOf d)))
    refine ih.rad k n a _ (good_me hσ a fun D hD ↦ hden _ (List.mem_map_of_mem hD)) hy h0
      (fun K _ _ _ gK S hgS hI ↦ radC_irr hI hnz fun c hc hc0 ↦ ?_)
      (fun K _ _ _ gK hI G _ hGe _ _ ↦ inv_cons_some (inv_rad hI k n a hGe))
    have hgS' : ∀ i, S.r (gK i) (mk (fv ov (rdσ d i)) (mer _ (hσ i))) := fun i ↦ by
      have := hgS i
      rwa [val_M _ (hσ i)] at this
    have hgood : c.Good fun i ↦ mk (fv ov (rdσ d i)) (mer _ (hσ i)) :=
      good_of_dens _ _ c fun D hD ↦ by
        rw [pv_toUE]
        exact (hcs c hc).1 D hD
    have hne : c.ev (fun i ↦ mk (fv ov (rdσ d i)) (mer _ (hσ i))) ≠ 0 :=
      (rep_ev _ _ c).ne_zero_iff.mpr (by
        rw [pv_toUE]
        exact (hcs c hc).2)
    have h1 := S.ev hgS' c hgood
    rw [hc0] at h1
    exact hne (S.fn h1 S.zero)

/-- **The checked candidate is an antiderivative of the function typed**, in a tower with
radicals that pass the recursive check (`RadNZ`): the statement of `GenAnti.towerAnti_real`. -/
theorem towerAnti_real287 (d : List (ℕ × RG)) (A : GAnti) (e : ME)
    (h : gCheck (rdClev d).O (rdClev d).atom A e = true) (hd : RDGood z₀ ov d)
    (hr : RadNZ z₀ ov d)
    (hden : ∀ D ∈ A.dens e, ¬ fv ov (D.toUE (rdσ d)) =ᶠ[𝓝[≠] z₀] 0) :
    (∀ᶠ z in 𝓝[≠] z₀, fv ov (e.toUE (rdσ d)) z = deriv (fv ov (A.v.toUE (rdσ d))) z +
        (A.logs.map fun cu ↦ fv ov (cu.1.toUE (rdσ d)) z *
          (deriv (fv ov (cu.2.toUE (rdσ d))) z / fv ov (cu.2.toUE (rdσ d)) z)).sum +
        (A.rs.map fun t ↦ fv ov (t.1.toUE (rdσ d)) z *
          (deriv (fv ov (t.2.2.2.toUE (rdσ d))) z *
            (aeval (fv ov (t.2.2.2.toUE (rdσ d)) z) (toPoly t.2.1) /
              aeval (fv ov (t.2.2.2.toUE (rdσ d)) z) (toPoly t.2.2.1)))).sum) ∧
      (∀ cu ∈ A.logs, deriv (fv ov (cu.1.toUE (rdσ d))) =ᶠ[𝓝[≠] z₀] 0) ∧
      ∀ t ∈ A.rs, deriv (fv ov (t.1.toUE (rdσ d))) =ᶠ[𝓝[≠] z₀] 0 := by
  have hσ := rdσ_good d hd
  have hT := (rd_tow287 d hd hr).hasFormal
  rw [val_atom hσ] at hT
  have hG : A.Good (fun i ↦ mk (fv ov (rdσ d i)) (mer _ (hσ i))) e :=
    gantiGood_of_dens _ _ A e fun D hD ↦ by
      rw [pv_toUE]
      exact hden D hD
  have key := (hT.spec A e h hG).pointwise
  simp only [pv_toUE] at key
  exact key

/-! ### The check of the radicals at a rational point -/

/-- **`RadNZ` at a rational point**: degrees and radicands accepted by `radC`, and for the
expressions that the check asks to be non-zero a rational interval at `t` that does not contain
`0` (an interval exists only if no denominator of the expression has `0` in its interval). -/
def radNZB (t : ℚ) : List (ℕ × EntR) → Bool
  | [] => true
  | (_, .rad _ n a) :: ds =>
    radNZB t ds &&
      match twIvR t ds, radC (shOf (dOfR ds)) n a with
      | some env, some nz => nz.all fun c ↦ nzIv (meIv (look t env) c)
      | _, _ => false
  | (_, _) :: ds => radNZB t ds

theorem radNZB_spec (t : ℚ) : ∀ ds : List (ℕ × EntR), radNZB t ds = true →
    RadNZ (t : ℂ) ovN (dOfR ds)
  | [], _ => trivial
  | (k, .cL c) :: ds, h => radNZB_spec t ds h
  | (k, .eT a) :: ds, h => radNZB_spec t ds h
  | (k, .uT tb pb qm) :: ds, h => radNZB_spec t ds h
  | (k, .gen src g) :: ds, h => radNZB_spec t ds h
  | (k, .rad src n a) :: ds, h => by
    simp only [radNZB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · next env nz henv hnz =>
      obtain ⟨-, hσ, -⟩ := tw_okR t ds env henv
      have hf : EnvOK (FnR ds) t (look t env) := fun i ↦ ⟨(hσ i).2.1, (hσ i).2.2⟩
      refine ⟨radNZB_spec t ds h1, nz, hnz, fun c hc ↦ ?_⟩
      have hc' := List.all_eq_true.mp h2 c hc
      rcases hm : meIv (look t env) c with _ | r
      · rw [hm] at hc'
        cases hc'
      obtain ⟨-, -, hd⟩ := meIv_spec hf c r hm
      have hv := nzIv_spec hf hc'
      refine ⟨fun D hD ↦ ?_, ?_⟩
      · rw [← pv_toUE]
        exact not_eventually_zero_of_ne (hd D hD).1.continuousAt (hd D hD).2
      · rw [← pv_toUE]
        exact not_eventually_zero_of_ne hv.1.continuousAt hv.2
    · cases h2

/-- **The antiderivative found in the tower, for the function typed.** If the tower is the
translation of pieces of the tree `p` (`towerOKR`), the integrand `e` of the tower is the
translation of `p` (`rd`), the rational point `t` passes `ptChkR`, the radicals pass the recursive
check at `t` (`radNZB`)
and `gCheck` accepts the candidate `A`, then:

* near `t`, the function of `p` (principal branches) is the function of `e`;
* on a punctured neighbourhood of `t`, the function of `p` is the derivative of the candidate
  `v + ∑ cᵢ log uᵢ + ∑ₖ mₖ ∑_{sₖ(a) = 0} rₖ(a)/sₖ′(a) log(Uₖ − a)` (written with `u′/u`), the
  `cᵢ`, `mₖ` having derivative zero there;
* the germ of the function of `p` at `t` has an elementary integral in the differential field
  of germs of meromorphic functions at `t`. -/
theorem tower_real287 {ds : List (ℕ × EntR)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h0 : towerOKR ds = true) (h1 : rd (ctxOfR ds) p e = true) (h2 : ptChkR ds e A t = true)
    (h4 : radNZB t ds = true)
    (h3 : gCheck (rdClev (dOfR ds)).O (rdClev (dOfR ds)).atom A e = true) :
    (∀ᶠ z in 𝓝 (t : ℂ), p.fn z = fv ovN (e.toUE (rdσ (dOfR ds))) z) ∧
      (∀ᶠ z in 𝓝[≠] (t : ℂ), p.fn z = deriv (fv ovN (A.v.toUE (rdσ (dOfR ds)))) z +
        (A.logs.map fun cu ↦ fv ovN (cu.1.toUE (rdσ (dOfR ds))) z *
          (deriv (fv ovN (cu.2.toUE (rdσ (dOfR ds)))) z /
            fv ovN (cu.2.toUE (rdσ (dOfR ds))) z)).sum +
        (A.rs.map fun u ↦ fv ovN (u.1.toUE (rdσ (dOfR ds))) z *
          (deriv (fv ovN (u.2.2.2.toUE (rdσ (dOfR ds)))) z *
            (aeval (fv ovN (u.2.2.2.toUE (rdσ (dOfR ds))) z) (toPoly u.2.1) /
              aeval (fv ovN (u.2.2.2.toUE (rdσ (dOfR ds))) z) (toPoly u.2.2.1)))).sum) ∧
      (∀ cu ∈ A.logs, deriv (fv ovN (cu.1.toUE (rdσ (dOfR ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      (∀ u ∈ A.rs, deriv (fv ovN (u.1.toUE (rdσ (dOfR ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      ∃ hm : MeromorphicAt p.fn (t : ℂ), HasElementaryIntegral (mk p.fn hm) := by
  unfold ptChkR at h2
  split at h2
  · cases h2
  next env henv =>
  obtain ⟨hd, hσ, hreg⟩ := tw_okR t ds env henv
  have hf : EnvOK (FnR ds) t (look t env) := fun i ↦ ⟨(hσ i).2.1, (hσ i).2.2⟩
  have hD : ∀ D ∈ A.dens e, AnalyticAt ℂ (D.pv (FnR ds)) (t : ℂ) ∧ D.pv (FnR ds) (t : ℂ) ≠ 0 :=
    fun D hD' ↦ nzIv_spec hf (List.all_eq_true.mp h2 D hD')
  have hden : ∀ D ∈ A.dens e, ¬ fv ovN (D.toUE (rdσ (dOfR ds))) =ᶠ[𝓝[≠] (t : ℂ)] 0 := by
    intro D hD'
    rw [← pv_toUE]
    exact not_eventually_zero_of_ne (hD D hD').1.continuousAt (hD D hD').2
  have key := towerAnti_real287 (dOfR ds) A e h3 hd (radNZB_spec t ds h4) hden
  have hsub : ∀ D ∈ e.dens, D ∈ A.dens e := fun D hD' ↦ by
    simp only [GAnti.dens, List.mem_append]
    exact Or.inl (Or.inl (Or.inl hD'))
  have hde : ∀ᶠ z in 𝓝 (t : ℂ), ∀ D ∈ e.dens, D.pv (FnR ds) z ≠ 0 :=
    ev_forall_mem _ fun D hD' ↦
      (hD D (hsub D hD')).1.continuousAt.eventually_ne (hD D (hsub D hD')).2
  have hread : ∀ᶠ z in 𝓝 (t : ℂ), p.fn z = fv ovN (e.toUE (rdσ (dOfR ds))) z := by
    filter_upwards [hreg, hde] with z hz1 hz2
    rw [rd_spec (atoms_okR ds h0 z hz1) p e h1 hz2, pvFnR]
  have hread' : p.fn =ᶠ[𝓝[≠] (t : ℂ)] fv ovN (e.toUE (rdσ (dOfR ds))) :=
    hread.filter_mono nhdsWithin_le_nhds
  refine ⟨hread, ?_, key.2.1, key.2.2, ?_⟩
  · filter_upwards [hread', key.1] with z z1 z2
    rw [z1]
    exact z2
  · have hσg := rdσ_good (dOfR ds) hd
    have hT := (rd_tow287 (dOfR ds) hd (radNZB_spec t ds h4)).hasFormal
    rw [val_atom hσg] at hT
    have hG : A.Good (fun i ↦ mk (fv ovN (rdσ (dOfR ds) i)) (mer _ (hσg i))) e :=
      gantiGood_of_dens _ _ A e fun D hD' ↦ by
        rw [pv_toUE]
        exact hden D hD'
    have hel := (hT.spec A e h3 hG).elementary
    obtain ⟨hme, hev⟩ := rep_ev (fun i ↦ fv ovN (rdσ (dOfR ds) i)) (fun i ↦ mer _ (hσg i)) e
    rw [pv_toUE] at hme
    have hmp : MeromorphicAt p.fn (t : ℂ) := hme.congr hread'.symm
    refine ⟨hmp, ?_⟩
    have heq : mk p.fn hmp = e.ev fun i ↦ mk (fv ovN (rdσ (dOfR ds) i)) (mer _ (hσg i)) := by
      rw [hev, mk_eq_mk]
      rw [pv_toUE]
      exact hread'
    rw [heq]
    exact hel

/-! ### The search for a point -/

/-- The points tried: those of `certPts`, then points further out (a radicand such as
`log x − 2` is positive only beyond `e²`). -/
def certPts287 : List ℚ :=
  certPts ++ [8, 16, 6, 10, 32, 1 / 32, -4, -5, -8, -16]

/-- **The checks that do not run `gCheck`**: the tower and the integrand are translations of
the tree (`towerOKR`, `rd`), and one of the points of `certPts287` passes `ptChkR` and
`radNZB`; the point. -/
def certPre287 (ds : List (ℕ × EntR)) (p : PX) (e : ME) (A : GAnti) : Option ℚ :=
  if towerOKR ds && rd (ctxOfR ds) p e then
    certPts287.find? fun t ↦ ptChkR ds e A t && radNZB t ds
  else none

lemma certPre287_spec {ds : List (ℕ × EntR)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h : certPre287 ds p e A = some t) :
    towerOKR ds = true ∧ rd (ctxOfR ds) p e = true ∧ ptChkR ds e A t = true ∧
      radNZB t ds = true := by
  unfold certPre287 at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true] at hc
  have := List.find?_some h
  simp only [Bool.and_eq_true] at this
  exact ⟨hc.1, hc.2, this.1, this.2⟩

/-- `tower_real287` from the value of `certPre287` and of `gCheck` in the description
`rdClev (dOfR ds)`: the two values the command-line tool computes. -/
theorem cert_real287 {ds : List (ℕ × EntR)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h : certPre287 ds p e A = some t)
    (h3 : gCheck (rdClev (dOfR ds)).O (rdClev (dOfR ds)).atom A e = true) :
    (∀ᶠ z in 𝓝 (t : ℂ), p.fn z = fv ovN (e.toUE (rdσ (dOfR ds))) z) ∧
      (∀ᶠ z in 𝓝[≠] (t : ℂ), p.fn z = deriv (fv ovN (A.v.toUE (rdσ (dOfR ds)))) z +
        (A.logs.map fun cu ↦ fv ovN (cu.1.toUE (rdσ (dOfR ds))) z *
          (deriv (fv ovN (cu.2.toUE (rdσ (dOfR ds)))) z /
            fv ovN (cu.2.toUE (rdσ (dOfR ds))) z)).sum +
        (A.rs.map fun u ↦ fv ovN (u.1.toUE (rdσ (dOfR ds))) z *
          (deriv (fv ovN (u.2.2.2.toUE (rdσ (dOfR ds)))) z *
            (aeval (fv ovN (u.2.2.2.toUE (rdσ (dOfR ds))) z) (toPoly u.2.1) /
              aeval (fv ovN (u.2.2.2.toUE (rdσ (dOfR ds))) z) (toPoly u.2.2.1)))).sum) ∧
      (∀ cu ∈ A.logs, deriv (fv ovN (cu.1.toUE (rdσ (dOfR ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      (∀ u ∈ A.rs, deriv (fv ovN (u.1.toUE (rdσ (dOfR ds)))) =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
      ∃ hm : MeromorphicAt p.fn (t : ℂ), HasElementaryIntegral (mk p.fn hm) :=
  tower_real287 (certPre287_spec h).1 (certPre287_spec h).2.1 (certPre287_spec h).2.2.1
    (certPre287_spec h).2.2.2 h3

end GenAnti.R287
