import RischTragerBronstein.Mixed.RadHom285
import RischTragerBronstein.Mixed.TowerReal285

/-!
# Towers with radicals, for the function typed (a285)

`Mixed/TowerReal285.lean` for towers that contain radicals. `Mixed/RadHom285.lean` extends the
transfer theorem of a276 to a radical of prime degree whose radicand is a squarefree polynomial
of positive degree in one fresh atom; here that theorem is applied to the functions.

* `RG`: a generator of a276 (`TG`) or a radical `a^(1/n)` (the node `UE.root n`, the principal
  branch `z ↦ z ^ (1/n)` of `Complex.cpow`); `rdClev`, `rdσ`, `RDGood`: as `tdClev`, `tdσ`,
  `TDGood`, with for a radical the radicand analytic and non-zero at the point;
* `radsOK d : Bool`: every radical of the tower has a prime degree and a radicand that is a
  squarefree polynomial of positive degree (`radOK`) in an atom added after the radical before
  it (`freshB`);
* **`rd_tow`**: at a good point the germs of the generators have a formal model
  (`HasFormalR`); **`towerAnti_realR`**: the statement of `towerAnti_real` for such towers;
* `EntR`, `towerOKR`, `ptChkR`, **`tower_realR`**, `certPreR`, **`cert_realR`**: the statements of
  `Mixed/TowerReal285.lean`. A radical generator stands for a subtree `root n a` of the input;
  the point check asks for a rational interval of the radicand with a positive lower end
  (`meIv`, outward rounding), so the function is the principal `n`-th root of a function that
  is real and positive at the point: on the real axis near the point it is the real positive
  root. Nothing is claimed where the radicand is negative or zero.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Polynomial Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

noncomputable section

namespace GenAnti.R285

open CPoly Uni Uni.RM Uni.GE GenAnti.T285

variable {z₀ : ℂ} {ov : UE → Option ℂ}

/-! ### Towers with radicals, as functions -/

/-- A generator: one of a276, or a radical `a^(1/n)`. -/
inductive RG where
  | tg (g : TG)
  | rad (n : ℕ) (a : ME)
  deriving Inhabited

/-- The expression of a generator. -/
def RG.node (σ : ℕ → UE) : RG → UE
  | .tg g => g.node σ
  | .rad n a => .root n (a.toUE σ)

/-- The denominators of a generator. -/
def RG.densU (σ : ℕ → UE) : RG → List UE
  | .tg g => g.densU σ
  | .rad _ a => a.dens.map (ME.toUE σ)

/-- One generator more, in the description. -/
def RG.clev (k : ℕ) : RG → CLev → CLev
  | .tg g, c => g.clev k c
  | .rad n a, c => cRad k n a c

/-- The description of a tower (head of the list = the last generator added). -/
def rdClev : List (ℕ × RG) → CLev
  | [] => cBase
  | kg :: d => kg.2.clev kg.1 (rdClev d)

/-- The expressions of the atoms of a tower. -/
def rdσ : List (ℕ × RG) → ℕ → UE
  | [] => fun _ ↦ .x
  | kg :: d => fun i ↦ if i = kg.1 then kg.2.node (rdσ d) else rdσ d i

/-- The radicand of a radical is analytic and non-zero at the point. -/
def RG.reg (z₀ : ℂ) (ov : UE → Option ℂ) (σ : ℕ → UE) : RG → Prop
  | .tg _ => True
  | .rad _ a => AnalyticAt ℂ (fv ov (a.toUE σ)) z₀ ∧ fv ov (a.toUE σ) z₀ ≠ 0

/-- **`z₀` is a good point of the tower.** -/
def RDGood (z₀ : ℂ) (ov : UE → Option ℂ) : List (ℕ × RG) → Prop
  | [] => True
  | kg :: d => RDGood z₀ ov d ∧ Good z₀ ov (kg.2.node (rdσ d)) ∧
      (∀ D ∈ kg.2.densU (rdσ d), ¬ fv ov D =ᶠ[𝓝[≠] z₀] 0) ∧ kg.2.reg z₀ ov (rdσ d)

lemma rdσ_good : ∀ (d : List (ℕ × RG)), RDGood z₀ ov d → ∀ i, Good z₀ ov (rdσ d i)
  | [], _, _ => trivial
  | kg :: d, h, i => by
    change Good z₀ ov (if i = kg.1 then kg.2.node (rdσ d) else rdσ d i)
    split_ifs
    · exact h.2.1
    · exact rdσ_good d h.1 i

/-- **The fresh atoms** of a tower: all of them until a radical is added, then those added
after the last radical. -/
def freshSet : List (ℕ × RG) → Set ℕ
  | [] => Set.univ
  | (k, .tg _) :: d => insert k (freshSet d)
  | (_, .rad _ _) :: _ => ∅

/-- The test of `freshSet`. -/
def freshB : List (ℕ × RG) → ℕ → Bool
  | [], _ => true
  | (k, .tg _) :: d, j => decide (j = k) || freshB d j
  | (_, .rad _ _) :: _, _ => false

lemma freshB_spec : ∀ (d : List (ℕ × RG)) (j : ℕ), freshB d j = true → j ∈ freshSet d
  | [], _, _ => Set.mem_univ _
  | (k, .tg _) :: d, j, h => by
    simp only [freshB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Set.mem_insert_iff.mpr (Or.inl h)
    · exact Set.mem_insert_iff.mpr (Or.inr (freshB_spec d j h))
  | (_, .rad _ _) :: _, _, h => by simp [freshB] at h

/-- The first atom of an expression. -/
def atom1 : ME → Option ℕ
  | .atom i => some i
  | .cst _ => none
  | .add a b => (atom1 a).orElse fun _ ↦ atom1 b
  | .mul a b => (atom1 a).orElse fun _ ↦ atom1 b
  | .neg a => atom1 a
  | .inv a => atom1 a

/-- **The check of one radical** over the tower `d`: a prime degree, a radicand that is a
squarefree polynomial of positive degree in one atom (`radOK`), that atom fresh. -/
def radChk (d : List (ℕ × RG)) (n : ℕ) (a : ME) : Bool :=
  decide n.Prime &&
    match atom1 a with
    | some j => radOK j a && freshB d j
    | none => false

/-- **The check of the radicals of a tower.** -/
def radsOK : List (ℕ × RG) → Bool
  | [] => true
  | (_, .tg _) :: d => radsOK d
  | (_, .rad n a) :: d => radsOK d && radChk d n a

/-- **The germs of the generators have a formal model** (`HasFormalR`), at a good point of a
tower whose radicals pass `radsOK`. -/
theorem rd_tow : ∀ (d : List (ℕ × RG)), RDGood z₀ ov d → radsOK d = true →
    HasFormalR (rdClev d) (fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (rdσ d i)) (freshSet d)
  | [], _, _ => HasFormalR.base (xM z₀) xM_deriv
  | (k, .tg tg) :: d, h, hr => by
    have ih := rd_tow d h.1 hr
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
    change HasFormalR (tg.clev k (rdClev d)) _ (insert k (freshSet d))
    cases tg with
    | const q =>
      have h3 := (hR.2.2.1 (.cst q) (by simp [TG.node, UE.nodes])).1
      refine ih.const k _ ?_
      change (ρM z₀ ov (.log (.cst q)))′ = 0
      rw [h3]
      change ((q : Mer z₀))′ / _ = 0
      rw [deriv_ratCast', zero_div]
    | exp a =>
      have h2 := (hR.2.1 (a.toUE (rdσ d)) (by simp [TG.node, UE.nodes])).1
      rw [val_toUE] at h2
      exact ih.exp k a _ (good_me hσ a fun D hD ↦ hden _ (List.mem_map_of_mem hD)) h2
    | log a =>
      obtain ⟨h3, h3'⟩ := hR.2.2.1 (a.toUE (rdσ d)) (by simp [TG.node, UE.nodes])
      rw [val_toUE] at h3 h3'
      exact ih.log k a _ (good_me hσ a fun D hD ↦ hden _ (List.mem_map_of_mem hD)) h3' h3
    | atan a =>
      obtain ⟨h4, h4'⟩ := hR.2.2.2.1 (a.toUE (rdσ d)) (by simp [TG.node, UE.nodes])
      rw [val_toUE] at h4 h4'
      exact ih.atan k a _ (good_me hσ a fun D hD ↦ hden _ (List.mem_map_of_mem hD)) h4' h4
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
        (good_me hσ a fun D hD ↦ hden _ (List.mem_append_left _ (List.mem_map_of_mem hD))) ?_
      simp only [TG.node, UE.val, tanE, uI, Rat.cast_neg, Rat.cast_one]
      exact hv
  | (k, .rad n a) :: d, h, hr => by
    simp only [radsOK, radChk, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨hr0, hp, hr1⟩ := hr
    have ih := rd_tow d h.1 hr0
    have hσ := rdσ_good d h.1
    have e : (fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (rdσ ((k, RG.rad n a) :: d) i)) = fun i ↦
        if i = k then UE.val (xM z₀) (ρM z₀ ov) (.root n (a.toUE (rdσ d)))
        else UE.val (xM z₀) (ρM z₀ ov) (rdσ d i) := by
      funext i
      simp only [rdσ, RG.node]
      split_ifs <;> rfl
    rw [e]
    have hG : Good z₀ ov (.root n (a.toUE (rdσ d))) := h.2.1
    have hreg : AnalyticAt ℂ (fv ov (a.toUE (rdσ d))) z₀ ∧ fv ov (a.toUE (rdσ d)) z₀ ≠ 0 :=
      h.2.2.2
    have hR := real4_M _ hG
    have hy := hR.1 n (a.toUE (rdσ d)) (by simp [UE.nodes])
    rw [val_toUE] at hy
    have h0 : a.ev (fun i ↦ UE.val (xM z₀) (ρM z₀ ov) (rdσ d i)) ≠ 0 := by
      rw [← val_toUE, val_M _ hG.1]
      exact (mk_ne_zero_iff _ _).mpr (not_eventually_zero_of_ne hreg.1.continuousAt hreg.2)
    change HasFormalR (cRad k n a (rdClev d)) _ ∅
    split at hr1
    · next j hj =>
      simp only [Bool.and_eq_true] at hr1
      exact ih.radPoly k n hp a _ hy h0 j (freshB_spec d j hr1.2) hr1.1
    · cases hr1

/-- **The checked candidate is an antiderivative of the function typed**, in a tower with
radicals that pass `radsOK`: the statement of `GenAnti.towerAnti_real`. -/
theorem towerAnti_realR (d : List (ℕ × RG)) (A : GAnti) (e : ME)
    (h : gCheck (rdClev d).O (rdClev d).atom A e = true) (hd : RDGood z₀ ov d)
    (hr : radsOK d = true)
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
  have hT := rd_tow d hd hr
  rw [val_atom hσ] at hT
  have hG : A.Good (fun i ↦ mk (fv ov (rdσ d i)) (mer _ (hσ i))) e :=
    gantiGood_of_dens _ _ A e fun D hD ↦ by
      rw [pv_toUE]
      exact hden D hD
  have key := (hT.spec A e h hG).pointwise
  simp only [pv_toUE] at key
  exact key

/-! ### The check of a generator at a rational point -/

/-- The interval of the node of a generator; for a radical the radicand must have an interval
with a positive lower end. -/
def rgIv (env : ℕ → ℚ × ℚ) : RG → Option (ℚ × ℚ)
  | .tg g => entIv env g
  | .rad n a =>
    match meIv env a with
    | some lh => if 0 < lh.1 ∧ n ≠ 0 then rootIv n lh.1 lh.2 else none
    | none => none

/-- The conditions on a point `z` under which the reading of a generator holds there. -/
def rgReg (f : ℕ → ℂ → ℂ) : RG → ℂ → Prop
  | .tg g, z => tgReg f g z
  | .rad _ a, z => ∀ D ∈ a.dens, D.pv f z ≠ 0

theorem node_okR {t : ℚ} {σ : ℕ → UE} {env : ℕ → ℚ × ℚ} (hσ : SigOK t σ env) :
    ∀ (g : RG) (r : ℚ × ℚ), rgIv env g = some r →
      Good (t : ℂ) ovN (g.node σ) ∧ AnalyticAt ℂ (fv ovN (g.node σ)) (t : ℂ) ∧
        IvOK (fv ovN (g.node σ)) t (some r) ∧
        (∀ D ∈ g.densU σ, ¬ fv ovN D =ᶠ[𝓝[≠] (t : ℂ)] 0) ∧
        (∀ᶠ z in 𝓝 (t : ℂ), rgReg (fun i ↦ fv ovN (σ i)) g z) ∧ g.reg (t : ℂ) ovN σ
  | .tg g, r, h => by
    obtain ⟨g1, a1, i1, dn, ev⟩ := node_ok hσ g r h
    exact ⟨g1, a1, i1, dn, ev, trivial⟩
  | .rad n a, r, h => by
    simp only [rgIv] at h
    split at h
    · next lh ha =>
      obtain ⟨lo, hi⟩ := lh
      simp only at h
      split_ifs at h with hc
      obtain ⟨hlo, hn⟩ := hc
      obtain ⟨g1, a1, ⟨v, hv, h1, h2⟩, dn, ev⟩ := arg_ok hσ a (lo, hi) ha
      have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
      have hv0 : 0 < v := hlo'.trans_le h1
      have hs : fv ovN (a.toUE σ) (t : ℂ) ∈ Complex.slitPlane := by
        rw [hv]
        exact slit_of_real hv0
      obtain ⟨r1, r2⟩ := r
      obtain ⟨b1, b2⟩ := rootIv_spec hn h ⟨h1, h2⟩ hv0.le
      have hfun : fv ovN (.root n (a.toUE σ)) = fun z ↦ fv ovN (a.toUE σ) z ^ ((n : ℂ)⁻¹) := rfl
      refine ⟨⟨g1, hn, Or.inl ⟨a1, hs⟩⟩, ?_, ⟨v ^ ((n : ℝ)⁻¹), ?_, b1, b2⟩, dn, ev, a1, ?_⟩
      · change AnalyticAt ℂ (fv ovN (.root n (a.toUE σ))) (t : ℂ)
        rw [hfun]
        exact a1.cpow analyticAt_const hs
      · change fv ovN (.root n (a.toUE σ)) (t : ℂ) = _
        simp only [fv]
        rw [hv, Complex.ofReal_cpow hv0.le]
        push_cast
        rfl
      · rw [hv]
        exact_mod_cast hv0.ne'
    · cases h

/-! ### A tower with the pieces of the input its generators stand for -/

/-- A generator with the piece of the input it stands for; `rad src n a`: the subtree
`src = root n a₀` with the translation `a` of its radicand. -/
inductive EntR where
  | cL (c : ℚ)
  | eT (a : ME)
  | uT (tb : PX) (pb : CPoly ℚ) (qm : ME)
  | gen (src : PX) (g : TG)
  | rad (src : PX) (n : ℕ) (a : ME)
  deriving Inhabited

/-- The generator. -/
def EntR.rg : EntR → RG
  | .cL c => .tg (.const c)
  | .eT a => .tg (.exp a)
  | .uT _ _ qm => .tg (.tan qm)
  | .gen _ g => .tg g
  | .rad _ n a => .rad n a

/-- The tower of a276 (head = the last generator added). -/
def dOfR (ds : List (ℕ × EntR)) : List (ℕ × RG) := ds.map fun ke ↦ (ke.1, ke.2.rg)

/-- The functions of the atoms. -/
def FnR (ds : List (ℕ × EntR)) : ℕ → ℂ → ℂ := fun i ↦ fv ovN (rdσ (dOfR ds) i)

/-- The table of a tower. -/
def ctxOfR : List (ℕ × EntR) → Ctx
  | [] => ⟨none, none, none, []⟩
  | (k, e) :: ds =>
    match e with
    | .cL c => ⟨some (k, c), (ctxOfR ds).eT, (ctxOfR ds).uT, (ctxOfR ds).tab⟩
    | .eT _ => ⟨(ctxOfR ds).cL, some k, (ctxOfR ds).uT, (ctxOfR ds).tab⟩
    | .uT _ pb _ => ⟨(ctxOfR ds).cL, (ctxOfR ds).eT, some (k, pb), (ctxOfR ds).tab⟩
    | .gen src _ => ⟨(ctxOfR ds).cL, (ctxOfR ds).eT, (ctxOfR ds).uT, (ctxOfR ds).tab ++ [(src, k)]⟩
    | .rad src _ _ =>
      ⟨(ctxOfR ds).cL, (ctxOfR ds).eT, (ctxOfR ds).uT, (ctxOfR ds).tab ++ [(src, k)]⟩

/-- The index of the last generator. -/
def topKR : List (ℕ × EntR) → ℕ
  | [] => 0
  | ke :: _ => ke.1

/-- The check of one generator against the table of the generators before it. -/
def entOKR (C : Ctx) : EntR → Bool
  | .cL _ => C.eT.isNone
  | .eT a =>
    match C.cL with
    | none => decide (a = .atom 0)
    | some kc => decide (a = .mul (.atom kc.1) (.atom 0))
  | .uT tb pb qm => decide (polyOf tb = some pb) && rd C tb qm
  | .gen src g =>
    match srcArg src g with
    | some ag => rd C ag.1 ag.2
    | none => false
  | .rad src n a =>
    match src with
    | .root m a0 => decide (m = n) && rd C a0 a
    | _ => false

/-- **The check of a tower**: increasing indices, every generator the translation of its piece
of the input. -/
def towerOKR : List (ℕ × EntR) → Bool
  | [] => true
  | (k, e) :: ds => towerOKR ds && decide (topKR ds < k) && entOKR (ctxOfR ds) e

/-- **The regular points** of a tower. -/
def RegR : List (ℕ × EntR) → ℂ → Prop
  | [], _ => True
  | (_, e) :: ds, z => RegR ds z ∧ rgReg (FnR ds) e.rg z

/-- The atoms of a table are below `k`. -/
def Below (C : Ctx) (k : ℕ) : Prop :=
  (∀ kc, C.cL = some kc → kc.1 < k) ∧ (∀ kT, C.eT = some kT → kT < k) ∧
    (∀ kp, C.uT = some kp → kp.1 < k) ∧ ∀ e ∈ C.tab, e.2 < k

lemma Below.mono {C : Ctx} {k k' : ℕ} (h : Below C k) (hk : k ≤ k') : Below C k' :=
  ⟨fun kc hc ↦ (h.1 kc hc).trans_le hk, fun kT hT ↦ (h.2.1 kT hT).trans_le hk,
    fun kp hp ↦ (h.2.2.1 kp hp).trans_le hk, fun e he ↦ (h.2.2.2 e he).trans_le hk⟩

lemma ctx_belowR : ∀ ds : List (ℕ × EntR), towerOKR ds = true → Below (ctxOfR ds) (topKR ds + 1)
  | [], _ => ⟨(fun kc h ↦ by cases h), (fun kT h ↦ by cases h), (fun kp h ↦ by cases h),
      fun e he ↦ by simp [ctxOfR] at he⟩
  | (k, e) :: ds, h => by
    simp only [towerOKR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, hk⟩, -⟩ := h
    have ih := (ctx_belowR ds h1).mono (show topKR ds + 1 ≤ k + 1 by omega)
    cases e with
    | cL c =>
      refine ⟨fun kc hc ↦ ?_, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      simp only [ctxOfR, Option.some.injEq] at hc
      subst hc
      simp [topKR]
    | eT a =>
      refine ⟨ih.1, fun kT hT ↦ ?_, ih.2.2.1, ih.2.2.2⟩
      simp only [ctxOfR, Option.some.injEq] at hT
      subst hT
      simp [topKR]
    | uT tb pb qm =>
      refine ⟨ih.1, ih.2.1, fun kp hp ↦ ?_, ih.2.2.2⟩
      simp only [ctxOfR, Option.some.injEq] at hp
      subst hp
      simp [topKR]
    | gen src g =>
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun e he ↦ ?_⟩
      simp only [ctxOfR, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ih.2.2.2 e he
      · simp [topKR]
    | rad src n a =>
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun e he ↦ ?_⟩
      simp only [ctxOfR, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ih.2.2.2 e he
      · simp [topKR]

lemma FnR_cons (k : ℕ) (e : EntR) (ds : List (ℕ × EntR)) (i : ℕ) (z : ℂ) :
    FnR ((k, e) :: ds) i z =
      if i = k then fv ovN (e.rg.node (rdσ (dOfR ds))) z else FnR ds i z := by
  simp only [FnR, dOfR, List.map_cons, rdσ]
  split_ifs <;> rfl

lemma atoms_mono {C : Ctx} {f f' : ℕ → ℂ → ℂ} {z : ℂ} {k : ℕ} (h : AtomsOK C f z)
    (hb : Below C k) (hk : 0 < k) (hm : ∀ i, i < k → f' i z = f i z) : AtomsOK C f' z :=
  ⟨by rw [hm 0 hk]; exact h.hx,
    fun kc hc ↦ by rw [hm _ (hb.1 kc hc)]; exact h.hL kc hc,
    fun kT hT ↦ by rw [hm _ (hb.2.1 kT hT)]; exact h.hT kT hT,
    fun kp hp ↦ by rw [hm _ (hb.2.2.1 kp hp)]; exact h.hU kp hp,
    fun e he ↦ by rw [hm _ (hb.2.2.2 e he)]; exact h.hTab e he⟩

lemma pvFnR (ds : List (ℕ × EntR)) (a : ME) (z : ℂ) :
    fv ovN (a.toUE (rdσ (dOfR ds))) z = a.pv (FnR ds) z := by
  have := pv_toUE (ov := ovN) (rdσ (dOfR ds)) a
  exact (congrFun this z).symm

/-- **At a regular point the functions of the generators have the values of the table.** -/
theorem atoms_okR : ∀ ds : List (ℕ × EntR), towerOKR ds = true → ∀ z : ℂ, RegR ds z →
    AtomsOK (ctxOfR ds) (FnR ds) z
  | [], _, z, _ => ⟨rfl, (fun kc h ↦ by cases h), (fun kT h ↦ by cases h), (fun kp h ↦ by cases h),
      fun e he ↦ by simp [ctxOfR] at he⟩
  | (k, e) :: ds, h, z, hr => by
    simp only [towerOKR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, hk⟩, he⟩ := h
    have ih := atoms_okR ds h1 z hr.1
    have hb := (ctx_belowR ds h1).mono (show topKR ds + 1 ≤ k by omega)
    have hk0 : 0 < k := by omega
    have hmono : ∀ i, i < k → FnR ((k, e) :: ds) i z = FnR ds i z := fun i hi ↦ by
      rw [FnR_cons, ite_eq_right (ne_of_lt hi)]
    have ih' := atoms_mono ih hb hk0 hmono
    have hself : FnR ((k, e) :: ds) k z = fv ovN (e.rg.node (rdσ (dOfR ds))) z := by
      rw [FnR_cons, ite_eq_left rfl]
    have hreg := hr.2
    cases e with
    | cL c =>
      simp only [entOKR, Option.isNone_iff_eq_none] at he
      refine ⟨ih'.hx, fun kc hc ↦ ?_, fun kT hT ↦ ?_, ih'.hU, ih'.hTab⟩
      · simp only [ctxOfR, Option.some.injEq] at hc
        subst hc
        change FnR ((k, EntR.cL c) :: ds) k z = _
        rw [hself]
        simp [EntR.rg, RG.node, TG.node, fv]
      · simp only [ctxOfR] at hT
        rw [he] at hT
        cases hT
    | eT a =>
      refine ⟨ih'.hx, ih'.hL, fun kT hT ↦ ?_, ih'.hU, ih'.hTab⟩
      simp only [ctxOfR, Option.some.injEq] at hT
      subst hT
      rw [hself]
      change Complex.exp (fv ovN (a.toUE (rdσ (dOfR ds))) z) = Complex.exp (Ctx.lam _ * z)
      rw [pvFnR]
      simp only [entOKR] at he
      simp only [Ctx.lam, ctxOfR]
      split at he
      · next hL =>
        simp only [decide_eq_true_eq] at he
        subst he
        rw [hL]
        change Complex.exp (FnR ds 0 z) = _
        rw [ih.hx, one_mul]
      · next kc hL =>
        simp only [decide_eq_true_eq] at he
        subst he
        rw [hL]
        change Complex.exp (FnR ds kc.1 z * FnR ds 0 z) = _
        rw [ih.hx, ih.hL kc hL]
    | uT tb pb qm =>
      simp only [entOKR, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨hpb, hrd⟩ := he
      obtain ⟨hden, hcos⟩ := hreg
      refine ⟨ih'.hx, ih'.hL, ih'.hT, fun kp hp ↦ ?_, ih'.hTab⟩
      simp only [ctxOfR, Option.some.injEq] at hp
      subst hp
      refine ⟨qm.pv (FnR ds) z / 2, hcos, ?_, ?_⟩
      · change FnR ((k, EntR.uT tb pb qm) :: ds) k z = _
        rw [hself]
        change fv ovN ((TG.tan qm).node (rdσ (dOfR ds))) z = _
        rw [fv_tan, pvFnR]
        have e2 : qm.pv (FnR ds) z = 2 * (qm.pv (FnR ds) z / 2) := by ring
        rw [e2]
        have := (tan_form hcos).1
        rw [show 2 * (qm.pv (FnR ds) z / 2) / 2 = qm.pv (FnR ds) z / 2 by ring]
        exact this
      · change aeval z (toPoly pb) = 2 * (qm.pv (FnR ds) z / 2)
        rw [← polyOf_spec tb pb hpb z, rd_spec ih tb qm hrd hden]
        ring
    | gen src g =>
      simp only [entOKR] at he
      split at he
      · next ag hag =>
        refine ⟨ih'.hx, ih'.hL, ih'.hT, ih'.hU, fun e' he' ↦ ?_⟩
        simp only [ctxOfR, List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact ih'.hTab e' he'
        · change FnR ((k, EntR.gen src g) :: ds) k z = src.fn z
          rw [hself]
          rcases srcArg_some hag with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩
          · simp only [EntR.rg] at hreg ⊢
            rw [hg] at hreg ⊢
            change Complex.exp (fv ovN (ag.2.toUE (rdσ (dOfR ds))) z) = Complex.exp (ag.1.fn z)
            rw [pvFnR, rd_spec ih ag.1 ag.2 he hreg]
          · simp only [EntR.rg] at hreg ⊢
            rw [hg] at hreg ⊢
            change Complex.log (fv ovN (ag.2.toUE (rdσ (dOfR ds))) z) = Complex.log (ag.1.fn z)
            rw [pvFnR, rd_spec ih ag.1 ag.2 he hreg]
          · simp only [EntR.rg] at hreg ⊢
            rw [hg] at hreg ⊢
            change Complex.arctan (fv ovN (ag.2.toUE (rdσ (dOfR ds))) z) =
              Complex.arctan (ag.1.fn z)
            rw [pvFnR, rd_spec ih ag.1 ag.2 he hreg]
      · cases he
    | rad src n a =>
      simp only [entOKR] at he
      split at he
      · next m a0 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        obtain ⟨rfl, hrd⟩ := he
        refine ⟨ih'.hx, ih'.hL, ih'.hT, ih'.hU, fun e' he' ↦ ?_⟩
        simp only [ctxOfR, List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact ih'.hTab e' he'
        · change FnR ((k, EntR.rad (.root m a0) m a) :: ds) k z = (PX.root m a0).fn z
          rw [hself]
          change fv ovN (a.toUE (rdσ (dOfR ds))) z ^ ((m : ℂ)⁻¹) = a0.fn z ^ ((m : ℂ)⁻¹)
          rw [pvFnR, rd_spec ih a0 a hrd hreg]
      · cases he

/-! ### The check of a rational point -/

/-- The intervals of the generators at `t`; `none` when a generator is not shown good there. -/
def twIvR (t : ℚ) : List (ℕ × EntR) → Option (List (ℕ × ℚ × ℚ))
  | [] => some []
  | (k, e) :: ds =>
    match twIvR t ds with
    | none => none
    | some env =>
      match rgIv (look t env) e.rg with
      | none => none
      | some r => some ((k, r) :: env)

theorem tw_okR (t : ℚ) : ∀ (ds : List (ℕ × EntR)) (env : List (ℕ × ℚ × ℚ)),
    twIvR t ds = some env →
      RDGood (t : ℂ) ovN (dOfR ds) ∧ SigOK t (rdσ (dOfR ds)) (look t env) ∧
        ∀ᶠ z in 𝓝 (t : ℂ), RegR ds z
  | [], env, h => by
    simp only [twIvR, Option.some.injEq] at h
    subst h
    refine ⟨trivial, fun i ↦ ⟨trivial, analyticAt_id, ⟨t, by simp [dOfR, rdσ, fv], le_rfl,
      le_rfl⟩⟩, Eventually.of_forall fun z ↦ trivial⟩
  | (k, e) :: ds, env, h => by
    simp only [twIvR] at h
    split at h
    · cases h
    · next env' henv =>
      split at h
      · cases h
      · next r hr =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hd, hσ, hreg⟩ := tw_okR t ds env' henv
        obtain ⟨g1, a1, i1, dn, ev, rg⟩ := node_okR hσ e.rg r hr
        refine ⟨⟨hd, g1, dn, rg⟩, fun i ↦ ?_, ?_⟩
        · by_cases hi : i = k
          · subst hi
            simp only [dOfR, List.map_cons, rdσ, look, ite_true]
            exact ⟨g1, a1, i1⟩
          · simp only [dOfR, List.map_cons, rdσ, look, ite_eq_right hi]
            exact hσ i
        · filter_upwards [hreg, ev] with z z1 z2
          exact ⟨z1, z2⟩

/-- **The check of a point**: the generators are good at `t` and no visible denominator of the
integrand or of the candidate (`GAnti.dens`) vanishes there. -/
def ptChkR (ds : List (ℕ × EntR)) (e : ME) (A : GAnti) (t : ℚ) : Bool :=
  match twIvR t ds with
  | none => false
  | some env => (A.dens e).all fun D ↦ nzIv (meIv (look t env) D)

/-- **The antiderivative found in the tower, for the function typed.** If the tower is the
translation of pieces of the tree `p` (`towerOKR`), the integrand `e` of the tower is the
translation of `p` (`rd`), the rational point `t` passes `ptChkR`, the radicals pass `radsOK`
and `gCheck` accepts the candidate `A`, then:

* near `t`, the function of `p` (principal branches) is the function of `e`;
* on a punctured neighbourhood of `t`, the function of `p` is the derivative of the candidate
  `v + ∑ cᵢ log uᵢ + ∑ₖ mₖ ∑_{sₖ(a) = 0} rₖ(a)/sₖ′(a) log(Uₖ − a)` (written with `u′/u`), the
  `cᵢ`, `mₖ` having derivative zero there;
* the germ of the function of `p` at `t` has an elementary integral in the differential field
  of germs of meromorphic functions at `t`. -/
theorem tower_realR {ds : List (ℕ × EntR)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h0 : towerOKR ds = true) (h1 : rd (ctxOfR ds) p e = true) (h2 : ptChkR ds e A t = true)
    (h4 : radsOK (dOfR ds) = true)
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
  have key := towerAnti_realR (dOfR ds) A e h3 hd h4 hden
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
    have hT := rd_tow (dOfR ds) hd h4
    rw [val_atom hσg] at hT
    have hG : A.Good (fun i ↦ mk (fv ovN (rdσ (dOfR ds) i)) (mer _ (hσg i))) e :=
      gantiGood_of_dens _ _ A e fun D hD' ↦ by
        rw [pv_toUE]
        exact hden D hD'
    have hel := hT.elementary A e h3 hG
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

/-- **The checks that do not run `gCheck`**: the tower and the integrand are translations of
the tree (`towerOKR`, `rd`), the radicals pass `radsOK`, and one of the points of `certPts`
passes `ptChkR`; the point. -/
def certPreR (ds : List (ℕ × EntR)) (p : PX) (e : ME) (A : GAnti) : Option ℚ :=
  if towerOKR ds && radsOK (dOfR ds) && rd (ctxOfR ds) p e then certPts.find? (ptChkR ds e A)
  else none

lemma certPreR_spec {ds : List (ℕ × EntR)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h : certPreR ds p e A = some t) :
    towerOKR ds = true ∧ radsOK (dOfR ds) = true ∧ rd (ctxOfR ds) p e = true ∧
      ptChkR ds e A t = true := by
  unfold certPreR at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2, List.find?_some h⟩

/-- `tower_realR` from the value of `certPreR` and of `gCheck` in the description
`rdClev (dOfR ds)`: the two values the command-line tool computes. -/
theorem cert_realR {ds : List (ℕ × EntR)} {p : PX} {e : ME} {A : GAnti} {t : ℚ}
    (h : certPreR ds p e A = some t)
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
  tower_realR (certPreR_spec h).1 (certPreR_spec h).2.2.1 (certPreR_spec h).2.2.2
    (certPreR_spec h).2.1 h3

end GenAnti.R285
