import RischTragerBronstein.Mixed.ConicAtan
import RischTragerBronstein.Mixed.UnifiedTrigArg
import RischTragerBronstein.Mixed.RealBranch
import RischTragerBronstein.Mixed.UnifiedRadNormG

/-!
# Arcsines and arccosines, both answers: the conic on a line, then complete deciders

`asin(x/k)` is the node `atan((x/k)/√(1 − x²/k²))`: a primitive over the conic
`y² = k² − x²`. Read on a line through a rational point of the conic (`uDecideConP`, or
`uDecideMobConP` for `asin(√x)`), the arcsine is an arctangent `t₁ = atan R(w)` of a rational
function of the line's parameter `w`, a primitive over `ℚ(w)`, and the integrand lives in a
tower over `ℚ(w)` decided by the deciders of the library: `hexpDecideR` (`exp(q t₁ + R)`),
`hexpKDecide`, `conDecide`, `uDecide0` (one primitive, two primitives, a primitive and
`exp(p(w))`), `hexpDecide`, and here

* `runAPQ`, `apQ` (`apQ_ok`): **a primitive `t₁` (`atan u` or `log u`, `u ∈ ℚ(x)`) and the
  exponential of `v ∈ ℚ(x)[t₁]`**, the shape `expArgPrim` of `Tower.decide3` over `ℚ`
  (`decide3_expArgPrim_code`): `exp(asin(x)²)`, `x exp(asin(x)²)`, `exp(−2x asin x) asin x`;
* `runNLQ`, `nlQ` (`nlQ_ok`): **a primitive `t₁` and `log U`, `U ∈ ℚ(x)(t₁)`**, the shape
  `nestedLog` of `Tower.decide3` over `ℚ` (`Tower.decide3_nestedLog_code`, the code of `U′/U`
  through every pair of embeddings of the canonical levels, `Tower.log_w₃`): `log(asin x)`,
  `x log(asin x)`, `log(acos(x/3))`;
* `mrgRun` (`mrgRun_ok`): **the exponentials of a product merged**, `exp p · exp q = exp(p + q)`:
  the new node is realized by the product of the values, the expression keeps its value, and the
  field of the new expression is the field of the old one minus exponential generators, which
  `zsum_spec` (`subG_spec`) puts back: `(…) exp(−2x asin(x/2)) exp(−2 asin(x/2))`,
  `exp(x) exp(acos(1/x))`.

The arcsine routes:

* `asnD` (`asnD_ok`): a radical of a rational radicand normalized (`RNG.rnRun`:
  `√(1 − 1/x²) = √(x² − 1)/x` with a new node), then the conic on a line with `asChain`, or the
  same after `√a = ± q √b` for proportional radicands when the two signs agree (`sgnQDecide`);
* `asnDB` (`asnDB_spec`): under the hypothesis `RealBranch` (the real principal roots), a
  radical replaced by its real branch (`brRun`), then the same: `√(9 − x²) = 3 √(1 − x²/9)` when
  the two signs disagree (`(−x + √(9 − x²) asin(x/3))/(√(9 − x²)(x² + asin(x/3)²))`, elementary
  on the real branch, not for the other sign).

All in the shape of `uDecideS_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Tower

open CPoly GenAnti

variable {R : Type} [Field R] [DecidableEq R] [CharZero R] [Differential R]
variable [HasNatTest R] [HasRatRoots R]
variable {L : Type} [Field L] [Differential L] [CharZero L]

/-- The code of the tree `tA` at the level `R(x)(t₁)`, `t₁′ = w(t₁)` (no condition on the
denominator). -/
def logCodeU (w : GPoly (GFrac R)) (cs : ℕ → R) (tA : ME) : GFrac (GFrac R) :=
  tA.comp ((ops₁g R).monomial w) (atom2 cs)

/-- The code of `U′/U`, `U` the value of the tree `tA` at the level `R(x)(t₁)`. -/
def logCodeW (w : GPoly (GFrac R)) (cs : ℕ → R) (tA : ME) : GFrac (GFrac R) :=
  ((ops₁g R).monomial w).mul (((ops₁g R).monomial w).deriv (logCodeU w cs tA))
    (((ops₁g R).monomial w).inv (logCodeU w cs tA))

set_option maxHeartbeats 3200000 in
-- the canonical tower `R(x)(t₁)` and its model of codes, as in `arg_w₃`
/-- **`t₂ = log U`, `U` the value of a tree**, `t₁′ = w(t₁)`: through every pair of embeddings
of the canonical levels, `t₂′` is the image of the code `logCodeW` of `U′/U`. -/
theorem log_w₃ (h0 : ∀ r : R, r′ = 0) (w : GPoly (GFrac R)) (cs : ℕ → R) (tA : ME)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (inj₁ : ∀ P : R[X], eval₂ ι x P = 0 → P = 0)
    (inj₂ : ∀ P : (RatFunc R)[X], eval₂ (liftT ι x inj₁) t₁ P = 0 → P = 0)
    (ht₁ : t₁′ = eval₂ (liftT ι x inj₁) t₁ (polyVal (val₁ (RatFunc R)) w))
    (ht₂ : t₂′ = (tA.ev (envA ι x t₁ cs))′ / tA.ev (envA ι x t₁ cs)) :
    t₂′ = liftT (liftT ι x inj₁) t₁ inj₂
      (val₂ (RatFunc R) (RatFunc (RatFunc R)) (logCodeW w cs tA)) := by
  classical
  let _ : Differential R[X] := polynomialOfDeriv (1 : R[X])
  let _ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  have hDA0 : DifferentialAlgebra R[X] (RatFunc R) := differentialAlgebra_ofFractionRing _ _
  have hD : ∀ P : R[X], P′ = derivative P := fun P ↦ implicitDeriv_one_of_trivial h0 P
  have hval₁ : ∀ q : GFrac R, CPoly.ev (RatFunc R) (RingHom.id R) q = val₁ (RatFunc R) q :=
    fun q ↦ by rw [CPoly.ev, val₁, Polynomial.map_id, Polynomial.map_id]
  set M₁ := M₁In (K₁ := RatFunc R) (RingHom.id R) h0 hD with hM₁
  let _ : Differential (RatFunc R)[X] := polynomialOfDeriv (GPoly.toPoly M₁ w)
  let _ : Differential (RatFunc (RatFunc R)) := ratFuncOfDeriv (GPoly.toPoly M₁ w)
  have hDA1' : DifferentialAlgebra (RatFunc R)[X] (RatFunc (RatFunc R)) :=
    differentialAlgebra_ofFractionRing _ _
  set M₂ := M₁.monomialIn w (RatFunc (RatFunc R)) (fun _ ↦ rfl) with hM₂
  have hs₁ : ∀ q : GFrac R, M₁.sem q = val₁ (RatFunc R) q := fun q ↦ by
    rw [hM₁, sem_M₁In, hval₁]
  have hp₁ : ∀ p : GPoly (GFrac R), GPoly.toPoly M₁ p = polyVal (val₁ (RatFunc R)) p :=
    toPoly_eq_polyVal _ _ hs₁
  have hs₂ : ∀ q : GFrac (GFrac R), M₂.sem q =
      algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ q.1) /
        algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ q.2) := fun _ ↦ rfl
  have hv₂ : ∀ q : GFrac (GFrac R),
      M₂.sem q = val₂ (RatFunc R) (RatFunc (RatFunc R)) q := fun q ↦ by
    rw [hs₂, val₂, hp₁, hp₁]
  -- the two embeddings
  set φ₁ := liftT ι x inj₁ with hφ₁
  set φ₂ := liftT φ₁ t₁ inj₂ with hφ₂
  have hφ₁d : ∀ z : RatFunc R, (φ₁ z)′ = φ₁ z′ :=
    liftT_deriv ι x inj₁ (fun r ↦ by rw [hι, h0, map_zero]) (1 : R[X])
      (by rw [eval₂_one]; exact hx)
  have ht₁' : t₁′ = eval₂ φ₁ t₁ (GPoly.toPoly M₁ w) := by rw [hp₁]; exact ht₁
  have hφ₂d : ∀ z : RatFunc (RatFunc R), (φ₂ z)′ = φ₂ z′ :=
    liftT_deriv φ₁ t₁ inj₂ hφ₁d (GPoly.toPoly M₁ w) ht₁'
  -- the value of the code `U`
  obtain ⟨q, hq⟩ : ∃ q, q = tA.comp ((ops₁g R).monomial w) (atom2 cs) := ⟨_, rfl⟩
  have hsemq : M₂.sem q = tA.ev (fun i ↦ M₂.sem (atom2 cs i)) := by
    rw [hq]
    exact @sem_comp _ _ _ _
      (charZero_of_injective_algebraMap (algebraMap R (RatFunc (RatFunc R))).injective) _ M₂
      (atom2 cs) _ (fun _ ↦ rfl) tA
  have hlift : ∀ c : GFrac R, φ₂ (M₂.sem (liftC (ops₁g R) c)) = φ₁ (M₁.sem c) := fun c ↦ by
    rw [hs₂]
    simp only [liftC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, mul_zero, add_zero,
      map_one, div_one, hφ₂, liftT_algebraMap, eval₂_C]
  have hcst : ∀ p : CPoly R, φ₁ (M₁.sem (p, [1])) = eval₂ ι x (toPoly p) := fun p ↦ by
    rw [hs₁, val₁, map_div₀, hφ₁, liftT_algebraMap, liftT_algebraMap]
    simp [CPoly.toPoly]
  have hatoms : (fun i ↦ φ₂ (M₂.sem (atom2 cs i))) = envA ι x t₁ cs := by
    funext i
    match i with
    | 0 =>
      change φ₂ (M₂.sem (liftC _ _)) = x
      rw [hlift, hcst]
      simp [CPoly.toPoly]
    | 1 =>
      change φ₂ (M₂.sem (tC _)) = t₁
      rw [hs₂]
      simp only [tC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, M₁.sem_zero, mul_zero,
        add_zero, C_0, zero_add, mul_one, map_one, div_one, hφ₂, liftT_algebraMap, eval₂_X]
    | 2 =>
      change φ₂ (M₂.sem (tC _)) = t₁
      rw [hs₂]
      simp only [tC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, M₁.sem_zero, mul_zero,
        add_zero, C_0, zero_add, mul_one, map_one, div_one, hφ₂, liftT_algebraMap, eval₂_X]
    | n + 3 =>
      change φ₂ (M₂.sem (liftC _ _)) = ι (cs n)
      rw [hlift, hcst]
      simp [CPoly.toPoly]
  have hvq : φ₂ (M₂.sem q) = tA.ev (envA ι x t₁ cs) := by
    rw [hsemq, ME.map_ev, hatoms]
  have hW : logCodeW w cs tA = ((ops₁g R).monomial w).mul (((ops₁g R).monomial w).deriv q)
      (((ops₁g R).monomial w).inv q) := by
    rw [hq]; rfl
  rw [hW, ← hv₂, M₂.sem_mul, M₂.sem_deriv, M₂.sem_inv, map_mul, map_inv₀, ← hφ₂d, hvq, ht₂,
    div_eq_mul_inv]

/-- **`t₂ = log U`, `U ∈ R(x)(t₁)` given by a tree, `t₁′ = En₁/Ed₁` a primitive, in any
differential field**: the tree decision of the shape `nestedLog`. -/
theorem decide3_nestedLog_code (h0 : ∀ r : R, r′ = 0) (En₁ Ed₁ : CPoly R)
    (Iη₁ : RationalIntegral R) (cs : ℕ → R) (tA : ME)
    (hc : (Tower3Spec.nestedLog En₁ Ed₁ Iη₁ (logCodeW [(En₁, Ed₁)] cs tA)
      (logCodeU [(En₁, Ed₁)] cs tA)).certs = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (toPoly En₁) / eval₂ ι x (toPoly Ed₁))
    (ht₂ : t₂′ = (tA.ev (envA ι x t₁ cs))′ / tA.ev (envA ι x t₁ cs))
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.nestedLog En₁ Ed₁ Iη₁ (logCodeW [(En₁, Ed₁)] cs tA)
        (logCodeU [(En₁, Ed₁)] cs tA)) cs e = true := by
  classical
  letI iK₁ : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  have hc' := hc
  simp only [Tower3Spec.certs, Bool.and_eq_true, Bool.not_eq_true'] at hc'
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, -⟩, -⟩ := hc'
  obtain ⟨T, e1, e2, e3, e4⟩ : ∃ T : TowerReal R (C (primEta En₁ Ed₁))
      (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) (logCodeW [(En₁, Ed₁)] cs tA))) L,
      T.ι = ι ∧ T.x = x ∧ T.t₁ = t₁ ∧ T.t₂ = t₂ := by
    refine exists_towerReal h0 _ _ ι x t₁ t₂ hι hx (fun inj₁ ↦ ?_) (fun inj₁ inj₂ ↦ ?_)
      (Or.inl ⟨_, rfl, primEta_not_deriv h0 En₁ Ed₁ Iη₁ h1 h2⟩)
      (Or.inl ⟨_, rfl, W_not_deriv_prim h0 En₁ Ed₁ Iη₁ h1 h2 _ h3 h5⟩) gen
    · rw [eval₂_C, primEta, map_div₀, liftT_algebraMap, liftT_algebraMap]; exact ht₁
    · rw [eval₂_C]
      refine log_w₃ h0 [(En₁, Ed₁)] cs tA ι x t₁ t₂ hι hx inj₁ inj₂ ?_ ht₂
      rw [polyVal, polyVal, val₁]
      simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, map_div₀, liftT_algebraMap, mul_zero,
        add_zero, ht₁]
  have key := decide3_spec_real h0 _ hc T cs e
  rw [e1, e2, e3, e4] at key
  exact key

end Tower

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### A primitive and the exponential of a polynomial in it, over `ℚ` -/

/-- **A primitive and the exponential of `v ∈ ℚ(x)[t₁]`**: the nodes of `e` are the primitive
`t₁ = atan u` or `log u` (derivative `En/Ed`) and `exp v`; the decision is `Tower.decide3` of the
shape `expArgPrim` over `ℚ`, the code of `v` compiled from its tree (`argCodeP`). -/
def runAPQ (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (v : UE) (e : UE) : Option Bool :=
  if nodesIn e [primNode isA u, .exp v] && primChk isA u En Ed && !isZero En && !isZero Ed then
    (toMEnn (primNode isA u) (primNode isA u) v).bind fun tA ↦
    (Tower.argCodeP En Ed (fun _ ↦ (0 : ℚ)) tA).bind fun a ↦
      if (Tower.Tower3Spec.expArgPrim En Ed (CPoly.integrateRational En Ed) a).certs then
        (toMEnn (primNode isA u) (.exp v) e).map fun t ↦
          Tower.decide3 (.expArgPrim En Ed (CPoly.integrateRational En Ed) a) (fun _ ↦ 0) t
      else none
  else none

set_option maxHeartbeats 1600000 in
-- the tree of the exponent, then the tree decision
/-- **`runAPQ` is correct**: in every differential field generated over its constants by `x` and
values realizing the two nodes. -/
theorem runAPQ_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (v e : UE) (ans : Bool)
    (h : runAPQ isA u En Ed v e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runAPQ at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨hN, hpc⟩, hEn⟩, hEd⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨tA, htA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm₁ : primNode isA u ∈ e.nodes := hmem _ List.mem_cons_self
  have hm₂ : UE.exp v ∈ e.nodes := hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpd := prim_deriv isA u En Ed hpc hC x ρ hx e hR hm₁
  have h₁ : ρ (primNode isA u) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hpd
    rcases div_eq_zero_iff.mp hpd.symm with h1 | h1
    · exact P_ne_zero hC x hx _ hEn h1
    · exact P_ne_zero hC x hx _ hEd h1
  have hτ₂ := hR.2.1 v hm₂
  let dQ : Differential ℚ := ⟨0⟩
  have hvv : tA.ev (Tower.envA (algebraMap ℚ E) x (ρ (primNode isA u)) fun _ ↦ (0 : ℚ)) =
      UE.val x ρ v :=
    toMEnn_val x ρ (primNode isA u) (primNode isA u) _ rfl rfl rfl v tA htA
  have ht₂ : (ρ (.exp v))′ =
      (tA.ev (Tower.envA (algebraMap ℚ E) x (ρ (primNode isA u)) fun _ ↦ (0 : ℚ)))′ *
        ρ (.exp v) := by
    rw [hvv]; exact hτ₂.1
  have key := Tower.decide3_expArgPrim_code (R := ℚ) (L := E) (fun _ ↦ rfl) En Ed _ _ tA a ha
    hcert (algebraMap ℚ E) x (ρ (primNode isA u)) (ρ (.exp v))
    (fun r ↦ by rw [eq_ratCast]; exact Differential.deriv_ratCast_L r) hx
    (by rw [← aeval_def, ← aeval_def]; exact hpd) h₁ ht₂ hτ₂.2 (gen_two hC x ρ e _ _ hsub hG) t
  rw [toMEnn_val x ρ _ _ _ rfl rfl rfl e t ht] at key
  exact key.symm

/-- **The decision for a primitive and the exponential of a polynomial in it**, a function of
the expression alone: one exponential node, one primitive node. -/
def apQ (e : UE) : Option Bool :=
  match expNodes e, primNodes e with
  | [.exp v], [(isA, u)] => (primEtaR isA u).bind fun η ↦ runAPQ isA u η.1 η.2 v e
  | _, _ => none

/-- **`apQ` is correct.** -/
lemma apQ_ok : UOK apQ := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold apQ at h
  split at h
  · obtain ⟨η, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact runAPQ_spec _ _ _ _ _ e ans h hC x ρ hx hR hG
  · cases h

/-! ### A primitive and the logarithm of a rational function of it, over `ℚ` -/

/-- **A primitive and `log U`, `U ∈ ℚ(x)(t₁)`**: the nodes of `e` are the primitive `t₁`
(`atan u` or `log u`, derivative `En/Ed`) and `log U`; the decision is `Tower.decide3` of the
shape `nestedLog` over `ℚ`, the codes of `U` and `U′/U` compiled from the tree of `U`. -/
def runNLQ (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (U : UE) (e : UE) : Option Bool :=
  if nodesIn e [primNode isA u, .log U] && primChk isA u En Ed && !isZero En && !isZero Ed then
    (toMEnn (primNode isA u) (primNode isA u) U).bind fun tA ↦
      if (Tower.Tower3Spec.nestedLog En Ed (CPoly.integrateRational En Ed)
          (Tower.logCodeW [(En, Ed)] (fun _ ↦ (0 : ℚ)) tA)
          (Tower.logCodeU [(En, Ed)] (fun _ ↦ (0 : ℚ)) tA)).certs then
        (toMEnn (primNode isA u) (.log U) e).map fun t ↦
          Tower.decide3 (.nestedLog En Ed (CPoly.integrateRational En Ed)
            (Tower.logCodeW [(En, Ed)] (fun _ ↦ (0 : ℚ)) tA)
            (Tower.logCodeU [(En, Ed)] (fun _ ↦ (0 : ℚ)) tA)) (fun _ ↦ 0) t
      else none
  else none

set_option maxHeartbeats 1600000 in
-- the tree of the argument, then the tree decision
/-- **`runNLQ` is correct**. -/
theorem runNLQ_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (isA : Bool) (u : UE) (En Ed : CPoly ℚ) (U e : UE) (ans : Bool)
    (h : runNLQ isA u En Ed U e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runNLQ at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨hN, hpc⟩, -⟩, -⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨tA, htA, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm₁ : primNode isA u ∈ e.nodes := hmem _ List.mem_cons_self
  have hm₂ : UE.log U ∈ e.nodes := hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpd := prim_deriv isA u En Ed hpc hC x ρ hx e hR hm₁
  have hl₂ := hR.2.2.1 U hm₂
  let dQ : Differential ℚ := ⟨0⟩
  have hvv : tA.ev (Tower.envA (algebraMap ℚ E) x (ρ (primNode isA u)) fun _ ↦ (0 : ℚ)) =
      UE.val x ρ U :=
    toMEnn_val x ρ (primNode isA u) (primNode isA u) _ rfl rfl rfl U tA htA
  have key := Tower.decide3_nestedLog_code (R := ℚ) (L := E) (fun _ ↦ rfl) En Ed _ _ tA
    hcert (algebraMap ℚ E) x (ρ (primNode isA u)) (ρ (.log U))
    (fun r ↦ by rw [eq_ratCast]; exact Differential.deriv_ratCast_L r) hx
    (by rw [← aeval_def, ← aeval_def]; exact hpd) (by rw [hvv]; exact hl₂.1)
    (gen_two hC x ρ e _ _ hsub hG) t
  rw [toMEnn_val x ρ _ _ _ rfl rfl rfl e t ht] at key
  exact key.symm

/-- The logarithm nodes of an expression. -/
def logNodes (e : UE) : List UE :=
  (e.nodes.filter fun s ↦ match s with | .log _ => true | _ => false).dedup

/-- **A primitive and the logarithm of a rational function of it**, a function of the
expression alone: two primitive nodes, one of them `log U` with `U` over the other. -/
def nlQ (e : UE) : Option Bool :=
  match primNodes e with
  | [(isA, u), (false, U)] =>
    ((primEtaR isA u).bind fun η ↦ runNLQ isA u η.1 η.2 U e).orElse fun _ ↦
      (primEtaR false U).bind fun η ↦ runNLQ false U η.1 η.2 u e
  | [(false, U), (isA, u)] =>
    ((primEtaR isA u).bind fun η ↦ runNLQ isA u η.1 η.2 U e).orElse fun _ ↦
      (primEtaR false U).bind fun η ↦ runNLQ false U η.1 η.2 u e
  | _ => none

/-- **`nlQ` is correct.** -/
lemma nlQ_ok : UOK nlQ := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  have key : ∀ (isA : Bool) (u U : UE), ((primEtaR isA u).bind fun η ↦
      runNLQ isA u η.1 η.2 U e) = some ans →
      (ans = true ↔ HasElementaryIntegral (UE.val x ρ e)) := fun isA u U h ↦ by
    obtain ⟨η, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact runNLQ_spec _ _ _ _ _ e ans h hC x ρ hx hR hG
  unfold nlQ at h
  split at h
  · rcases orElse_some_T h with h | h
    · exact key _ _ _ h
    · exact key _ _ _ h
  · rcases orElse_some_T h with h | h
    · exact key _ _ _ h
    · exact key _ _ _ h
  · cases h

/-! ### The exponentials of a product merged -/

/-- `u · v`, with `exp p · exp q` (or `(c · exp p) · exp q`) made `exp(p + q)` when that node is
not in `L`. -/
def mul2 (L : List UE) (u v : UE) : UE :=
  match u, v with
  | .exp p, .exp q => if UE.exp (.add p q) ∈ L then .mul (.exp p) (.exp q) else .exp (.add p q)
  | .mul c (.exp p), .exp q =>
    if UE.exp (.add p q) ∈ L then .mul (.mul c (.exp p)) (.exp q) else .mul c (.exp (.add p q))
  | u, v => .mul u v

/-- **The exponentials of the products merged** (`L`: the nodes of the expression), outside the
arguments of the nodes. -/
def mrg (L : List UE) : UE → UE
  | .mul a b => mul2 L (mrg L a) (mrg L b)
  | .add a b => .add (mrg L a) (mrg L b)
  | .neg a => .neg (mrg L a)
  | .inv a => .inv (mrg L a)
  | e => e

/-- `exp s` is a node of `L`, or `s = p + q` with `exp p`, `exp q` such. -/
def gOK (L : List UE) : UE → Bool
  | .add p q => decide (UE.exp (.add p q) ∈ L) || (gOK L p && gOK L q)
  | s => decide (UE.exp s ∈ L)

/-- The checks of the merged expression: every node is a node of `L`, or an exponential
`exp s` with `gOK L s` and the nodes of `s` in `L`. -/
def mrgChk (L : List UE) (e' : UE) : Bool :=
  e'.nodes.all fun n ↦ decide (n ∈ L) || match n with
    | .exp s => gOK L s && s.nodes.all fun m ↦ decide (m ∈ L)
    | _ => false

/-- The nodes of `e` that are not nodes of `e'`, the deepest last. -/
def mrgR (e e' : UE) : List UE :=
  (e.nodes.eraseDups.filter fun n ↦ !decide (n ∈ e'.nodes)).reverse

/-- **`D` after the exponentials of the products are merged** (when something is merged and the
checks pass). -/
def mrgRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  if decide (mrg e.nodes e ≠ e) && mrgChk e.nodes (mrg e.nodes e) &&
      zOK (mrg e.nodes e) (mrgR e (mrg e.nodes e)) then D (mrg e.nodes e)
  else none

section Merge

variable {E : Type*} [Field E]

/-- The value of `exp s` after the merge: `ρ` on the nodes of `L`, a product along the sums
otherwise. -/
noncomputable def mrgG (L : List UE) (ρ : UE → E) : UE → E
  | .add p q => if UE.exp (.add p q) ∈ L then ρ (.exp (.add p q)) else mrgG L ρ p * mrgG L ρ q
  | s => ρ (.exp s)

/-- The values of the nodes after the merge. -/
noncomputable def mrgRho (L : List UE) (ρ : UE → E) : UE → E
  | .exp s => mrgG L ρ s
  | n => ρ n

lemma mrgG_of_mem (L : List UE) (ρ : UE → E) (s : UE) (h : UE.exp s ∈ L) :
    mrgG L ρ s = ρ (.exp s) := by
  cases s <;> simp [mrgG, h]

lemma mrgRho_of_mem (L : List UE) (ρ : UE → E) (n : UE) (h : n ∈ L) : mrgRho L ρ n = ρ n := by
  cases n <;> simp only [mrgRho] <;> exact mrgG_of_mem L ρ _ h

lemma mul2_val (x : E) (L : List UE) (ρ : UE → E) (u v : UE) :
    UE.val x (mrgRho L ρ) (mul2 L u v) =
      UE.val x (mrgRho L ρ) u * UE.val x (mrgRho L ρ) v := by
  unfold mul2
  split
  · split_ifs with h
    · rfl
    · simp [UE.val, mrgRho, mrgG, h]
  · split_ifs with h
    · rfl
    · simp [UE.val, mrgRho, mrgG, h]
      ring
  · rfl

lemma mrg_val (x : E) (L : List UE) (ρ : UE → E) :
    ∀ e : UE, UE.val x (mrgRho L ρ) (mrg L e) = UE.val x (mrgRho L ρ) e
  | .mul a b => by
    rw [mrg, mul2_val, mrg_val x L ρ a, mrg_val x L ρ b]
    rfl
  | .add a b => by
    simp only [mrg, UE.val, mrg_val x L ρ a, mrg_val x L ρ b]
  | .neg a => by
    simp only [mrg, UE.val, mrg_val x L ρ a]
  | .inv a => by
    simp only [mrg, UE.val, mrg_val x L ρ a]
  | .x => rfl
  | .cst _ => rfl
  | .root _ _ => rfl
  | .exp _ => rfl
  | .log _ => rfl
  | .atan _ => rfl

variable [CharZero E] [Differential E]

/-- The merged values are exponentials. -/
lemma mrgG_exp (x : E) (L : List UE) (ρ : UE → E)
    (hL : ∀ a, UE.exp a ∈ L → (ρ (.exp a))′ = (UE.val x ρ a)′ * ρ (.exp a) ∧ ρ (.exp a) ≠ 0) :
    ∀ s : UE, gOK L s = true →
      (mrgG L ρ s)′ = (UE.val x ρ s)′ * mrgG L ρ s ∧ mrgG L ρ s ≠ 0
  | .add p q, h => by
    by_cases hm : UE.exp (.add p q) ∈ L
    · rw [mrgG_of_mem L ρ _ hm]
      exact hL _ hm
    · simp only [gOK, hm, decide_false, Bool.false_or, Bool.and_eq_true] at h
      obtain ⟨hp, hq⟩ := mrgG_exp x L ρ hL p h.1
      obtain ⟨hp', hq'⟩ := mrgG_exp x L ρ hL q h.2
      have e1 : mrgG L ρ (.add p q) = mrgG L ρ p * mrgG L ρ q := by simp [mrgG, hm]
      rw [e1]
      refine ⟨?_, mul_ne_zero hq hq'⟩
      simp only [UE.val, map_add, Derivation.leibniz, smul_eq_mul, hp, hp']
      ring
  | .x, h | .cst _, h | .mul _ _, h | .neg _, h | .inv _, h | .root _ _, h | .exp _, h
  | .log _, h | .atan _, h => by
    simp only [gOK, decide_eq_true_eq] at h
    rw [mrgG_of_mem L ρ _ h]
    exact hL _ h

end Merge

universe u in
/-- **`mrgRun` is correct** for a correct `D`: the merged nodes are realized by the products of
the values, the value is kept, and the field of the merged expression with the vanished nodes
put back (`zsum_spec`) is the field of the expression. -/
lemma mrgRun_ok (D : UE → Option Bool) (hD : UOK D) : UOK (mrgRun D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold mrgRun at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨-, hmc⟩, hz⟩ := hchk
  set L := e.nodes with hLdef
  set e' := mrg L e with he'
  set R := mrgR e e' with hRdef
  set ρ' := mrgRho L ρ with hρ'
  -- the nodes of `e`
  have hsubL : ∀ n ∈ L, ∀ s ∈ n.nodes, s ∈ L := fun n hn s hs ↦ nodes_sub e n hn s hs
  have hRL : ∀ n ∈ R, n ∈ L := fun n hn ↦ by
    rw [hRdef, mrgR, List.mem_reverse, List.mem_filter] at hn
    exact List.mem_eraseDups.mp hn.1
  have hρ'L : ∀ n ∈ L, ρ' n = ρ n := fun n hn ↦ mrgRho_of_mem L ρ n hn
  have hvL : ∀ a : UE, (∀ s ∈ a.nodes, s ∈ L) → UE.val x ρ' a = UE.val x ρ a :=
    fun a ha ↦ val_congr x ρ' ρ a fun n hn ↦ hρ'L n (ha n hn)
  -- the nodes of `e' + zsum R`
  have hnodes : ∀ n ∈ (UE.add e' (zsum R)).nodes, n ∈ L ∨
      ∃ s, n = .exp s ∧ gOK L s = true ∧ ∀ m ∈ s.nodes, m ∈ L := by
    intro n hn
    simp only [UE.nodes, List.mem_append] at hn
    rcases hn with hn | hn
    · have := (List.all_eq_true.mp hmc) n hn
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h1 | h1
      · exact Or.inl h1
      · right
        cases n with
        | exp s =>
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
          exact ⟨s, rfl, h1.1, h1.2⟩
        | _ => simp at h1
    · obtain ⟨m, hm, hs⟩ := zsum_nodes R n hn
      exact Or.inl (hsubL m (hRL m hm) n hs)
  have hR' : Realizes x ρ' (UE.add e' (zsum R)) := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun c hn hc P hP ↦ ?_⟩
    · rcases hnodes _ hn with hL | ⟨s, hs, -⟩
      · rw [hρ'L _ hL, hvL a fun s hs ↦ hsubL _ hL s (by simp [UE.nodes, hs])]
        exact hRr k a hL
      · cases hs
    · rcases hnodes _ hn with hL | ⟨s, hs, hg, hsn⟩
      · rw [hρ'L _ hL, hvL a fun s hs ↦ hsubL _ hL s (by simp [UE.nodes, hs])]
        exact hRe a hL
      · obtain rfl : a = s := by injection hs
        rw [hvL a hsn]
        exact mrgG_exp x L ρ hRe a hg
    · rcases hnodes _ hn with hL | ⟨s, hs, -⟩
      · rw [hρ'L _ hL, hvL a fun s hs ↦ hsubL _ hL s (by simp [UE.nodes, hs])]
        exact hRl a hL
      · cases hs
    · rcases hnodes _ hn with hL | ⟨s, hs, -⟩
      · rw [hρ'L _ hL, hvL a fun s hs ↦ hsubL _ hL s (by simp [UE.nodes, hs])]
        exact hRa a hL
      · cases hs
    · rcases hnodes _ hn with hL | ⟨s, hs, -⟩
      · rw [hρ'L _ hL]
        exact hRt c hL hc P hP
      · cases hs
  have hG' : Gen K' x ρ' (UE.add e' (zsum R)) := by
    intro z
    refine gen_mono hG L (fun s hs ↦ hs) _ (Set.mem_insert _ _) (fun s hs ↦ ?_) z
    refine Set.mem_insert_of_mem _ ⟨s, ?_, hρ'L s hs⟩
    by_cases hse : s ∈ e'.nodes
    · simp only [UE.nodes, List.mem_append]
      exact Or.inl hse
    · have hsR : s ∈ R := by
        rw [hRdef, mrgR, List.mem_reverse, List.mem_filter]
        exact ⟨List.mem_eraseDups.mpr hs, by simpa using hse⟩
      simp only [UE.nodes, List.mem_append]
      exact Or.inr (nodes_zsum R s hsR s (self_mem_nodesU e s hs))
  have key := zsum_spec e' ans (hD e' ans h) R hz K' F' hC hconst x ρ' hx hR' hG'
  have hval : UE.val x ρ' e' = UE.val x ρ e := by
    rw [he', mrg_val x L ρ e]
    exact hvL e fun s hs ↦ hs
  rw [hval] at key
  exact key

/-! ### The arcsine routes -/

/-- **The deciders in turn on a reading, without search, the fast ones**: `hexpDecideR`,
`hexpKDecide`, `conDecide`, `apQ`, `hexpDecide`. -/
def asChainF0 (e : UE) : Option Bool :=
  ((((hexpDecideR e).orElse fun _ ↦ hexpKDecide e).orElse fun _ ↦ conDecide e).orElse
    fun _ ↦ apQ e).orElse fun _ ↦ hexpDecide e

lemma asChainF0_ok : UOK asChainF0 := by
  have h1 : UOK hexpDecideR := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    hexpDecideR_spec e ans h hC x ρ hx hR hG
  have h2 : UOK hexpKDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    hexpKDecide_spec e ans h hC x ρ hx hR hG
  have h3 : UOK conDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    conDecide_spec e ans h hC x ρ hx hR hG
  have h6 : UOK hexpDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    hexpDecide_spec e ans h hC x ρ hx hR hG
  exact (((h1.orElse h2).orElse h3).orElse apQ_ok).orElse h6

/-- **All the deciders in turn on a reading**: `asChainF0`, then `nlQ` (a primitive and the
logarithm of a rational function of it), `uDecide0` (one primitive, two primitives, a primitive
and an exponential, algebraic constants). -/
def asChain0 (e : UE) : Option Bool :=
  ((asChainF0 e).orElse fun _ ↦ nlQ e).orElse fun _ ↦ uDecide0 e

lemma asChain0_ok : UOK asChain0 :=
  (asChainF0_ok.orElse nlQ_ok).orElse fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
    uDecide0_spec e ans h hC hc x ρ hx hR hG

/-- `asChainF0`, then `asChainF0` after the exponentials of the products are merged. -/
def asChainF (e : UE) : Option Bool := (asChainF0 e).orElse fun _ ↦ mrgRun asChainF0 e

lemma asChainF_ok : UOK asChainF := asChainF0_ok.orElse (mrgRun_ok _ asChainF0_ok)

/-- `asChain0`, then `asChain0` after the exponentials of the products are merged. -/
def asChain (e : UE) : Option Bool := (asChain0 e).orElse fun _ ↦ mrgRun asChain0 e

lemma asChain_ok : UOK asChain := asChain0_ok.orElse (mrgRun_ok _ asChain0_ok)

/-- **When to try the arcsine routes** (the tool's choice, no part of the theorems): an
arctangent of an expression with a square root (`asin`, `acos`), and at most two radicals of
non-constant radicands (one conic, possibly written twice as `√(9 − x²)`, `√(1 − x²/9)`, or two
square roots of linear polynomials): with more, the readings leave a radical over the line and
the deciders refuse. -/
def asnGate (e : UE) : Bool :=
  (e.nodes.any fun n ↦ match n with
    | .atan a => a.nodes.any fun m ↦ match m with
      | .root 2 _ => true
      | _ => false
    | _ => false) &&
  decide ((e.nodes.eraseDups.filter rootNC).length ≤ 2)

/-- **The conic on a line** (`uDecideConP`), or a Möbius radical then the conic
(`uDecideMobConP`), then `D`. -/
def asRead (D : UE → Option Bool) (e : UE) : Option Bool :=
  (uDecideConP D e).orElse fun _ ↦ uDecideMobConP D e

lemma asRead_ok (D : UE → Option Bool) (hD : UOK D) : UOK (asRead D) :=
  (uDecideConP_ok D hD).orElse (uDecideMobConP_ok D hD)

/-- **The reading, or the reading after `√a = ± q √b`** (both signs agreeing). -/
def asRead2 (D : UE → Option Bool) (e : UE) : Option Bool :=
  (asRead D e).orElse fun _ ↦ sgnQDecide (asRead D) e

lemma asRead2_ok (D : UE → Option Bool) (hD : UOK D) : UOK (asRead2 D) :=
  (asRead_ok D hD).orElse (sgnQDecide_ok _ (asRead_ok D hD))

/-- **Arcsines and arccosines, both answers**, with the chain `C` on the readings: a radical of
a rational radicand normalized (`RNG.rnRun`), then `asRead2 C`. -/
def asnDC (C : UE → Option Bool) (e : UE) : Option Bool := RNG.rnRun (asRead2 C) e

lemma asnDC_ok (C : UE → Option Bool) (hC : UOK C) : UOK (asnDC C) :=
  RNG.rnRun_ok _ (asRead2_ok _ hC)

/-- **`asnDC` with all the deciders.** -/
def asnD (e : UE) : Option Bool := asnDC asChain e

/-- **`asnDC` with the fast deciders** (no `uDecide0`). -/
def asnDF (e : UE) : Option Bool := asnDC asChainF e

/-- **`asnD` is correct**, in every differential field generated over its constants by `x` and
values realizing the nodes. -/
theorem asnD_spec (e : UE) (ans : Bool) (h : asnD e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnDC_ok _ asChain_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- **`asnDF` is correct.** -/
theorem asnDF_spec (e : UE) (ans : Bool) (h : asnDF e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnDC_ok _ asChainF_ok e ans h Kc E hC hconst x ρ hx hR hG

/-- **On the real branch of a radical** (`brRun` with a plan), then `RNG.rnRun (asRead C)`. -/
def asnDBC (C : UE → Option Bool) (pl : BRPlan) (e : UE) : Option Bool :=
  brRun (RNG.rnRun (asRead C)) pl e

/-- `asnDBC` with all the deciders. -/
def asnDB (pl : BRPlan) (e : UE) : Option Bool := asnDBC asChain pl e

/-- `asnDBC` with the fast deciders. -/
def asnDBF (pl : BRPlan) (e : UE) : Option Bool := asnDBC asChainF pl e

/-- **`asnDBC` is correct** in every realization satisfying `RealBranch` for the plan, for a
correct chain. -/
theorem asnDBC_spec (C : UE → Option Bool) (hC' : UOK C) (pl : BRPlan) (e : UE) (ans : Bool)
    (h : asnDBC C pl e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hB : RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  brRun_spec _ (RNG.rnRun_ok _ (asRead_ok _ hC')) pl e ans h hC hconst x ρ hx hR hG hB

/-- **`asnDB` is correct** under `RealBranch`. -/
theorem asnDB_spec (pl : BRPlan) (e : UE) (ans : Bool) (h : asnDB pl e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hB : RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnDBC_spec _ asChain_ok pl e ans h hC hconst x ρ hx hR hG hB

/-- **`asnDBF` is correct** under `RealBranch`. -/
theorem asnDBF_spec (pl : BRPlan) (e : UE) (ans : Bool) (h : asnDBF pl e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hB : RealBranch x ρ pl) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  asnDBC_spec _ asChainF_ok pl e ans h hC hconst x ρ hx hR hG hB

end Uni
