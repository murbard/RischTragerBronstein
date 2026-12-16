import RischTragerBronstein.Mixed.UnifiedAsinB
import RischTragerBronstein.Mixed.ConstFactor
import RischTragerBronstein.Mixed.UnifiedRel
import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.UnifiedCxL

/-!
# Dependent exponentials up to additive constants (`UOK`, `UOKF`, and `ExpConstRel`)

Resolves README Missing Lemma 3 (dependent exponentials with rational ratios and constant offsets
`exp(q₁ g(x) + c₁)`, `exp(q₂ g(x) + c₂)`):

1. **General proportional dependent exponentials (`normDepRun`, `gdepRun`, `UOKF`)**:
   Under `RealizesF` (`ExpRel`), lifts `CompleteDep.normDep` to any `UOK` decider (`twrRead`,
   `chainC`, …) and generalizes beyond polynomial exponents to arbitrary expressions `b : UE`
   checked by `REL.zeroNF` (`aᵢ = kᵢ b`, `∑ uᵢ kᵢ = 1`, `v = ∏ θᵢ^{uᵢ}`), deciding
   `exp(2x − 1) / (exp(1 − 2x) + 3)^{1/3}`, `exp(2x + 1) / √(exp(−2x − 1) + 3)`,
   `exp(2 atan x) / (exp(atan x) + 1)`, etc.

2. **Affine-shifted dependent exponentials (`affSplitRun`, `cstRootLiftList`, `relCancelRun`,
   `affExpDecideG`, unconditional `UOK` and `UOKF`)**:
   For `aᵢ = ∑_l K_{i,l} b_l + cᵢ` (`cᵢ ∈ ℚ` checked by `REL.zeroNF`, `U · K = I`), in *every*
   differential field `F` realizing `e`, `v_l = ∏_i θᵢ^{U_{l,i}}` realizes `exp b_l` and
   `κᵢ = θᵢ ∏_l v_l^{-K_{i,l}}` is a nonzero constant of `F` (`κᵢ′ = 0, κᵢ ≠ 0`), realizing a
   fresh constant node `dᵢ = exp(cst qᵢ)`. Adjoining `L`-th roots `γᵢ^L = κᵢ` in a finite
   constant extension (`AdjoinRoot`, `isElementaryExtension_of_finiteDimensional`), simplifying
   cancelled factors (`relCancelRun` via `zsum_spec`), and factoring/rescaling constants via
   `ConstFactor.cfRun` / `cfLin` decides `exp(x + 1) / (exp(2x − 1) + 1)`,
   `√(exp(2 − 2x) − 3) exp(x)`, `log(log(x + 2)) / (exp(x) exp(3/2 − 9x/2) + 1)`,
   `exp(x) exp(x² − 3x + 1) exp(−exp(x² − 2x))` unconditionally (`UOK`, hence `UOKF`).

3. **Non-homogeneous constant-offset sums over `ℚ(κ) = RFC.RatFuncC ℚ` (`ExpConstRel`,
   `uDecideDepExpC_spec`)**:
   When `exp(kᵢ b + mᵢ c₀) = κ^{mᵢ} w^{kᵢ}` with `κ = exp(c₀)` transcendental over `ℚ`
   (Lindemann–Weierstrass on ℝ/ℂ) and inhomogeneous sums prevent absorbing `κ` into `w`
   (`1 / (exp(x + 1) + exp(2x − 1) + 1)`, `log(exp(x) + 1) / (exp(−x − 1) + 2)`,
   `(exp(3x) + exp(2x + 3)) log(exp(2x/3 + 1/3) + 3)`), embeds `κ` as `.log (.cst q)` into
   `Tower.decide2` / `Tower.decide3` (`exp`, `primExp`, `expPrim`) over `RFC.RatFuncC ℚ`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Tower

open CPoly GenAnti

/-- Codes `(W, U)` of `t₂ = log u`, `u ∈ R(x)(t₁)` compiled from `tU`. -/
def depLogCodeW {R : Type} [Field R] [DecidableEq R] [HasNatTest R]
    (w : GPoly (GFrac R)) (cs : ℕ → R) (tU : ME) :
    GFrac (GFrac R) × GFrac (GFrac R) :=
  let O₂ := (ops₁g R).monomial w
  let U := tU.comp O₂ (atom2 cs)
  (O₂.mul (O₂.deriv U) (O₂.inv U), U)

set_option maxHeartbeats 3200000 in
theorem dep_log_w₃ {R : Type} [Field R] [DecidableEq R] [CharZero R] [Differential R]
    [HasNatTest R] [HasRatRoots R] {L : Type} [Field L] [Differential L] [CharZero L]
    (h0 : ∀ r : R, r′ = 0) (w : GPoly (GFrac R)) (cs : ℕ → R) (tU : ME)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (inj₁ : ∀ P : R[X], eval₂ ι x P = 0 → P = 0)
    (inj₂ : ∀ P : (RatFunc R)[X], eval₂ (liftT ι x inj₁) t₁ P = 0 → P = 0)
    (ht₁ : t₁′ = eval₂ (liftT ι x inj₁) t₁ (polyVal (val₁ (RatFunc R)) w))
    (ht₂ : t₂′ = (tU.ev (envA ι x t₁ cs))′ / tU.ev (envA ι x t₁ cs)) :
    t₂′ = liftT (liftT ι x inj₁) t₁ inj₂
      (val₂ (RatFunc R) (RatFunc (RatFunc R)) (depLogCodeW w cs tU).1) := by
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
  have hs₂ : ∀ q : GFrac (GFrac R), M₂.sem q = val₂ (RatFunc R) (RatFunc (RatFunc R)) q :=
    fun q ↦ by rw [val₂, ← hp₁, ← hp₁]; rfl
  set φ₁ := liftT ι x inj₁ with hφ₁
  set φ₂ := liftT φ₁ t₁ inj₂ with hφ₂
  have hφ₁d : ∀ z : RatFunc R, (φ₁ z)′ = φ₁ z′ :=
    liftT_deriv ι x inj₁ (fun r ↦ by rw [hι, h0, map_zero]) (1 : R[X])
      (by rw [eval₂_one]; exact hx)
  have ht₁' : t₁′ = eval₂ φ₁ t₁ (GPoly.toPoly M₁ w) := by rw [hp₁]; exact ht₁
  have hφ₂d : ∀ z : RatFunc (RatFunc R), (φ₂ z)′ = φ₂ z′ :=
    liftT_deriv φ₁ t₁ inj₂ hφ₁d (GPoly.toPoly M₁ w) ht₁'
  set U := tU.comp ((ops₁g R).monomial w) (atom2 cs) with hU
  have hsemU : M₂.sem U = tU.ev (fun i ↦ M₂.sem (atom2 cs i)) := by
    rw [hU]
    exact @sem_comp _ _ _ _
      (charZero_of_injective_algebraMap (algebraMap R (RatFunc (RatFunc R))).injective) _ M₂
      (atom2 cs) _ (fun _ ↦ rfl) tU
  have hlift : ∀ c : GFrac R, φ₂ (M₂.sem (liftC (ops₁g R) c)) = φ₁ (M₁.sem c) := fun c ↦ by
    change φ₂ (algebraMap (RatFunc R)[X] (RatFunc (RatFunc R))
        (GPoly.toPoly M₁ (liftC (ops₁g R) c).1) /
      algebraMap (RatFunc R)[X] (RatFunc (RatFunc R))
        (GPoly.toPoly M₁ (liftC (ops₁g R) c).2)) = _
    simp only [liftC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, mul_zero, add_zero,
      map_one, div_one, hφ₂, liftT_algebraMap, eval₂_C]
  have hcst : ∀ p : CPoly R, φ₁ (M₁.sem (p, [1])) = eval₂ ι x (toPoly p) := fun p ↦ by
    rw [hs₁, val₁, map_div₀, hφ₁, liftT_algebraMap, liftT_algebraMap]
    simp [CPoly.toPoly]
  have hatoms : (fun i ↦ φ₂ (M₂.sem (atom2 cs i))) = envA ι x t₁ cs := by
    funext i
    match i with
    | 0 => change φ₂ (M₂.sem (liftC _ _)) = x; rw [hlift, hcst]; simp [CPoly.toPoly]
    | 1 =>
      change φ₂ (algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ (tC _).1) /
        algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ (tC _).2)) = t₁
      simp only [tC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, M₁.sem_zero, mul_zero,
        add_zero, C_0, zero_add, mul_one, map_one, div_one, hφ₂, liftT_algebraMap, eval₂_X]
    | 2 =>
      change φ₂ (algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ (tC _).1) /
        algebraMap (RatFunc R)[X] (RatFunc (RatFunc R)) (GPoly.toPoly M₁ (tC _).2)) = t₁
      simp only [tC, GPoly.toPoly_cons, GPoly.toPoly_nil, M₁.sem_one, M₁.sem_zero, mul_zero,
        add_zero, C_0, zero_add, mul_one, map_one, div_one, hφ₂, liftT_algebraMap, eval₂_X]
    | n + 3 => change φ₂ (M₂.sem (liftC _ _)) = ι (cs n); rw [hlift, hcst]; simp [CPoly.toPoly]
  have hvU : φ₂ (M₂.sem U) = tU.ev (envA ι x t₁ cs) := by rw [hsemU, ME.map_ev, hatoms]
  rw [ht₂, ← hvU, hφ₂d, div_eq_mul_inv, ← map_inv₀, ← map_mul, ← hs₂]
  congr 1
  change (M₂.sem U)′ * (M₂.sem U)⁻¹ = M₂.sem (depLogCodeW w cs tU).1
  simp only [depLogCodeW, ← hU, M₂.sem_mul, M₂.sem_deriv, M₂.sem_inv]

theorem dep_decide3_primExp_code {R : Type} [Field R] [DecidableEq R] [CharZero R] [Differential R]
    [HasNatTest R] [HasRatRoots R] {L : Type} [Field L] [Differential L] [CharZero L]
    (h0 : ∀ r : R, r′ = 0) (a₁ : CPoly R) (cs : ℕ → R) (tU : ME)
    (hc : (Tower3Spec.primExp a₁ (depLogCodeW (expW a₁) cs tU).1
      (depLogCodeW (expW a₁) cs tU).2).certs = true)
    (ι : R →+* L) (x t₁ t₂ : L) (hι : ∀ r, (ι r)′ = 0) (hx : x′ = 1)
    (ht₁ : t₁′ = eval₂ ι x (derivative (toPoly a₁)) * t₁) (h₁ : t₁ ≠ 0)
    (ht₂ : t₂′ = (tU.ev (envA ι x t₁ cs))′ / tU.ev (envA ι x t₁ cs))
    (gen : ∀ z : L, z ∈ Subfield.closure (({x, t₁, t₂} : Set L) ∪ {c : L | c′ = 0}))
    (e : ME) :
    HasElementaryIntegral (e.ev (envEE ι x t₁ t₂ cs)) ↔
      decide3 (.primExp a₁ (depLogCodeW (expW a₁) cs tU).1
        (depLogCodeW (expW a₁) cs tU).2) cs e = true := by
  set WU := depLogCodeW (expW a₁) cs tU
  have hc' := hc
  simp only [Tower3Spec.certs, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, _⟩, _⟩ := hc'
  have tr₂ :
      letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
      (∃ η : RatFunc R, (Tower3Spec.primExp a₁ WU.1 WU.2).w₂ = C η ∧ ∀ v : RatFunc R, v′ ≠ η) ∨
      (∃ η : RatFunc R, (Tower3Spec.primExp a₁ WU.1 WU.2).w₂ = C η * X ∧ t₁ ≠ 0 ∧
        ∀ n : ℕ, 0 < n → ∀ u : RatFunc R, u′ = n * η * u → u = 0) :=
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    Or.inr ⟨_, rfl, h₁, tr2_exp h0 a₁ hc1⟩
  have tr₃ :
      letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
      letI : Differential (RatFunc (RatFunc R)) :=
        ratFuncOfDeriv (Tower3Spec.primExp a₁ WU.1 WU.2).w₂
      (∃ η : RatFunc (RatFunc R), (Tower3Spec.primExp a₁ WU.1 WU.2).w₃ = C η ∧
        ∀ v : RatFunc (RatFunc R), v′ ≠ η) ∨
      (∃ η : RatFunc (RatFunc R), (Tower3Spec.primExp a₁ WU.1 WU.2).w₃ = C η * X ∧ t₂ ≠ 0 ∧
        ∀ n : ℕ, 0 < n → ∀ u : RatFunc (RatFunc R), u′ = n * η * u → u = 0) :=
    letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
    Or.inl ⟨_, rfl, W_not_deriv_exp h0 a₁ hc1 WU.1 hc2 hc3⟩
  have ht₁' : ∀ inj₁, t₁′ = eval₂ (liftT ι x inj₁) t₁ (Tower3Spec.primExp a₁ WU.1 WU.2).w₂ :=
    fun inj₁ ↦ by
      change _ = eval₂ _ _ (C (algebraMap R[X] (RatFunc R) (derivative (toPoly a₁))) * X)
      rw [eval₂_mul, eval₂_C, eval₂_X, liftT_algebraMap]; exact ht₁
  have ht₂' : ∀ inj₁ inj₂,
      t₂′ = eval₂ (liftT (liftT ι x inj₁) t₁ inj₂) t₂ (Tower3Spec.primExp a₁ WU.1 WU.2).w₃ :=
    fun inj₁ inj₂ ↦ by
      change t₂′ = eval₂ _ t₂ (C (val₂ (RatFunc R) (RatFunc (RatFunc R)) WU.1))
      rw [eval₂_C]
      refine dep_log_w₃ h0 (expW a₁) cs tU ι x t₁ t₂ hι hx inj₁ inj₂ ?_ ht₂
      rw [expW, polyVal, polyVal, polyVal, val₁, val₁]
      simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, map_div₀, liftT_algebraMap, ht₁]
      have hz : toPoly (ops₁g R).zero.1 = 0 := by
        simp [ops₁g, COps.normalizeBy, COps.monomial, COps.ofDecidableField]
      simp [hz, mul_comm]
  obtain ⟨T, e1, e2, e3, e4⟩ := exists_towerReal h0 _ _ ι x t₁ t₂ hι hx ht₁' ht₂' tr₂ tr₃ gen
  have := decide3_spec_real h0 (.primExp a₁ WU.1 WU.2) hc T cs e
  rw [e1, e2, e3, e4] at this; exact this

end Tower

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

lemma UOKF.orElse {D₁ D₂ : UE → Option Bool} (h₁ : UOKF D₁) (h₂ : UOKF D₂) :
    UOKF (fun e ↦ (D₁ e).orElse fun _ ↦ D₂ e) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hc x ρ hx hRF hG
  dsimp only at h
  cases h1 : D₁ e with
  | some b =>
    rw [h1] at h; obtain rfl := Option.some.inj h
    exact h₁ e _ h1 K' F' hC hc x ρ hx hRF hG
  | none =>
    rw [h1] at h
    exact h₂ e ans h K' F' hC hc x ρ hx hRF hG

lemma depF_nodes_sub : ∀ (t n : UE), n ∈ t.nodes → ∀ s ∈ n.nodes, s ∈ t.nodes
  | .x, _, h => by simp [nodes] at h
  | .cst _, _, h => by simp [nodes] at h
  | .add a b, n, h => fun s hs ↦ by
    simp only [nodes, List.mem_append] at h ⊢
    exact h.imp (fun h1 ↦ depF_nodes_sub a n h1 s hs) (fun h2 ↦ depF_nodes_sub b n h2 s hs)
  | .mul a b, n, h => fun s hs ↦ by
    simp only [nodes, List.mem_append] at h ⊢
    exact h.imp (fun h1 ↦ depF_nodes_sub a n h1 s hs) (fun h2 ↦ depF_nodes_sub b n h2 s hs)
  | .neg a, n, h => depF_nodes_sub a n h
  | .inv a, n, h => depF_nodes_sub a n h
  | .root k a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .root k a) with h' | rfl
    · exact List.mem_append_left _ (depF_nodes_sub a n h' s hs)
    · exact hs
  | .exp a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .exp a) with h' | rfl
    · exact List.mem_append_left _ (depF_nodes_sub a n h' s hs)
    · exact hs
  | .log a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .log a) with h' | rfl
    · exact List.mem_append_left _ (depF_nodes_sub a n h' s hs)
    · exact hs
  | .atan a, n, h => fun s hs ↦ by
    rcases (by simpa [nodes] using h : n ∈ a.nodes ∨ n = .atan a) with h' | rfl
    · exact List.mem_append_left _ (depF_nodes_sub a n h' s hs)
    · exact hs

lemma depF_rat_mem {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc] [CharZero E]
    (M : IntermediateField Kc E) (q : ℚ) : (q : E) ∈ M := by
  rw [show (q : E) = algebraMap Kc E (q : Kc) by simp]
  exact M.algebraMap_mem _

lemma depF_deriv_intCast {E : Type*} [Field E] [CharZero E] [Differential E] (z : ℤ) :
    ((z : E))′ = 0 := by
  rw [← Rat.cast_intCast]; exact Differential.deriv_ratCast_L _

lemma depF_val_mem {Kc E : Type*} [Field Kc] [Field E] [Algebra Kc E] [CharZero Kc] [CharZero E]
    (M : IntermediateField Kc E) (x : E) (ρ : UE → E) (hx : x ∈ M) :
    ∀ t : UE, (∀ s ∈ t.nodes, ρ s ∈ M) → UE.val x ρ t ∈ M
  | .x, _ => hx
  | .cst q, _ => depF_rat_mem M q
  | .add a b, h => add_mem
      (depF_val_mem M x ρ hx a fun s hs ↦ h s (List.mem_append_left _ hs))
      (depF_val_mem M x ρ hx b fun s hs ↦ h s (List.mem_append_right _ hs))
  | .mul a b, h => mul_mem
      (depF_val_mem M x ρ hx a fun s hs ↦ h s (List.mem_append_left _ hs))
      (depF_val_mem M x ρ hx b fun s hs ↦ h s (List.mem_append_right _ hs))
  | .neg a, h => neg_mem (depF_val_mem M x ρ hx a h)
  | .inv a, h => inv_mem (depF_val_mem M x ρ hx a h)
  | .root k a, h => h (.root k a) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .exp a, h => h (.exp a) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .log a, h => h (.log a) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | .atan a, h => h (.atan a) (List.mem_append_right _ (List.mem_singleton.mpr rfl))

/-- Logarithm of a nonzero product of integer powers in any differential field:
`(∏ θᵢ^{uᵢ})′ = (∑ uᵢ (θᵢ′ / θᵢ)) · (∏ θᵢ^{uᵢ})`. -/
lemma depF_wprod_deriv {E : Type*} [Field E] [CharZero E] [Differential E] :
    ∀ (l : List (E × ℤ)), (∀ p ∈ l, p.1 ≠ 0) →
      ((l.map fun p ↦ p.1 ^ p.2).prod ≠ 0) ∧
      ((l.map fun p ↦ p.1 ^ p.2).prod)′ =
        (l.map fun p ↦ (p.2 : E) * (p.1′ / p.1)).sum * (l.map fun p ↦ p.1 ^ p.2).prod
  | [], _ => ⟨by simp, by simp [Derivation.map_one_eq_zero]⟩
  | (θ, u) :: rest, hne => by
    have hθ0 : θ ≠ 0 := hne (θ, u) List.mem_cons_self
    obtain ⟨hp0, hp'⟩ := depF_wprod_deriv rest (fun p hp ↦ hne p (List.mem_cons_of_mem _ hp))
    have hpow0 : θ ^ u ≠ 0 := zpow_ne_zero u hθ0
    have hpow' : (θ ^ u)′ = (u : E) * (θ′ / θ) * θ ^ u := by
      cases u with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
        rw [Derivation.leibniz_pow]
        simp only [nsmul_eq_mul, smul_eq_mul]
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hsplit : θ ^ n = θ * θ ^ (n - 1) := by
            cases n with
            | zero => contradiction
            | succ m => simp [pow_succ']
          rw [hsplit]; field_simp
      | negSucc n =>
        simp only [zpow_negSucc, Int.cast_negSucc]
        have hd0 : θ ^ (n + 1) ≠ 0 := pow_ne_zero _ hθ0
        have h1 : (θ ^ (n + 1) * (θ ^ (n + 1))⁻¹)′ = 0 := by
          rw [mul_inv_cancel₀ hd0, Derivation.map_one_eq_zero]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow] at h1
        simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel] at h1
        have hinv' : ((θ ^ (n + 1))⁻¹)′ =
            -(((n + 1 : ℕ) : E) * θ ^ n * θ′ * (θ ^ (n + 1))⁻¹) / θ ^ (n + 1) := by
          rw [eq_div_iff hd0]; linear_combination h1
        rw [hinv']
        have hsplit : θ ^ (n + 1) = θ ^ n * θ := pow_succ _ _
        push_cast; field_simp; rw [hsplit]; ring
    refine ⟨by simp only [List.map_cons, List.prod_cons]; exact mul_ne_zero hpow0 hp0, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hpow', hp']
    ring

/-! ### Core substitution engine `NodeMapPlan` -/

/-- Simultaneous replacement of exponential nodes `.exp aᵢ` by terms `tᵢ` built over existing
kept nodes and a list `newNodes` of newly introduced nodes. -/
structure NodeMapPlan where
  items : List (UE × UE)
  newNodes : List UE
  deriving DecidableEq, Repr

namespace NodeMapPlan

def findT (P : NodeMapPlan) (a : UE) : Option UE :=
  (P.items.find? fun it ↦ decide (it.1 = a)).map Prod.snd

def kept (P : NodeMapPlan) : UE → Bool
  | .exp a => (P.findT a).isNone
  | _ => true

def sub (P : NodeMapPlan) : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a c => .add (P.sub a) (P.sub c)
  | .mul a c => .mul (P.sub a) (P.sub c)
  | .neg a => .neg (P.sub a)
  | .inv a => .inv (P.sub a)
  | .root n a => .root n (P.sub a)
  | .exp a =>
    match P.findT a with
    | some t => t
    | none => .exp (P.sub a)
  | .log a => .log (P.sub a)
  | .atan a => .atan (P.sub a)

def ok (P : NodeMapPlan) (e : UE) : Bool :=
  let keptNodes := e.nodes.eraseDups.filter P.kept
  let e' := P.sub e
  !P.items.isEmpty &&
  P.items.all (fun it ↦
    decide (UE.exp it.1 ∈ e.nodes) &&
    decide (P.findT it.1 = some it.2) &&
    it.2.nodes.all (fun m ↦
      (decide (m ∈ P.newNodes) || keptNodes.any (fun n ↦ decide (P.sub n = m))) &&
      decide (m ∈ e'.nodes))) &&
  P.newNodes.all (fun m ↦
    decide (m ∈ e'.nodes) &&
    keptNodes.all (fun n ↦ decide (P.sub n ≠ m))) &&
  keptNodes.all (fun n ↦
    decide (P.sub n ∈ e'.nodes) &&
    match n, P.sub n with
    | .log a, .log (.cst c) => !decide (c ≠ 1) || decide (a = .cst c)
    | _, _ => true) &&
  keptNodes.all (fun n₁ ↦ keptNodes.all fun n₂ ↦
    !decide (P.sub n₁ = P.sub n₂) || decide (n₁ = n₂))

noncomputable def rho {E : Type*} [Field E] (P : NodeMapPlan) (e : UE) (ρ ν : UE → E)
    (m : UE) : E :=
  if m ∈ P.newNodes then ν m
  else match (e.nodes.eraseDups.filter P.kept).find? (fun n ↦ decide (P.sub n = m)) with
    | some n => ρ n
    | none => 0

lemma sub_id_of_kept (P : NodeMapPlan) :
    ∀ t : UE, (∀ s ∈ t.nodes, P.kept s = true) → P.sub t = t
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a c, h => by
    simp only [sub, sub_id_of_kept P a (fun s hs ↦ h s (List.mem_append_left _ hs)),
      sub_id_of_kept P c (fun s hs ↦ h s (List.mem_append_right _ hs))]
  | .mul a c, h => by
    simp only [sub, sub_id_of_kept P a (fun s hs ↦ h s (List.mem_append_left _ hs)),
      sub_id_of_kept P c (fun s hs ↦ h s (List.mem_append_right _ hs))]
  | .neg a, h => by simp only [sub, sub_id_of_kept P a h]
  | .inv a, h => by simp only [sub, sub_id_of_kept P a h]
  | .root n a, h => by
    simp only [sub, sub_id_of_kept P a (fun s hs ↦ h s (List.mem_append_left _ hs))]
  | .exp a, h => by
    have hk := h (.exp a) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    simp only [kept, Option.isNone_iff_eq_none] at hk
    simp only [sub, hk, sub_id_of_kept P a (fun s hs ↦ h s (List.mem_append_left _ hs))]
  | .log a, h => by
    simp only [sub, sub_id_of_kept P a (fun s hs ↦ h s (List.mem_append_left _ hs))]
  | .atan a, h => by
    simp only [sub, sub_id_of_kept P a (fun s hs ↦ h s (List.mem_append_left _ hs))]

lemma sub_nodes_cls (P : NodeMapPlan) (e : UE)
    (htNodes : ∀ a t, P.findT a = some t → ∀ m ∈ t.nodes,
      m ∈ P.newNodes ∨ ∃ n ∈ e.nodes, P.kept n = true ∧ P.sub n = m) :
    ∀ u : UE, (∀ s ∈ u.nodes, s ∈ e.nodes) → ∀ m ∈ (P.sub u).nodes,
      m ∈ P.newNodes ∨ ∃ n ∈ e.nodes, P.kept n = true ∧ P.sub n = m
  | .x, _, _, hm => by simp [sub, nodes] at hm
  | .cst _, _, _, hm => by simp [sub, nodes] at hm
  | .add a c, hu, m, hm => by
    simp only [sub, nodes, List.mem_append] at hm
    rcases hm with hm | hm
    · exact sub_nodes_cls P e htNodes a (fun s hs ↦ hu s (List.mem_append_left _ hs)) m hm
    · exact sub_nodes_cls P e htNodes c (fun s hs ↦ hu s (List.mem_append_right _ hs)) m hm
  | .mul a c, hu, m, hm => by
    simp only [sub, nodes, List.mem_append] at hm
    rcases hm with hm | hm
    · exact sub_nodes_cls P e htNodes a (fun s hs ↦ hu s (List.mem_append_left _ hs)) m hm
    · exact sub_nodes_cls P e htNodes c (fun s hs ↦ hu s (List.mem_append_right _ hs)) m hm
  | .neg a, hu, m, hm => sub_nodes_cls P e htNodes a hu m hm
  | .inv a, hu, m, hm => sub_nodes_cls P e htNodes a hu m hm
  | .root k a, hu, m, hm => by
    simp only [sub, nodes, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact sub_nodes_cls P e htNodes a (fun s hs ↦ hu s (List.mem_append_left _ hs)) m hm
    · exact Or.inr ⟨.root k a, hu _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
        rfl, rfl⟩
  | .log a, hu, m, hm => by
    simp only [sub, nodes, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact sub_nodes_cls P e htNodes a (fun s hs ↦ hu s (List.mem_append_left _ hs)) m hm
    · exact Or.inr ⟨.log a, hu _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
        rfl, rfl⟩
  | .atan a, hu, m, hm => by
    simp only [sub, nodes, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact sub_nodes_cls P e htNodes a (fun s hs ↦ hu s (List.mem_append_left _ hs)) m hm
    · exact Or.inr ⟨.atan a, hu _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
        rfl, rfl⟩
  | .exp a, hu, m, hm => by
    simp only [sub] at hm
    cases hft : P.findT a with
    | some t =>
      rw [hft] at hm
      exact htNodes a t hft m hm
    | none =>
      rw [hft] at hm
      simp only [nodes, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact sub_nodes_cls P e htNodes a (fun s hs ↦ hu s (List.mem_append_left _ hs)) m hm
      · exact Or.inr ⟨.exp a, hu _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
          by simp [kept, hft], by simp [sub, hft]⟩

set_option maxHeartbeats 3200000 in
theorem sound {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (P : NodeMapPlan) (e : UE) (hok : P.ok e = true)
    (x : E) (ρ ν : UE → E) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (_hνGen : ∀ m ∈ P.newNodes, ν m ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})))
    (hνRoot : ∀ k b, UE.root k b ∈ P.newNodes → ν (.root k b) ^ k = UE.val x (P.rho e ρ ν) b)
    (hνExp : ∀ b, UE.exp b ∈ P.newNodes →
      (ν (.exp b))′ = (UE.val x (P.rho e ρ ν) b)′ * ν (.exp b) ∧ ν (.exp b) ≠ 0)
    (hνLog : ∀ b, UE.log b ∈ P.newNodes →
      (ν (.log b))′ = (UE.val x (P.rho e ρ ν) b)′ / UE.val x (P.rho e ρ ν) b ∧
      UE.val x (P.rho e ρ ν) b ≠ 0)
    (hνAtan : ∀ b, UE.atan b ∈ P.newNodes →
      (ν (.atan b))′ = (UE.val x (P.rho e ρ ν) b)′ / (1 + UE.val x (P.rho e ρ ν) b ^ 2) ∧
      1 + UE.val x (P.rho e ρ ν) b ^ 2 ≠ 0)
    (hνLogC : ∀ c, UE.log (.cst c) ∈ P.newNodes → c ≠ 1 →
      ∀ Q : ℚ[X], Q ≠ 0 → Q.eval₂ (algebraMap ℚ E) (ν (.log (.cst c))) ≠ 0)
    (hItemsVal : ∀ it ∈ P.items, UE.val x (P.rho e ρ ν) it.2 = ρ (.exp it.1)) :
    Realizes x (P.rho e ρ ν) (P.sub e) ∧
      Gen Kc x (P.rho e ρ ν) (P.sub e) ∧
      UE.val x (P.rho e ρ ν) (P.sub e) = UE.val x ρ e := by
  classical
  simp only [ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at hok
  obtain ⟨⟨⟨⟨_, hitOK⟩, hnewOK⟩, hkeptOK⟩, hinjOK⟩ := hok
  set kns := e.nodes.eraseDups.filter P.kept with hkns
  have hmem_kns : ∀ n, n ∈ kns ↔ n ∈ e.nodes ∧ P.kept n = true := fun n ↦ by
    rw [hkns, List.mem_filter, List.mem_eraseDups]
  have hfindT_mem : ∀ a t, P.findT a = some t → (a, t) ∈ P.items := fun a t hft ↦ by
    unfold findT at hft
    obtain ⟨it, hit, rfl⟩ := Option.map_eq_some_iff.mp hft
    have heq := of_decide_eq_true
      (List.find?_some (p := fun it : UE × UE ↦ decide (it.1 = a)) hit)
    rw [← heq]; exact List.mem_of_find?_eq_some hit
  have hrho_new : ∀ m ∈ P.newNodes, P.rho e ρ ν m = ν m := fun m hm ↦ by
    simp [rho, hm]
  have hrho_kept : ∀ n ∈ e.nodes, P.kept n = true → P.rho e ρ ν (P.sub n) = ρ n :=
    fun n hn hk ↦ by
      have hnk : n ∈ kns := (hmem_kns n).mpr ⟨hn, hk⟩
      have hnotnew : P.sub n ∉ P.newNodes := fun hm ↦ (hnewOK _ hm).2 n hnk rfl
      unfold rho
      simp only [hnotnew, ↓reduceIte]
      have hfs : (kns.find? (fun s ↦ decide (P.sub s = P.sub n))).isSome := by
        rw [List.find?_isSome]; exact ⟨n, hnk, by simp⟩
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hfs
      rw [hs]
      have hsm := List.mem_of_find?_eq_some hs
      have hse := of_decide_eq_true (List.find?_some (p := fun s ↦ decide (P.sub s = P.sub n)) hs)
      have hsn := (hinjOK s hsm n hnk).resolve_left (not_not.mpr hse)
      rw [hsn]
  have hval : ∀ u : UE, (∀ s ∈ u.nodes, s ∈ e.nodes) →
      UE.val x (P.rho e ρ ν) (P.sub u) = UE.val x ρ u := by
    intro u
    induction u with
    | x => intro _; rfl
    | cst _ => intro _; rfl
    | add a c iha ihc =>
      intro hu; simp only [sub, UE.val,
        iha (fun s hs ↦ hu s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hu s (List.mem_append_right _ hs))]
    | mul a c iha ihc =>
      intro hu; simp only [sub, UE.val,
        iha (fun s hs ↦ hu s (List.mem_append_left _ hs)),
        ihc (fun s hs ↦ hu s (List.mem_append_right _ hs))]
    | neg a iha => intro hu; simp only [sub, UE.val, iha hu]
    | inv a iha => intro hu; simp only [sub, UE.val, iha hu]
    | root k a _ =>
      intro hu
      have hm := hu _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      exact hrho_kept (.root k a) hm rfl
    | log a _ =>
      intro hu
      have hm := hu _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      exact hrho_kept (.log a) hm rfl
    | atan a _ =>
      intro hu
      have hm := hu _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      exact hrho_kept (.atan a) hm rfl
    | exp a _ =>
      intro hu
      have hm := hu _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      cases hft : P.findT a with
      | some t =>
        simp only [sub, hft]
        exact hItemsVal (a, t) (hfindT_mem a t hft)
      | none =>
        have hrk := hrho_kept (.exp a) hm (by simp [kept, hft])
        simpa only [sub, hft, UE.val] using hrk
  have htNodes : ∀ a t, P.findT a = some t → ∀ m ∈ t.nodes,
      m ∈ P.newNodes ∨ ∃ n ∈ e.nodes, P.kept n = true ∧ P.sub n = m := by
    intro a t hft m hm
    have hit := hitOK (a, t) (hfindT_mem a t hft)
    rcases (hit.2 m hm).1 with hnew | ⟨n, hnk, hsubn⟩
    · exact Or.inl hnew
    · exact Or.inr ⟨n, ((hmem_kns n).mp hnk).1, ((hmem_kns n).mp hnk).2, hsubn⟩
  have hcls := sub_nodes_cls P e htNodes e (fun _ hs ↦ hs)
  have hR' : Realizes x (P.rho e ρ ν) (P.sub e) := by
    refine ⟨fun k b' hm ↦ ?_, fun b' hm ↦ ?_, fun b' hm ↦ ?_, fun b' hm ↦ ?_,
      fun c hm hc1 Q hQ ↦ ?_⟩
    · rcases hcls _ hm with hnew | ⟨n, hn, hk, hsubn⟩
      · rw [hrho_new _ hnew]; exact hνRoot k b' hnew
      · cases n <;> simp only [kept, sub] at hk hsubn <;> try cases hsubn
        · rename_i a₀
          rw [show P.rho e ρ ν (.root k (P.sub a₀)) = ρ (.root k a₀) from
            hrho_kept (.root k a₀) hn rfl,
            hval a₀ (fun s hs ↦ depF_nodes_sub e (.root k a₀) hn s (List.mem_append_left _ hs))]
          exact hR.1 k a₀ hn
        · rename_i a₀
          rw [Option.isNone_iff_eq_none.mp hk] at hsubn; cases hsubn
    · rcases hcls _ hm with hnew | ⟨n, hn, hk, hsubn⟩
      · rw [hrho_new _ hnew]; exact hνExp b' hnew
      · cases n <;> simp only [kept, sub] at hk hsubn <;> try cases hsubn
        rename_i a₀
        have hft0 := Option.isNone_iff_eq_none.mp hk
        rw [hft0] at hsubn
        cases hsubn
        have hrk : P.rho e ρ ν (.exp (P.sub a₀)) = ρ (.exp a₀) := by
          simpa [sub, hft0] using hrho_kept (.exp a₀) hn hk
        rw [hrk, hval a₀ (fun s hs ↦ depF_nodes_sub e (.exp a₀) hn s (List.mem_append_left _ hs))]
        exact hR.2.1 a₀ hn
    · rcases hcls _ hm with hnew | ⟨n, hn, hk, hsubn⟩
      · rw [hrho_new _ hnew]; exact hνLog b' hnew
      · cases n <;> simp only [kept, sub] at hk hsubn <;> try cases hsubn
        · rename_i a₀
          rw [Option.isNone_iff_eq_none.mp hk] at hsubn; cases hsubn
        · rename_i a₀
          rw [show P.rho e ρ ν (.log (P.sub a₀)) = ρ (.log a₀) from hrho_kept (.log a₀) hn rfl,
            hval a₀ (fun s hs ↦ depF_nodes_sub e (.log a₀) hn s (List.mem_append_left _ hs))]
          exact hR.2.2.1 a₀ hn
    · rcases hcls _ hm with hnew | ⟨n, hn, hk, hsubn⟩
      · rw [hrho_new _ hnew]; exact hνAtan b' hnew
      · cases n <;> simp only [kept, sub] at hk hsubn <;> try cases hsubn
        · rename_i a₀
          rw [Option.isNone_iff_eq_none.mp hk] at hsubn; cases hsubn
        · rename_i a₀
          rw [show P.rho e ρ ν (.atan (P.sub a₀)) = ρ (.atan a₀) from hrho_kept (.atan a₀) hn rfl,
            hval a₀ (fun s hs ↦ depF_nodes_sub e (.atan a₀) hn s (List.mem_append_left _ hs))]
          exact hR.2.2.2.1 a₀ hn
    · rcases hcls _ hm with hnew | ⟨n, hn, hk, hsubn⟩
      · rw [hrho_new _ hnew]; exact hνLogC c hnew hc1 Q hQ
      · cases n <;> simp only [kept, sub] at hk hsubn <;> try cases hsubn
        · rename_i a₀
          rw [Option.isNone_iff_eq_none.mp hk] at hsubn; cases hsubn
        · rename_i a₀
          injection hsubn with hsub0
          have hnk : UE.log a₀ ∈ kns := (hmem_kns _).mpr ⟨hn, rfl⟩
          have hkc := (hkeptOK _ hnk).2
          dsimp only [sub] at hkc
          rw [hsub0] at hkc
          have ha0 : a₀ = .cst c := by simpa [hc1] using hkc
          subst ha0
          rw [show P.rho e ρ ν (.log (.cst c)) = ρ (.log (.cst c)) from by
            simpa [sub] using hrho_kept (.log (.cst c)) hn rfl]
          exact hR.2.2.2.2 c hn hc1 Q hQ
  have hG' : Gen Kc x (P.rho e ρ ν) (P.sub e) := by
    intro z
    set M' := adjoin Kc (insert x (P.rho e ρ ν '' {s | s ∈ (P.sub e).nodes}))
    have hxM' : x ∈ M' := subset_adjoin Kc _ (Or.inl rfl)
    have hnM' : ∀ s ∈ (P.sub e).nodes, P.rho e ρ ν s ∈ M' :=
      fun s hs ↦ subset_adjoin Kc _ (Or.inr ⟨s, hs, rfl⟩)
    have hle : adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})) ≤ M' := by
      rw [adjoin_le_iff]
      rintro w (hwx | ⟨s, hs, rfl⟩)
      · rw [hwx]; exact hxM'
      · cases hks : P.kept s with
        | true =>
          have hsk : s ∈ kns := (hmem_kns s).mpr ⟨hs, hks⟩
          rw [← hrho_kept s hs hks]
          exact hnM' _ (hkeptOK s hsk).1
        | false =>
          cases s with
          | exp a =>
            simp only [kept, Bool.eq_false_iff, ne_eq, Option.isNone_iff_eq_none] at hks
            obtain ⟨t, hft⟩ := Option.ne_none_iff_exists'.mp hks
            have hit := hfindT_mem a t hft
            rw [← hItemsVal (a, t) hit]
            exact depF_val_mem M' x (P.rho e ρ ν) hxM' t fun m hm ↦
              hnM' m ((hitOK (a, t) hit).2 m hm).2
          | _ => simp [kept] at hks
    exact hle (hG z)
  exact ⟨hR', hG', hval e (fun _ hs ↦ hs)⟩

lemma rho_kept {E : Type*} [Field E] (P : NodeMapPlan) (e : UE) (hok : P.ok e = true)
    (ρ ν : UE → E) :
    ∀ n ∈ e.nodes, P.kept n = true → P.rho e ρ ν (P.sub n) = ρ n := by
  classical
  simp only [ok, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hok
  obtain ⟨⟨⟨⟨_, _⟩, hnewOK⟩, _⟩, hinjOK⟩ := hok
  intro n hn hk
  have hnk : n ∈ e.nodes.eraseDups.filter P.kept := by
    rw [List.mem_filter, List.mem_eraseDups]; exact ⟨hn, hk⟩
  have hnotnew : P.sub n ∉ P.newNodes := fun hm ↦ (hnewOK _ hm).2 n hnk rfl
  unfold rho
  simp only [hnotnew, ↓reduceIte]
  have hfs : ((e.nodes.eraseDups.filter P.kept).find?
      (fun s ↦ decide (P.sub s = P.sub n))).isSome := by
    rw [List.find?_isSome]; exact ⟨n, hnk, by simp⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hfs
  rw [hs]
  have hsm := List.mem_of_find?_eq_some hs
  have hse := of_decide_eq_true (List.find?_some (p := fun s ↦ decide (P.sub s = P.sub n)) hs)
  rw [(hinjOK s hsm n hnk).resolve_left (not_not.mpr hse)]

lemma val_kept {E : Type*} [Field E] (P : NodeMapPlan) (e : UE) (hok : P.ok e = true)
    (x : E) (ρ ν : UE → E) :
    ∀ u : UE, (∀ s ∈ u.nodes, s ∈ e.nodes ∧ P.kept s = true) →
      UE.val x (P.rho e ρ ν) u = UE.val x ρ u
  | .x, _ => rfl
  | .cst _, _ => rfl
  | .add a c, hu => by
    simp only [UE.val, val_kept P e hok x ρ ν a (fun s hs ↦ hu s (List.mem_append_left _ hs)),
      val_kept P e hok x ρ ν c (fun s hs ↦ hu s (List.mem_append_right _ hs))]
  | .mul a c, hu => by
    simp only [UE.val, val_kept P e hok x ρ ν a (fun s hs ↦ hu s (List.mem_append_left _ hs)),
      val_kept P e hok x ρ ν c (fun s hs ↦ hu s (List.mem_append_right _ hs))]
  | .neg a, hu => by simp only [UE.val, val_kept P e hok x ρ ν a hu]
  | .inv a, hu => by simp only [UE.val, val_kept P e hok x ρ ν a hu]
  | .root k a, hu => by
    have hm := hu (.root k a) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have h1 := P.rho_kept e hok ρ ν (.root k a) hm.1 hm.2
    rwa [P.sub_id_of_kept (.root k a) fun s hs ↦ (hu s hs).2] at h1
  | .exp a, hu => by
    have hm := hu (.exp a) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have h1 := P.rho_kept e hok ρ ν (.exp a) hm.1 hm.2
    rwa [P.sub_id_of_kept (.exp a) fun s hs ↦ (hu s hs).2] at h1
  | .log a, hu => by
    have hm := hu (.log a) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have h1 := P.rho_kept e hok ρ ν (.log a) hm.1 hm.2
    rwa [P.sub_id_of_kept (.log a) fun s hs ↦ (hu s hs).2] at h1
  | .atan a, hu => by
    have hm := hu (.atan a) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    have h1 := P.rho_kept e hok ρ ν (.atan a) hm.1 hm.2
    rwa [P.sub_id_of_kept (.atan a) fun s hs ↦ (hu s hs).2] at h1

end NodeMapPlan

/-! ### Part 1: General proportional dependent exponentials (`normDepRun`, `gdepRun`, `UOKF`) -/

/-- Run any `UOK` decider `D` after `CompleteDep`'s `normDep`. -/
def normDepRun (D : UE → Option Bool) (e : UE) : Option Bool :=
  if depOK e then D (normDep e) else none

theorem normDepRun_okF (D : UE → Option Bool) (hD : UOK D) : UOKF (normDepRun D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hRF hG
  unfold normDepRun at h
  split_ifs at h with hd
  obtain ⟨ρ', hR', hG', hval⟩ := normDep_spec e hd x ρ hRF hG
  have key := hD (normDep e) ans h K' F' hC hconst x ρ' hx hR' hG'
  rwa [hval] at key

/-- Plan for proportional dependent exponentials `exp(aᵢ) = (exp b)^{kᵢ}` (`aᵢ = kᵢ b` in
`REL.zeroNF`, `∑ uᵢ kᵢ = 1`, for arbitrary `b : UE`). -/
structure GDepPlan where
  b : UE
  items : List (UE × ℤ × ℤ)
  deriving DecidableEq, Repr

def GDepPlan.toNodeMap (P : GDepPlan) : NodeMapPlan :=
  { items := P.items.map fun it ↦ (it.1, depPowZU (.exp P.b) it.2.1)
    newNodes := [.exp P.b] }

def GDepPlan.ok (P : GDepPlan) (e : UE) : Bool :=
  let nm := P.toNodeMap
  nm.ok e &&
  decide ((P.items.map fun it ↦ it.2.2 * it.2.1).sum = 1) &&
  P.b.nodes.all (fun s ↦ decide (s ∈ e.nodes) && nm.kept s) &&
  P.items.all (fun it ↦
    decide (it.2.1 ≠ 0) &&
    decide (UE.exp it.1 ∈ e.nodes) &&
    REL.zeroNF e (.add it.1 (.neg (.mul (.cst (it.2.1 : ℚ)) P.b))))

def gdepRun (D : UE → Option Bool) (P : GDepPlan) (e : UE) : Option Bool :=
  if P.ok e then D (P.toNodeMap.sub e) else none

set_option maxHeartbeats 3200000 in
theorem gdepRun_okF (D : UE → Option Bool) (hD : UOK D) (P : GDepPlan) :
    UOKF (gdepRun D P) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hRF hG
  unfold gdepRun at h
  split_ifs at h with hok
  simp only [GDepPlan.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hnm, hbez⟩, hbNodes⟩, hitChk⟩ := hok
  set nm := P.toNodeMap
  set v : F' := (P.items.map fun it ↦ ρ (.exp it.1) ^ it.2.2).prod
  let ν : UE → F' := fun m ↦ if m = .exp P.b then v else 0
  have hit_ne : ∀ p ∈ P.items.map (fun it ↦ (ρ (.exp it.1), it.2.2)), p.1 ≠ 0 := by
    intro p hp
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
    exact (hRF.1.2.1 it.1 (hitChk it hit).1.2).2
  have hwd := depF_wprod_deriv (P.items.map fun it ↦ (ρ (.exp it.1), it.2.2)) hit_ne
  simp only [List.map_map, Function.comp_def] at hwd
  have hv0 : v ≠ 0 := hwd.1
  have hit_val : ∀ it ∈ P.items, UE.val x ρ it.1 = (it.2.1 : F') * UE.val x ρ P.b := by
    intro it hit
    have hz := REL.zeroNF_val x ρ e _ hRF.1 hx (hitChk it hit).2
    simp only [UE.val, Rat.cast_intCast] at hz
    linear_combination hz
  have hv' : v′ = (UE.val x ρ P.b)′ * v := by
    have hsum : (P.items.map fun it ↦ (it.2.2 : F') * ((ρ (.exp it.1))′ / ρ (.exp it.1))).sum =
        (UE.val x ρ P.b)′ := by
      have heq : (P.items.map fun it ↦ (it.2.2 : F') * ((ρ (.exp it.1))′ / ρ (.exp it.1))) =
          P.items.map fun it ↦ ((it.2.2 * it.2.1 : ℤ) : F') * (UE.val x ρ P.b)′ := by
        refine List.map_congr_left fun it hit ↦ ?_
        obtain ⟨hd1, hd2⟩ := hRF.1.2.1 it.1 (hitChk it hit).1.2
        rw [hd1, mul_div_cancel_right₀ _ hd2, hit_val it hit, Derivation.leibniz,
          smul_eq_mul, smul_eq_mul, depF_deriv_intCast, mul_zero, add_zero]
        push_cast; ring
      rw [heq]
      have hpull : ∀ l : List (UE × ℤ × ℤ),
          (l.map fun it ↦ ((it.2.2 * it.2.1 : ℤ) : F') * (UE.val x ρ P.b)′).sum =
            (((l.map fun it ↦ it.2.2 * it.2.1).sum : ℤ) : F') * (UE.val x ρ P.b)′ := by
        intro l
        induction l with
        | nil => simp
        | cons it rest ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
      rw [hpull, hbez]; simp
    exact hwd.2.trans (by rw [hsum])
  have hvk : ∀ it ∈ P.items, v ^ it.2.1 = ρ (.exp it.1) := by
    intro it₀ hit₀
    have hpow_prod : ∀ l : List (UE × ℤ × ℤ),
        (∀ it ∈ l, ρ (.exp it.1) ^ it₀.2.1 = ρ (.exp it₀.1) ^ it.2.1) →
        ((l.map fun it ↦ ρ (.exp it.1) ^ it.2.2).prod) ^ it₀.2.1 =
          ρ (.exp it₀.1) ^ (l.map fun it ↦ it.2.2 * it.2.1).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons it rest ih =>
        intro hrel
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [mul_zpow, ih (fun j hj ↦ hrel j (List.mem_cons_of_mem _ hj)),
          ← zpow_mul, mul_comm it.2.2 it₀.2.1, zpow_mul, hrel it List.mem_cons_self,
          ← zpow_mul, mul_comm it.2.1 it.2.2,
          zpow_add₀ (hRF.1.2.1 it₀.1 (hitChk it₀ hit₀).1.2).2]
    have h1 := hpow_prod P.items fun it hit ↦
      hRF.2.1 it.1 it₀.1 (hitChk it hit).1.2 (hitChk it₀ hit₀).1.2 it₀.2.1 it.2.1 (by
        rw [hit_val it hit, hit_val it₀ hit₀]; ring)
    rw [hbez, zpow_one] at h1
    exact h1
  have hval_b : UE.val x (nm.rho e ρ ν) P.b = UE.val x ρ P.b :=
    nm.val_kept e hnm x ρ ν P.b hbNodes
  have hrho_expb : nm.rho e ρ ν (.exp P.b) = v := by
    simp [NodeMapPlan.rho, nm, GDepPlan.toNodeMap, ν]
  obtain ⟨hR', hG', hve⟩ := nm.sound e hnm x ρ ν hRF.1 hG
    (fun m hm ↦ by
      simp only [nm, GDepPlan.toNodeMap, List.mem_singleton] at hm
      subst hm; simp only [ν, ↓reduceIte]
      have hprod : ∀ l : List (UE × ℤ × ℤ),
          (∀ it ∈ l, UE.exp it.1 ∈ e.nodes) →
          (l.map fun it ↦ ρ (.exp it.1) ^ it.2.2).prod ∈
            adjoin K' (insert x (ρ '' {s | s ∈ e.nodes})) := by
        intro l
        induction l with
        | nil => intro _; exact one_mem _
        | cons it rest ih =>
          intro hmem
          have hm1 : ρ (.exp it.1) ∈ adjoin K' (insert x (ρ '' {s | s ∈ e.nodes})) :=
            subset_adjoin K' _ (Or.inr ⟨_, hmem it List.mem_cons_self, rfl⟩)
          exact mul_mem (zpow_mem hm1 _)
            (ih fun j hj ↦ hmem j (List.mem_cons_of_mem _ hj))
      exact hprod P.items fun it hit ↦ (hitChk it hit).1.2)
    (fun _ _ hm ↦ by simp [nm, GDepPlan.toNodeMap] at hm)
    (fun b' hm ↦ by
      simp only [nm, GDepPlan.toNodeMap, List.mem_singleton] at hm
      injection hm with hbEq; subst hbEq
      simp only [ν, ↓reduceIte, hval_b]
      exact ⟨hv', hv0⟩)
    (fun _ hm ↦ by simp [nm, GDepPlan.toNodeMap] at hm)
    (fun _ hm ↦ by simp [nm, GDepPlan.toNodeMap] at hm)
    (fun _ hm ↦ by simp [nm, GDepPlan.toNodeMap] at hm)
    (fun itPair hitPair ↦ by
      simp only [nm, GDepPlan.toNodeMap, List.mem_map] at hitPair
      obtain ⟨it, hit, rfl⟩ := hitPair
      rw [val_depPowZU _ _ _ _ (hitChk it hit).1.1, UE.val, hrho_expb, hvk it hit])
  have key := hD (nm.sub e) ans h K' F' hC hconst x (nm.rho e ρ ν) hx hR' hG'
  rw [hve] at key
  exact key

/-! ### Extended integer Bézout solver for untrusted planners -/

def depExtGcd : ℕ → ℤ → ℤ → ℤ × ℤ × ℤ
  | 0, a, _ => (a, 1, 0)
  | fuel + 1, a, b =>
    if b = 0 then
      if a ≥ 0 then (a, 1, 0) else (-a, -1, 0)
    else
      let (g, x₁, y₁) := depExtGcd fuel b (a % b)
      (g, y₁, x₁ - (a / b) * y₁)

def depBezoutList : List ℤ → ℤ × List ℤ
  | [] => (0, [])
  | [k] => if k ≥ 0 then (k, [1]) else (-k, [-1])
  | k :: ks =>
    let (g₀, us₀) := depBezoutList ks
    let (g, α, β) := depExtGcd (k.natAbs + g₀.natAbs + 2) k g₀
    (g, α :: us₀.map (β * ·))

/-- Extract `(q, c)` such that `a ≈ q * b + c` (`q, c ∈ ℚ`) via polynomial forms or `XD.linA`. -/
def depAffRel? (e b a : UE) : Option (ℚ × ℚ) :=
  let viaLin : Option (ℚ × ℚ) :=
    match XD.linA b a with
    | some (c, q) => if q ≠ 0 then some (q, c) else none
    | none => none
  let viaPoly : Option (ℚ × ℚ) :=
    match UE.polyOf b, UE.polyOf a with
    | some pb, some pa =>
      let pbT := CPoly.trim pb
      let paT := CPoly.trim pa
      if pbT.length ≥ 2 ∧ paT.length = pbT.length then
        let q := CPoly.lead paT / CPoly.lead pbT
        let c := paT.headD 0 - q * pbT.headD 0
        if q ≠ 0 ∧ CPoly.isZero (CPoly.sub paT (CPoly.add (CPoly.smul q pbT) [c])) then
          some (q, c)
        else none
      else none
    | _, _ => none
  let cand := viaLin.orElse fun _ ↦ viaPoly
  cand.filter fun ⟨q, c⟩ ↦
    REL.zeroNF e (.add a (.neg (.add (.mul (.cst q) b) (.cst c))))

/-- Normalize rational multipliers `[q₁, …, q_r]` around anchor `a₀` (`a₀ = 1 * a₀ + 0`) into a
common base `b` and coprime integer multipliers `[(aᵢ, kᵢ, uᵢ, cᵢ)]` with `∑ uᵢ kᵢ = 1`. -/
def depBuildGroup (a₀ : UE) (raw : List (UE × ℚ × ℚ)) :
    Option (UE × List (UE × ℤ × ℤ × ℚ)) :=
  if raw.length < 2 then none
  else
    let D : ℕ := raw.foldl (fun acc ⟨_, q, _⟩ ↦ Nat.lcm acc q.den) 1
    let ks0 : List ℤ := raw.map fun ⟨_, q, _⟩ ↦ (q * (D : ℚ)).num
    let (g, us) := depBezoutList ks0
    if g ≤ 0 then none
    else
      let scale : ℚ := (g : ℚ) / (D : ℚ)
      let b : UE :=
        match UE.polyOf a₀ with
        | some pa₀ =>
          let c0 := pa₀.headD 0
          let pShift := if raw.any (fun ⟨_, _, c⟩ ↦ c ≠ 0) then CPoly.sub pa₀ [c0] else pa₀
          twPolyUE (CPoly.smul scale pShift)
        | none => if scale = 1 then a₀ else .mul (.cst scale) a₀
      let baseOff : ℚ :=
        match UE.polyOf a₀ with
        | some pa₀ => if raw.any (fun ⟨_, _, c⟩ ↦ c ≠ 0) then pa₀.headD 0 else 0
        | none => 0
      let items := (raw.zip us).map fun ⟨⟨a, q, c⟩, u⟩ ↦
        let k : ℤ := (q * (D : ℚ)).num / g
        (a, k, u, c + q * baseOff)
      some (b, items)

/-- Untrusted planner for `GDepPlan` (proportional dependent exponentials `cᵢ = 0`). -/
def gdepPlan? (e : UE) : Option GDepPlan :=
  let exps := (expNodes e).filterMap fun n ↦ match n with | .exp a => some a | _ => none
  exps.findSome? fun a₀ ↦
    let grp := exps.filterMap fun a ↦
      match depAffRel? e a₀ a with
      | some (q, 0) => some (a, q, (0 : ℚ))
      | _ => none
    match depBuildGroup a₀ grp with
    | some (b, items) =>
      let P : GDepPlan := { b := b, items := items.map fun ⟨a, k, u, _⟩ ↦ (a, k, u) }
      if P.ok e then some P else none
    | none => none

def gdepDecideG (D : UE → Option Bool) (e : UE) : Option Bool :=
  match gdepPlan? e with
  | some P => gdepRun D P e
  | none => none

theorem gdepDecideG_okF (D : UE → Option Bool) (hD : UOK D) : UOKF (gdepDecideG D) := by
  intro e ans h
  unfold gdepDecideG at h
  split at h
  · next P _ => exact gdepRun_okF D hD P e ans h
  · cases h

/-! ### Part 2: Affine-shifted dependent exponentials (`UOK` and `UOKF`) -/

/-- `relCancelRun`: replace `e` by an algebraically equal `e'` (`REL.zeroNF`) whose dropped nodes
are certified elementary steps over `e'` (`zOK`), then call `D e'`. -/
def relCancelRun (D : UE → Option Bool) (e' e : UE) : Option Bool :=
  if e'.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
      REL.zeroNF e (.add e (.neg e')) &&
      zOK e' e.nodes.reverse then
    D e'
  else none

theorem relCancelRun_ok (D : UE → Option Bool) (hD : UOK D) (e' : UE) :
    UOK (relCancelRun D e') := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold relCancelRun at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hsub, hzero⟩, hz⟩ := hchk
  have hveq : UE.val x ρ e = UE.val x ρ e' := by
    have h0 := REL.zeroNF_val x ρ e (.add e (.neg e')) hR hx hzero
    simp only [UE.val] at h0
    linear_combination h0
  set R := e.nodes.reverse
  have hsubPad : ∀ s ∈ (UE.add e' (zsum R)).nodes, s ∈ e.nodes := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h1
    · exact hsub s h1
    · obtain ⟨m, hm, hm'⟩ := zsum_nodes R s h1
      rw [List.mem_reverse] at hm
      exact depF_nodes_sub e m hm s hm'
  have hsupPad : ∀ s ∈ e.nodes, s ∈ (UE.add e' (zsum R)).nodes := by
    intro s hs
    have hsR : s ∈ R := List.mem_reverse.mpr hs
    have hself : s ∈ s.nodes := by
      obtain ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ := mem_nodes_shape e s hs <;>
        simp [nodes]
    exact List.mem_append_right _ (nodes_zsum R s hsR s hself)
  have hRpad : Realizes x ρ (.add e' (zsum R)) := realizes_mono hsubPad hR
  have hGpad : Gen K' x ρ (.add e' (zsum R)) := gen_sub hG hsupPad
  have key := zsum_spec e' ans (fun K'' F'' _ _ _ _ _ _ _ _ hC' hc' x' ρ' hx' hR' hG' ↦
    hD e' ans h K'' F'' hC' hc' x' ρ' hx' hR' hG') R hz K' F' hC hconst x ρ hx hRpad hGpad
  rwa [← hveq] at key

/-- Adjoin an `L`-th root `γ` (`γ^L = ρ(.exp (.cst q))`, `γ′ = 0, γ ≠ 0`) in a finite constant
extension `AdjoinRoot g`, rewriting `.exp (.cst q) ↦ (.exp (.cst q'))^L`. -/
def cstRootLift1 (D : UE → Option Bool) (q q' : ℚ) (L : ℕ) (e : UE) : Option Bool :=
  let d := UE.exp (.cst q)
  let d' := UE.exp (.cst q')
  let t := depPowU d' (L - 1)
  let P : NodeMapPlan := { items := [(UE.cst q, t)], newNodes := [d'] }
  if decide (1 ≤ L) && decide (d ∈ e.nodes) && decide (d' ∉ e.nodes) && decide (q ≠ q') &&
      P.ok e then
    D (P.sub e)
  else none

set_option maxHeartbeats 3200000 in
theorem cstRootLift1_ok (D : UE → Option Bool) (hD : UOK D) (q q' : ℚ) (L : ℕ) :
    UOK (cstRootLift1 D q q' L) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  classical
  unfold cstRootLift1 at h
  dsimp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hL, hdMem⟩, hd'Not⟩, hqq'⟩, hP⟩ := hchk
  obtain ⟨hκ', hκ0⟩ := hR.2.1 (.cst q) hdMem
  rw [UE.val, Differential.deriv_ratCast_L, zero_mul] at hκ'
  set Poly : F'[X] := X ^ L - Polynomial.C (ρ (.exp (.cst q))) with hPoly
  have hPdeg : Poly.natDegree = L := by rw [hPoly]; exact natDegree_X_pow_sub_C
  have hP0 : Poly ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hPdeg; omega
  have hPu : ¬IsUnit Poly := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g, hg, hgP⟩ := WfDvdMonoid.exists_irreducible_factor hPu hP0
  have : Fact (Irreducible g) := ⟨hg⟩
  have : FiniteDimensional F' (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let _ : Differential (AdjoinRoot g) := differentialFiniteDimensional F' (AdjoinRoot g)
  have hDA : DifferentialAlgebra F' (AdjoinRoot g) := differentialAlgebraFiniteDimensional
  have hCZ : CharZero (AdjoinRoot g) :=
    charZero_of_injective_algebraMap (algebraMap F' (AdjoinRoot g)).injective
  set φ : F' →+* AdjoinRoot g := algebraMap F' (AdjoinRoot g)
  set γ : AdjoinRoot g := AdjoinRoot.root g
  have hγPoly : aeval γ Poly = 0 := by
    obtain ⟨w, hw⟩ := hgP
    rw [hw, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hγL : γ ^ L = φ (ρ (.exp (.cst q))) := by
    have e1 : aeval γ Poly = γ ^ L - φ (ρ (.exp (.cst q))) := by
      rw [hPoly, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mp (e1 ▸ hγPoly)
  have hγ0 : γ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega)] at hγL
    exact ((map_ne_zero φ).mpr hκ0) hγL.symm
  have hγ' : γ′ = 0 := by
    have hd := congrArg Differential.deriv hγL
    rw [Derivation.leibniz_pow, deriv_algebraMap, hκ', map_zero] at hd
    simp only [nsmul_eq_mul, smul_eq_mul] at hd
    have hL0 : (L : AdjoinRoot g) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp0 : γ ^ (L - 1) ≠ 0 := pow_ne_zero _ hγ0
    by_contra hne
    have hnz : (L : AdjoinRoot g) * (γ ^ (L - 1) * γ′) ≠ 0 :=
      mul_ne_zero hL0 (mul_ne_zero hp0 hne)
    apply hnz
    linear_combination hd
  set x' : AdjoinRoot g := φ x
  set ρF : UE → AdjoinRoot g := fun n ↦ φ (ρ n)
  have hφd : ∀ z : F', (φ z)′ = φ z′ := fun z ↦ deriv_algebraMap z
  have hx' : x'′ = 1 := by change (φ x)′ = 1; rw [hφd, hx, map_one]
  have hval_φ : ∀ u : UE, UE.val x' ρF u = φ (UE.val x ρ u) := by
    intro u
    induction u with
    | x => rfl
    | cst r => simp [UE.val, map_ratCast]
    | add a b iha ihb => simp [UE.val, iha, ihb]
    | mul a b iha ihb => simp [UE.val, iha, ihb]
    | neg a iha => simp [UE.val, iha]
    | inv a iha => simp [UE.val, iha]
    | _ => rfl
  have hRF' : Realizes x' ρF e := by
    refine ⟨fun k a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_,
      fun c hn hc1 Q hQ ↦ ?_⟩
    · rw [hval_φ, ← map_pow, hR.1 k a hn]
    · obtain ⟨h1, h2⟩ := hR.2.1 a hn
      exact ⟨by change (φ (ρ (.exp a)))′ = _; rw [hval_φ, hφd, hφd, h1, map_mul],
        (map_ne_zero φ).mpr h2⟩
    · obtain ⟨h1, h2⟩ := hR.2.2.1 a hn
      exact ⟨by change (φ (ρ (.log a)))′ = _; rw [hval_φ, hφd, hφd, h1, map_div₀],
        by rw [hval_φ]; exact (map_ne_zero φ).mpr h2⟩
    · obtain ⟨h1, h2⟩ := hR.2.2.2.1 a hn
      refine ⟨by change (φ (ρ (.atan a)))′ = _
                 rw [hval_φ, hφd, hφd, h1, map_div₀, map_add, map_one, map_pow], ?_⟩
      rw [hval_φ]; intro h0; apply h2; apply φ.injective
      rw [map_add, map_one, map_pow, map_zero, h0]
    · have e1 : Q.eval₂ (algebraMap ℚ (AdjoinRoot g)) (φ (ρ (.log (.cst c)))) =
          φ (Q.eval₂ (algebraMap ℚ F') (ρ (.log (.cst c)))) := by
        rw [Polynomial.hom_eval₂]; congr 1
      change Q.eval₂ (algebraMap ℚ (AdjoinRoot g)) (φ (ρ (.log (.cst c)))) ≠ 0
      rw [e1]; exact (map_ne_zero φ).mpr (hR.2.2.2.2 c hn hc1 Q hQ)
  let _ : Differential (constants (AdjoinRoot g)) := ⟨0⟩
  have hDAc : DifferentialAlgebra (constants (AdjoinRoot g)) (AdjoinRoot g) := ⟨fun c ↦ c.2⟩
  have hCc : ∀ c : constants (AdjoinRoot g), c′ = 0 := fun _ ↦ rfl
  have hCZc : CharZero (constants (AdjoinRoot g)) := ⟨fun a b hab ↦ by
    have := congrArg (fun z : constants (AdjoinRoot g) ↦ (z : AdjoinRoot g)) hab
    simpa using this⟩
  have hconstc : ∀ z : AdjoinRoot g, z′ = 0 →
      z ∈ Set.range (algebraMap (constants (AdjoinRoot g)) (AdjoinRoot g)) :=
    fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hGF' : Gen (constants (AdjoinRoot g)) x' ρF e := by
    intro z
    set M := adjoin (constants (AdjoinRoot g)) (insert x' (ρF '' {s | s ∈ e.nodes}))
    have hconstM : ∀ c : AdjoinRoot g, c′ = 0 → c ∈ M := fun c hc ↦ by
      obtain ⟨c', rfl⟩ := hconstc c hc; exact M.algebraMap_mem c'
    let M₀ : IntermediateField K' F' :=
      (M.toSubfield.comap φ).toIntermediateField fun c ↦ by
        change φ (algebraMap K' F' c) ∈ M
        apply hconstM; rw [hφd, deriv_algebraMap, hC c, map_zero, map_zero]
    have hFM : ∀ w : F', φ w ∈ M := fun w ↦ by
      have hle : adjoin K' (insert x (ρ '' {s | s ∈ e.nodes})) ≤ M₀ := by
        rw [adjoin_le_iff]
        rintro v (rfl | ⟨s, hs, rfl⟩)
        · exact subset_adjoin _ _ (Or.inl rfl)
        · exact subset_adjoin _ _ (Or.inr ⟨s, hs, rfl⟩)
      exact hle (hG w)
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq]
    induction Q using Polynomial.induction_on with
    | C c => rw [aeval_C]; exact hFM c
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | monomial k c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      exact mul_mem ih (hconstM γ hγ')
  set P : NodeMapPlan :=
    ({ items := [(UE.cst q, depPowU (.exp (.cst q')) (L - 1))],
       newNodes := [.exp (.cst q')] } : NodeMapPlan)
  let ν : UE → AdjoinRoot g := fun m ↦ if m = .exp (.cst q') then γ else 0
  obtain ⟨hR'', hG'', hve⟩ := P.sound e hP x' ρF ν hRF' hGF'
    (fun m hm ↦ by
      simp only [P, List.mem_singleton] at hm; subst hm
      simp only [ν, ↓reduceIte]
      obtain ⟨c', hc'⟩ := hconstc γ hγ'
      rw [← hc']; exact (adjoin _ _).algebraMap_mem c')
    (fun _ _ hm ↦ by simp [P] at hm)
    (fun b' hm ↦ by
      simp only [P, List.mem_singleton] at hm
      injection hm with hbEq; subst hbEq
      simp only [ν, ↓reduceIte, UE.val, Differential.deriv_ratCast_L, zero_mul]
      exact ⟨hγ', hγ0⟩)
    (fun _ hm ↦ by simp [P] at hm)
    (fun _ hm ↦ by simp [P] at hm)
    (fun _ hm ↦ by simp [P] at hm)
    (fun it hit ↦ by
      simp only [P, List.mem_singleton] at hit
      obtain rfl := hit
      rw [val_depPowU, Nat.sub_add_cancel hL, UE.val]
      change (P.rho e ρF ν (.exp (.cst q'))) ^ L = φ (ρ (.exp (.cst q)))
      have hnew : UE.exp (.cst q') ∈ P.newNodes := by simp [P]
      simp only [NodeMapPlan.rho, hnew, ↓reduceIte, ν]
      exact hγL)
  have key := hD (P.sub e) ans h (constants (AdjoinRoot g)) (AdjoinRoot g) hCc hconstc
    x' (P.rho e ρF ν) hx' hR'' hG''
  rw [hve, hval_φ] at key
  rw [key]
  exact hasElementaryIntegral_elementary_iff (K := AdjoinRoot g)
    isElementaryExtension_of_finiteDimensional (UE.val x ρ e)

def cstRootLiftList (D : UE → Option Bool) : List (ℚ × ℚ × ℕ) → UE → Option Bool
  | [], e => D e
  | (q, q', L) :: rest, e => cstRootLift1 (cstRootLiftList D rest) q q' L e

lemma cstRootLiftList_ok (D : UE → Option Bool) (hD : UOK D) :
    ∀ ls : List (ℚ × ℚ × ℕ), UOK (cstRootLiftList D ls)
  | [] => hD
  | (q, q', L) :: rest => cstRootLift1_ok _ (cstRootLiftList_ok D hD rest) q q' L

/-- Linear combination `∑_l (ks[l] : ℚ) * bs[l]` as a `UE` expression. -/
def depLinCombUE : List ℤ → List UE → UE
  | [], _ => .cst 0
  | _, [] => .cst 0
  | k :: ks, b :: bs =>
    if k = 0 then depLinCombUE ks bs
    else .add (.mul (.cst (k : ℚ)) b) (depLinCombUE ks bs)

/-- Product `∏_l (exp bs[l])^{ks[l]}` as a `UE` expression. -/
def depProdPowUE : List ℤ → List UE → UE
  | [], _ => .cst 1
  | _, [] => .cst 1
  | k :: ks, b :: bs =>
    if k = 0 then depProdPowUE ks bs
    else
      let rest := depProdPowUE ks bs
      let fac := depPowZU (.exp b) k
      if rest = .cst 1 then fac else .mul fac rest

lemma depLinCombUE_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) :
    ∀ (ks : List ℤ) (bs : List UE), ks.length = bs.length →
      UE.val x ρ (depLinCombUE ks bs) =
        ((ks.zip bs).map fun kb ↦ (kb.1 : E) * UE.val x ρ kb.2).sum
  | [], [], _ => by simp [depLinCombUE, UE.val]
  | k :: ks, b :: bs, hlen => by
    have ih := depLinCombUE_val x ρ ks bs (Nat.succ.inj hlen)
    unfold depLinCombUE
    split_ifs with hk0
    · subst hk0; simp [ih]
    · simp only [UE.val, ih, List.zip_cons_cons, List.map_cons, List.sum_cons, Rat.cast_intCast]
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h

lemma depProdPowUE_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) :
    ∀ (ks : List ℤ) (bs : List UE), ks.length = bs.length →
      UE.val x ρ (depProdPowUE ks bs) =
        ((ks.zip bs).map fun kb ↦ ρ (.exp kb.2) ^ kb.1).prod
  | [], [], _ => by simp [depProdPowUE, UE.val]
  | k :: ks, b :: bs, hlen => by
    have ih := depProdPowUE_val x ρ ks bs (Nat.succ.inj hlen)
    unfold depProdPowUE
    by_cases hk0 : k = 0
    · subst hk0; simp [ih]
    · simp only [hk0, ↓reduceIte]
      split_ifs with hrest1
      · rw [hrest1, UE.val, Rat.cast_one] at ih
        simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, ← ih, mul_one,
          val_depPowZU _ _ _ _ hk0, UE.val]
      · simp only [UE.val, val_depPowZU _ _ _ _ hk0, ih, List.zip_cons_cons, List.map_cons,
          List.prod_cons]
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h

/-- Multi-base affine exponential splitting plan:
`aᵢ = ∑_l ksᵢ[l] b_l + cᵢ` (`U · K = I`, `.exp aᵢ ↦ .exp (.cst qᵢ) · ∏_l (.exp b_l)^{ksᵢ[l]}`). -/
structure AffSplitPlan where
  bs : List UE
  uRows : List (List ℤ)
  items : List (UE × List ℤ × ℚ × ℚ)
  deriving DecidableEq, Repr

def AffSplitPlan.toNodeMap (P : AffSplitPlan) : NodeMapPlan :=
  { items := P.items.map fun ⟨a, ks, _, q⟩ ↦
      (a, .mul (.exp (.cst q)) (depProdPowUE ks P.bs))
    newNodes := (P.bs.map UE.exp) ++ (P.items.map fun ⟨_, _, _, q⟩ ↦ UE.exp (.cst q)) }

def AffSplitPlan.ok (P : AffSplitPlan) (e : UE) : Bool :=
  let nm := P.toNodeMap
  let s := P.bs.length
  let r := P.items.length
  nm.ok e &&
  decide (0 < s) && decide (P.uRows.length = s) &&
  decide P.bs.Nodup &&
  decide ((P.items.map fun ⟨_, _, _, q⟩ ↦ q).Nodup) &&
  P.bs.all (fun b ↦ (cval b).isNone && b.nodes.all (fun n ↦ decide (n ∈ e.nodes) && nm.kept n)) &&
  P.uRows.all (fun row ↦ decide (row.length = r)) &&
  (List.range s).all (fun l ↦ (List.range s).all fun l' ↦
    let uRow := P.uRows.getD l []
    let dot : ℤ := ((List.range r).map fun i ↦
      uRow.getD i 0 * (P.items.getD i (.cst 0, [], 0, 0)).2.1.getD l' 0).sum
    decide (dot = if l = l' then 1 else 0)) &&
  P.items.all (fun ⟨a, ks, c, _⟩ ↦
    decide (ks.length = s) &&
    decide (UE.exp a ∈ e.nodes) &&
    REL.zeroNF e (.add a (.neg (.add (depLinCombUE ks P.bs) (.cst c)))))

def affSplitRun (D : UE → Option Bool) (P : AffSplitPlan) (e : UE) : Option Bool :=
  if P.ok e then D (P.toNodeMap.sub e) else none

set_option maxHeartbeats 4800000 in
theorem affSplitRun_ok (D : UE → Option Bool) (hD : UOK D) (P : AffSplitPlan) :
    UOK (affSplitRun D P) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  classical
  unfold affSplitRun at h
  split_ifs at h with hok
  simp only [AffSplitPlan.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnm, hs0⟩, huLen⟩, hbsNodup⟩, hqNodup⟩, hbsChk⟩, huRowLen⟩, hortho⟩, hitChk⟩ :=
    hok
  set nm := P.toNodeMap
  set s := P.bs.length
  set r := P.items.length
  let vOf : ℕ → F' := fun l ↦
    let uRow := P.uRows.getD l []
    ((List.range r).map fun i ↦
      ρ (.exp (P.items.getD i (.cst 0, [], 0, 0)).1) ^ (uRow.getD i 0)).prod
  let vNode : UE → F' := fun b ↦
    match P.bs.idxOf? b with
    | some l => vOf l
    | none => 1
  let kapOf : UE × List ℤ × ℚ × ℚ → F' := fun ⟨a, ks, _, _⟩ ↦
    ρ (.exp a) * ((ks.zip P.bs).map fun kb ↦ (vNode kb.2) ^ (-kb.1)).prod
  let ν : UE → F' := fun m ↦
    match P.bs.find? (fun b ↦ decide (UE.exp b = m)) with
    | some b => vNode b
    | none =>
      match P.items.find? (fun ⟨_, _, _, q⟩ ↦ decide (UE.exp (.cst q) = m)) with
      | some it => kapOf it
      | none => 0
  have hbs_ne_cst : ∀ b ∈ P.bs, ∀ q : ℚ, b ≠ .cst q := by
    intro b hb q hbq
    have hc := (hbsChk b hb).1
    rw [hbq] at hc; simp [cval] at hc
  have hν_expb : ∀ b ∈ P.bs, ν (.exp b) = vNode b := by
    intro b hb
    unfold ν
    have hfs : (P.bs.find? (fun b' ↦ decide (UE.exp b' = UE.exp b))).isSome := by
      rw [List.find?_isSome]; exact ⟨b, hb, by simp⟩
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hfs
    rw [hb']
    have heq := of_decide_eq_true
      (List.find?_some (p := fun b' ↦ decide (UE.exp b' = UE.exp b)) hb')
    injection heq with hbb'; rw [hbb']
  have hν_cst : ∀ it ∈ P.items, ν (.exp (.cst it.2.2.2)) = kapOf it := by
    intro it hit
    unfold ν
    have hnone : P.bs.find? (fun b ↦ decide (UE.exp b = UE.exp (.cst it.2.2.2))) = none := by
      rw [List.find?_eq_none]
      intro b hb hdec
      have heq := of_decide_eq_true hdec
      injection heq with hbc
      exact hbs_ne_cst b hb _ hbc
    rw [hnone]
    have hfs : (P.items.find?
        (fun x : UE × List ℤ × ℚ × ℚ ↦ decide (UE.exp (.cst x.2.2.2) =
          UE.exp (.cst it.2.2.2)))).isSome := by
      rw [List.find?_isSome]; exact ⟨it, hit, by simp⟩
    obtain ⟨it', hit'⟩ := Option.isSome_iff_exists.mp hfs
    rw [hit']
    have hit'm := List.mem_of_find?_eq_some hit'
    have hqeq : it'.2.2.2 = it.2.2.2 := by
      have heq := of_decide_eq_true (List.find?_some
        (p := fun x : UE × List ℤ × ℚ × ℚ ↦
          decide (UE.exp (.cst x.2.2.2) = UE.exp (.cst it.2.2.2))) hit')
      injection heq with h1; injection h1
    have hnod : (P.items.map fun x : UE × List ℤ × ℚ × ℚ ↦ x.2.2.2).Nodup := hqNodup
    obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp hit'm
    obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp hit
    have hm1 : (P.items.map fun x : UE × List ℤ × ℚ × ℚ ↦ x.2.2.2)[i₁]'(by simp [hi₁]) =
        it'.2.2.2 := by simp [hget₁]
    have hm2 : (P.items.map fun x : UE × List ℤ × ℚ × ℚ ↦ x.2.2.2)[i₂]'(by simp [hi₂]) =
        it.2.2.2 := by simp [hget₂]
    have hidx : i₁ = i₂ := hnod.getElem_inj_iff.mp (by rw [hm1, hm2, hqeq])
    subst hidx; rw [← hget₁, ← hget₂]
  have hit_i_mem : ∀ i < r, P.items.getD i (.cst 0, [], 0, 0) ∈ P.items := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hit_val : ∀ it ∈ P.items,
      UE.val x ρ it.1 =
        ((it.2.1.zip P.bs).map fun kb ↦ (kb.1 : F') * UE.val x ρ kb.2).sum + (it.2.2.1 : F') := by
    intro it hit
    have hz := REL.zeroNF_val x ρ e _ hR hx (hitChk it hit).2
    have hlc := depLinCombUE_val x ρ it.2.1 P.bs (hitChk it hit).1.1
    simp only [UE.val] at hz
    rw [hlc] at hz
    linear_combination hz
  have hvOf_prop : ∀ l < s, vOf l ≠ 0 ∧ (vOf l)′ = (UE.val x ρ (P.bs.getD l (.cst 0)))′ * vOf l := by
    intro l hl
    set uRow := P.uRows.getD l []
    have hne : ∀ p ∈ (List.range r).map (fun i ↦
        (ρ (.exp (P.items.getD i (.cst 0, [], 0, 0)).1), uRow.getD i 0)), p.1 ≠ 0 := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hir : i < r := List.mem_range.mp hi
      exact (hR.2.1 _ (hitChk _ (hit_i_mem i hir)).1.2).2
    have hwd := depF_wprod_deriv _ hne
    simp only [List.map_map, Function.comp_def] at hwd
    refine ⟨hwd.1, hwd.2.trans ?_⟩
    congr 1
    have hterm : ∀ i ∈ List.range r,
        (uRow.getD i 0 : F') *
          ((ρ (.exp (P.items.getD i (.cst 0, [], 0, 0)).1))′ /
            ρ (.exp (P.items.getD i (.cst 0, [], 0, 0)).1)) =
        ((List.range s).map fun l' ↦
          ((uRow.getD i 0 * (P.items.getD i (.cst 0, [], 0, 0)).2.1.getD l' 0 : ℤ) : F') *
            (UE.val x ρ (P.bs.getD l' (.cst 0)))′).sum := by
      intro i hi
      have hir := List.mem_range.mp hi
      set it := P.items.getD i (.cst 0, [], 0, 0)
      have hit := hit_i_mem i hir
      obtain ⟨hd1, hd2⟩ := hR.2.1 it.1 (hitChk it hit).1.2
      rw [hd1, mul_div_cancel_right₀ _ hd2, hit_val it hit, map_add, Differential.deriv_ratCast_L,
        add_zero]
      have hzip_eq : (it.2.1.zip P.bs).map (fun kb ↦ (kb.1 : F') * UE.val x ρ kb.2) =
          (List.range s).map fun l' ↦
            (it.2.1.getD l' 0 : F') * UE.val x ρ (P.bs.getD l' (.cst 0)) := by
        have hlen1 := (hitChk it hit).1.1
        refine List.ext_getElem (by simp [hlen1, s]) fun l' h1 h2 ↦ ?_
        simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
        have hl's : l' < s := by simpa [s] using h2
        have hl'k : l' < it.2.1.length := hlen1.symm ▸ hl's
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl'k, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl's, Option.getD_some]
      have hsum_deriv : ∀ ls : List ℕ,
          (((ls.map fun l' ↦ (it.2.1.getD l' 0 : F') *
            UE.val x ρ (P.bs.getD l' (.cst 0))).sum))′ =
          (ls.map fun l' ↦ (it.2.1.getD l' 0 : F') *
            (UE.val x ρ (P.bs.getD l' (.cst 0)))′).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons l' rest ih =>
          simp only [List.map_cons, List.sum_cons, map_add, ih, Derivation.leibniz,
            smul_eq_mul, depF_deriv_intCast, mul_zero, add_zero]
      rw [hzip_eq, hsum_deriv]
      have hmul_sum : ∀ (c : ℤ) (ls : List ℕ),
          (c : F') * (ls.map fun l' ↦ (it.2.1.getD l' 0 : F') *
            (UE.val x ρ (P.bs.getD l' (.cst 0)))′).sum =
          (ls.map fun l' ↦ ((c * it.2.1.getD l' 0 : ℤ) : F') *
            (UE.val x ρ (P.bs.getD l' (.cst 0)))′).sum := by
        intro c ls
        induction ls with
        | nil => simp
        | cons l' rest ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; push_cast; ring
      exact hmul_sum (uRow.getD i 0) (List.range s)
    rw [List.map_congr_left hterm]
    have hswap : ∀ (is : List ℕ) (ls : List ℕ) (f : ℕ → ℕ → F'),
        (is.map fun i ↦ (ls.map fun l' ↦ f i l').sum).sum =
          (ls.map fun l' ↦ (is.map fun i ↦ f i l').sum).sum := by
      intro is ls f
      induction is with
      | nil => simp
      | cons i irest ihi =>
        simp only [List.map_cons, List.sum_cons, ihi]
        clear hterm ihi
        induction ls with
        | nil => simp
        | cons l' lrest ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hswap (List.range r) (List.range s)]
    have hcol : ∀ l' ∈ List.range s,
        ((List.range r).map fun i ↦
          ((uRow.getD i 0 * (P.items.getD i (.cst 0, [], 0, 0)).2.1.getD l' 0 : ℤ) : F') *
            (UE.val x ρ (P.bs.getD l' (.cst 0)))′).sum =
        (if l = l' then (UE.val x ρ (P.bs.getD l (.cst 0)))′ else 0) := by
      intro l' hl'
      have hpull : ∀ is : List ℕ,
          (is.map fun i ↦
            ((uRow.getD i 0 * (P.items.getD i (.cst 0, [], 0, 0)).2.1.getD l' 0 : ℤ) : F') *
              (UE.val x ρ (P.bs.getD l' (.cst 0)))′).sum =
          (((is.map fun i ↦
            uRow.getD i 0 * (P.items.getD i (.cst 0, [], 0, 0)).2.1.getD l' 0).sum : ℤ) : F') *
            (UE.val x ρ (P.bs.getD l' (.cst 0)))′ := by
        intro is
        induction is with
        | nil => simp
        | cons i rest ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
      rw [hpull]
      have hor := hortho l (List.mem_range.mpr hl) l' hl'
      rw [hor]
      split_ifs with hll'
      · subst hll'; simp
      · simp
    rw [List.map_congr_left hcol]
    have hsum_ite : ∀ (n : ℕ) (val : F'), l < n →
        ((List.range n).map fun l' ↦ if l = l' then val else 0).sum = val := by
      intro n val hln
      induction n with
      | zero => omega
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        by_cases hlm : l = m
        · subst hlm
          have hzero : ((List.range l).map fun l' ↦ if l = l' then val else 0).sum = 0 := by
            suffices ∀ l' ∈ List.range l, (if l = l' then val else 0) = (0 : F') by
              rw [List.map_congr_left this]
              clear this hln; induction l <;> simp_all
            intro l' hl'; have := List.mem_range.mp hl'
            split_ifs with h1
            · omega
            · rfl
          rw [hzero]; simp
        · have hlt : l < m := by omega
          rw [ih hlt]; simp [hlm]
    exact hsum_ite s _ hl
  have hvNode_prop : ∀ b ∈ P.bs, vNode b ≠ 0 ∧ (vNode b)′ = (UE.val x ρ b)′ * vNode b := by
    intro b hb
    have hnod : P.bs.Nodup := hbsNodup
    obtain ⟨l, hl, hget⟩ := List.mem_iff_getElem.mp hb
    have hidx : P.bs.idxOf? b = some l := by
      rw [List.idxOf?_eq_some_iff]
      exact ⟨hl, hget, fun j hj hjb ↦ by
        have := hnod.getElem_inj_iff.mp (hjb.trans hget.symm); omega⟩
    have hgetD : P.bs.getD l (.cst 0) = b := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, hget]
    unfold vNode
    rw [hidx]
    have hvp := hvOf_prop l hl
    rwa [hgetD] at hvp
  have hkap_prop : ∀ it ∈ P.items, kapOf it ≠ 0 ∧ (kapOf it)′ = 0 ∧
      kapOf it * ((it.2.1.zip P.bs).map fun kb ↦ (vNode kb.2) ^ kb.1).prod = ρ (.exp it.1) := by
    intro it hit
    obtain ⟨a, ks, c, q⟩ := it
    obtain ⟨hd1, hd2⟩ := hR.2.1 a (hitChk (a, ks, c, q) hit).1.2
    have hzb : ∀ kb ∈ ks.zip P.bs, kb.2 ∈ P.bs := fun kb hkb ↦ (List.of_mem_zip hkb).2
    have hne_neg : ∀ p ∈ (ks.zip P.bs).map (fun kb ↦ (vNode kb.2, -kb.1)), p.1 ≠ 0 := by
      intro p hp
      obtain ⟨kb, hkb, rfl⟩ := List.mem_map.mp hp
      exact (hvNode_prop kb.2 (hzb kb hkb)).1
    have hwd := depF_wprod_deriv _ hne_neg
    simp only [List.map_map, Function.comp_def] at hwd
    have hkap0 : kapOf (a, ks, c, q) ≠ 0 := mul_ne_zero hd2 hwd.1
    have hsum_neg : ((ks.zip P.bs).map fun kb ↦
        ((-kb.1 : ℤ) : F') * ((vNode kb.2)′ / vNode kb.2)).sum = -(UE.val x ρ a)′ := by
      have heq : ((ks.zip P.bs).map fun kb ↦
          ((-kb.1 : ℤ) : F') * ((vNode kb.2)′ / vNode kb.2)) =
          (ks.zip P.bs).map fun kb ↦ -((kb.1 : F') * (UE.val x ρ kb.2)′) := by
        refine List.map_congr_left fun kb hkb ↦ ?_
        obtain ⟨hb0, hb'⟩ := hvNode_prop kb.2 (hzb kb hkb)
        rw [hb', mul_div_cancel_right₀ _ hb0]; push_cast; ring
      rw [heq]
      have hva := hit_val (a, ks, c, q) hit
      dsimp only at hva
      have had' : (UE.val x ρ a)′ =
          (((ks.zip P.bs).map fun kb ↦ (kb.1 : F') * UE.val x ρ kb.2).sum)′ := by
        rw [hva, map_add, Differential.deriv_ratCast_L, add_zero]
      rw [had']
      clear heq hva had'
      induction ks.zip P.bs with
      | nil => simp
      | cons kb rest ih =>
        simp only [List.map_cons, List.sum_cons, map_add, Derivation.leibniz,
          smul_eq_mul, depF_deriv_intCast, mul_zero, add_zero] at ih ⊢
        linear_combination ih
    have hkap' : (kapOf (a, ks, c, q))′ = 0 := by
      show (ρ (.exp a) * ((ks.zip P.bs).map fun kb ↦ vNode kb.2 ^ (-kb.1)).prod)′ = 0
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd1, hwd.2, hsum_neg]
      ring
    have hcancel : ∀ l : List (ℤ × UE), (∀ kb ∈ l, kb.2 ∈ P.bs) →
        (l.map fun kb ↦ vNode kb.2 ^ (-kb.1)).prod * (l.map fun kb ↦ vNode kb.2 ^ kb.1).prod = 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons kb rest ih =>
        intro hmem
        simp only [List.map_cons, List.prod_cons]
        have hv0 := (hvNode_prop kb.2 (hmem kb List.mem_cons_self)).1
        calc (vNode kb.2 ^ (-kb.1) * (rest.map fun x ↦ vNode x.2 ^ (-x.1)).prod) *
              (vNode kb.2 ^ kb.1 * (rest.map fun x ↦ vNode x.2 ^ x.1).prod)
            = (vNode kb.2 ^ (-kb.1) * vNode kb.2 ^ kb.1) *
              ((rest.map fun x ↦ vNode x.2 ^ (-x.1)).prod *
                (rest.map fun x ↦ vNode x.2 ^ x.1).prod) := by ring
          _ = 1 * 1 := by
              rw [← zpow_add₀ hv0, neg_add_cancel, zpow_zero,
                ih fun j hj ↦ hmem j (List.mem_cons_of_mem _ hj)]
          _ = 1 := mul_one 1
    refine ⟨hkap0, hkap', ?_⟩
    show ρ (.exp a) * ((ks.zip P.bs).map fun kb ↦ vNode kb.2 ^ (-kb.1)).prod *
      ((ks.zip P.bs).map fun kb ↦ vNode kb.2 ^ kb.1).prod = ρ (.exp a)
    rw [mul_assoc, hcancel _ hzb, mul_one]
  have hval_b : ∀ b ∈ P.bs, UE.val x (nm.rho e ρ ν) b = UE.val x ρ b :=
    fun b hb ↦ nm.val_kept e hnm x ρ ν b (hbsChk b hb).2
  have hvOf_mem : ∀ l < s, vOf l ∈ adjoin K' (insert x (ρ '' {n | n ∈ e.nodes})) := by
    intro l _
    have hprod : ∀ is : List ℕ, (∀ i ∈ is, i < r) →
        (is.map fun i ↦ ρ (.exp (P.items.getD i (.cst 0, [], 0, 0)).1) ^
          ((P.uRows.getD l []).getD i 0)).prod ∈ adjoin K' (insert x (ρ '' {n | n ∈ e.nodes})) := by
      intro is
      induction is with
      | nil => intro _; exact one_mem _
      | cons i rest ih =>
        intro hir
        have hm1 : ρ (.exp (P.items.getD i (.cst 0, [], 0, 0)).1) ∈
            adjoin K' (insert x (ρ '' {n | n ∈ e.nodes})) :=
          subset_adjoin K' _
            (Or.inr ⟨_, (hitChk _ (hit_i_mem i (hir i List.mem_cons_self))).1.2, rfl⟩)
        exact mul_mem (zpow_mem hm1 _)
          (ih fun j hj ↦ hir j (List.mem_cons_of_mem _ hj))
    exact hprod (List.range r) fun i hi ↦ List.mem_range.mp hi
  have hvNode_mem : ∀ b ∈ P.bs, vNode b ∈ adjoin K' (insert x (ρ '' {n | n ∈ e.nodes})) := by
    intro b hb
    unfold vNode
    cases hidx : P.bs.idxOf? b with
    | none => exact one_mem _
    | some l =>
      have hl : l < s := (List.idxOf?_eq_some_iff.mp hidx).1
      exact hvOf_mem l hl
  obtain ⟨hR', hG', hve⟩ := nm.sound e hnm x ρ ν hR hG
    (fun m hm ↦ by
      simp only [nm, AffSplitPlan.toNodeMap, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨b, hb, rfl⟩ | ⟨it, hit, rfl⟩
      · rw [hν_expb b hb]; exact hvNode_mem b hb
      · rw [hν_cst it hit]
        obtain ⟨c', hc'⟩ := hconst _ (hkap_prop it hit).2.1
        rw [← hc']; exact (adjoin K' _).algebraMap_mem c')
    (fun _ _ hm ↦ by simp [nm, AffSplitPlan.toNodeMap] at hm)
    (fun b' hm ↦ by
      simp only [nm, AffSplitPlan.toNodeMap, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨b, hb, hbeq⟩ | ⟨it, hit, hbeq⟩
      · injection hbeq with hb'; subst hb'
        rw [hν_expb b hb, hval_b b hb]
        exact ⟨(hvNode_prop b hb).2, (hvNode_prop b hb).1⟩
      · injection hbeq with hb'; subst hb'
        rw [hν_cst it hit]
        simp only [UE.val, Differential.deriv_ratCast_L, zero_mul]
        exact ⟨(hkap_prop it hit).2.1, (hkap_prop it hit).1⟩)
    (fun _ hm ↦ by simp [nm, AffSplitPlan.toNodeMap] at hm)
    (fun _ hm ↦ by simp [nm, AffSplitPlan.toNodeMap] at hm)
    (fun _ hm ↦ by simp [nm, AffSplitPlan.toNodeMap] at hm)
    (fun itPair hitPair ↦ by
      simp only [nm, AffSplitPlan.toNodeMap, List.mem_map] at hitPair
      obtain ⟨it, hit, rfl⟩ := hitPair
      simp only [UE.val, depProdPowUE_val _ _ _ _ (hitChk it hit).1.1]
      have h1 : nm.rho e ρ ν (.exp (.cst it.2.2.2)) = kapOf it := by
        have hmem_new : UE.exp (.cst it.2.2.2) ∈ nm.newNodes := by
          simp only [nm, AffSplitPlan.toNodeMap, List.mem_append, List.mem_map]
          exact Or.inr ⟨it, hit, rfl⟩
        simp only [NodeMapPlan.rho, hmem_new, ↓reduceIte]
        exact hν_cst it hit
      have h2 : ((it.2.1.zip P.bs).map fun kb ↦ nm.rho e ρ ν (.exp kb.2) ^ kb.1) =
          (it.2.1.zip P.bs).map fun kb ↦ vNode kb.2 ^ kb.1 := by
        refine List.map_congr_left fun kb hkb ↦ ?_
        have hb : kb.2 ∈ P.bs := (List.of_mem_zip hkb).2
        have hmem_new : UE.exp kb.2 ∈ nm.newNodes := by
          simp only [nm, AffSplitPlan.toNodeMap, List.mem_append, List.mem_map]
          exact Or.inl ⟨kb.2, hb, rfl⟩
        simp only [NodeMapPlan.rho, hmem_new, ↓reduceIte, hν_expb kb.2 hb]
      rw [h1, h2, (hkap_prop it hit).2.2])
  have key := hD (nm.sub e) ans h K' F' hC hconst x (nm.rho e ρ ν) hx hR' hG'
  rw [hve] at key
  exact key

/-! ### Untrusted planner for Part 2 (`affExpDecideG`) -/

/-- Pick `n` distinct fresh rationals `q ≥ start` such that `.exp (.cst q) ∉ used`. -/
def depFreshQsAux (used : List UE) : ℕ → ℕ → ℕ → List ℚ
  | 0, _, _ => []
  | _, 0, _ => []
  | fuel + 1, n + 1, cur =>
    let q : ℚ := (cur : ℚ)
    if UE.exp (.cst q) ∈ used then depFreshQsAux used fuel (n + 1) (cur + 1)
    else q :: depFreshQsAux (UE.exp (.cst q) :: used) fuel n (cur + 1)

def depFreshQs (used : List UE) (n start : ℕ) : List ℚ :=
  depFreshQsAux used (used.length + n + 8) n start

/-- Algebraically simplify obvious `u * u⁻¹` and `u⁻¹ * u` products in `UE` (untrusted proposal
for `relCancelRun`). -/
def depMulFactors : UE → List (UE × ℤ)
  | .mul a b => depMulFactors a ++ depMulFactors b
  | .inv a => (depMulFactors a).map fun ⟨u, k⟩ ↦ (u, -k)
  | u => [(u, 1)]

def depAddFactor : List (UE × ℤ) → UE × ℤ → List (UE × ℤ)
  | [], p => if p.2 = 0 then [] else [p]
  | (u, k) :: rest, (u', k') =>
    if u = u' then
      if k + k' = 0 then rest else (u, k + k') :: rest
    else (u, k) :: depAddFactor rest (u', k')

def depRebuildMul : List (UE × ℤ) → UE
  | [] => .cst 1
  | [(u, k)] => if k = 1 then u else if k = -1 then .inv u else depPowZU u k
  | (u, k) :: rest =>
    let f := if k = 1 then u else if k = -1 then .inv u else depPowZU u k
    .mul f (depRebuildMul rest)

def depCancelSimp : UE → UE
  | .x => .x
  | .cst q => .cst q
  | .add a b => .add (depCancelSimp a) (depCancelSimp b)
  | .mul a b =>
    let fs := (depMulFactors (.mul (depCancelSimp a) (depCancelSimp b))).foldl depAddFactor []
    depRebuildMul fs
  | .neg a => .neg (depCancelSimp a)
  | .inv a => .inv (depCancelSimp a)
  | .root n a => .root n (depCancelSimp a)
  | .exp a => .exp (depCancelSimp a)
  | .log a => .log (depCancelSimp a)
  | .atan a => .atan (depCancelSimp a)

/-- Build single-base (`s = 1`) and two-base (`s = 2`, e.g. `x` and `x² − 2x`) candidate
`AffSplitPlan`s together with `L`-th root constant lifts. -/
def depAffPlans (e : UE) : List (AffSplitPlan × List (ℚ × ℚ × ℕ)) :=
  let exps := (expNodes e).filterMap fun n ↦ match n with | .exp a => some a | _ => none
  let plans1 : List (AffSplitPlan × List (ℚ × ℚ × ℕ)) :=
    exps.filterMap fun a₀ ↦
      let grp := exps.filterMap fun a ↦
        (depAffRel? e a₀ a).map fun ⟨q, c⟩ ↦ (a, q, c)
      match depBuildGroup a₀ grp with
      | some (b, items) =>
        let qs := depFreshQs (UE.exp b :: e.nodes) items.length 101
        if qs.length = items.length then
          let pItems := (items.zip qs).map fun ⟨⟨a, k, _, c⟩, q⟩ ↦ (a, [k], c, q)
          let uRow := items.map fun ⟨_, _, u, _⟩ ↦ u
          let P : AffSplitPlan := { bs := [b], uRows := [uRow], items := pItems }
          if P.ok e then
            let e1 := P.toNodeMap.sub e
            let ksAbs := items.map fun x : UE × ℤ × ℤ × ℚ ↦ x.2.1.natAbs
            let sumK := (items.map fun x : UE × ℤ × ℤ × ℚ ↦ x.2.1).sum.natAbs
            let L0 := ksAbs.foldl Nat.lcm 1
            let L := if sumK > 0 then Nat.lcm L0 sumK else L0
            let qs' := depFreshQs (e1.nodes ++ qs.map (UE.exp ∘ UE.cst)) qs.length 301
            let lifts := if L > 1 ∧ qs'.length = qs.length then
                (qs.zip qs').map fun ⟨q, q'⟩ ↦ (q, q', L)
              else []
            some (P, lifts)
          else none
        else none
      | none => none
  let plans2 : List (AffSplitPlan × List (ℚ × ℚ × ℕ)) :=
    exps.flatMap fun b₀ ↦ exps.filterMap fun b₁ ↦
      if b₀ = b₁ then none
      else
        match UE.polyOf b₀, UE.polyOf b₁ with
        | some pb₀, some pb₁ =>
          if CPoly.trim pb₀ = [0, 1] ∧ (CPoly.trim pb₁).length ≥ 3 ∧ pb₁.headD 0 = 0 then
            let matched : List (UE × ℤ × ℤ × ℚ) := exps.filterMap fun a ↦
              match UE.polyOf a with
              | some pa =>
                if (CPoly.trim pa).length = (CPoly.trim pb₁).length then
                  let q₁ := CPoly.lead (CPoly.trim pa) / CPoly.lead (CPoly.trim pb₁)
                  if q₁.den = 1 then
                    let k₁ := q₁.num
                    let rem := CPoly.trim (CPoly.sub pa (CPoly.smul (k₁ : ℚ) pb₁))
                    if rem.length ≤ 2 then
                      let c := rem.headD 0
                      let q₀ := rem.getD 1 0
                      if q₀.den = 1 then some (a, q₀.num, k₁, c) else none
                    else none
                  else none
                else if (CPoly.trim pa).length ≤ 2 then
                  let c := pa.headD 0
                  let q₀ := pa.getD 1 0
                  if q₀.den = 1 ∧ q₀.num ≠ 0 then some (a, q₀.num, 0, c) else none
                else none
              | none => none
            let idx0? := matched.findIdx? fun ⟨_, k₀, k₁, _⟩ ↦ k₀ = 1 ∧ k₁ = 0
            let idx1? := matched.findIdx? fun ⟨_, k₀, k₁, _⟩ ↦ k₀ = 0 ∧ k₁ = 1
            match idx0?, idx1? with
            | some i₀, some i₁ =>
              if matched.length ≥ 3 then
                let qs := depFreshQs (UE.exp b₀ :: UE.exp b₁ :: e.nodes) matched.length 501
                if qs.length = matched.length then
                  let pItems := (matched.zip qs).map fun ⟨⟨a, k₀, k₁, c⟩, q⟩ ↦
                    (a, [k₀, k₁], c, q)
                  let u0 := (List.range matched.length).map fun i ↦ if i = i₀ then (1 : ℤ) else 0
                  let u1 := (List.range matched.length).map fun i ↦ if i = i₁ then (1 : ℤ) else 0
                  let P : AffSplitPlan :=
                    { bs := [b₀, b₁], uRows := [u0, u1], items := pItems }
                  if P.ok e then some (P, []) else none
                else none
              else none
            | _, _ => none
          else none
        | _, _ => none
  plans1 ++ plans2

/-- Run `ConstFactor.cfRun` / `cfLin` directly and after `depCancelSimp` (`relCancelRun`). -/
def depPostCF (D : UE → Option Bool) (e : UE) : Option Bool :=
  let runCF := fun w : UE ↦
    (cfRun D (cfPlan w) w).orElse fun _ ↦ cfLin D (cfPlan w) w
  (runCF e).orElse fun _ ↦
    let eSimp := depCancelSimp e
    if eSimp == e then none else relCancelRun runCF eSimp e

theorem depPostCF_ok (D : UE → Option Bool) (hD : UOK D) : UOK (depPostCF D) := by
  have hcf : UOK (fun w ↦ (cfRun D (cfPlan w) w).orElse fun _ ↦ cfLin D (cfPlan w) w) :=
    fun w ans hw ↦ ((cfRun_ok D hD (cfPlan w)).orElse (cfLin_ok D hD (cfPlan w))) w ans hw
  refine hcf.orElse fun e ans h ↦ ?_
  dsimp only at h
  split_ifs at h
  exact relCancelRun_ok _ hcf (depCancelSimp e) e ans h

def depTryPlans (D : UE → Option Bool) :
    List (AffSplitPlan × List (ℚ × ℚ × ℕ)) → UE → Option Bool
  | [], _ => none
  | (P, lifts) :: rest, e =>
    (affSplitRun (cstRootLiftList (depPostCF D) lifts) P e).orElse fun _ ↦
      depTryPlans D rest e

lemma depTryPlans_ok (D : UE → Option Bool) (hD : UOK D) :
    ∀ ps : List (AffSplitPlan × List (ℚ × ℚ × ℕ)), UOK (depTryPlans D ps)
  | [] => fun _ _ h ↦ by cases h
  | (P, lifts) :: rest =>
    (affSplitRun_ok _ (cstRootLiftList_ok _ (depPostCF_ok D hD) lifts) P).orElse
      (depTryPlans_ok D hD rest)

/-- **Certified `UOK` decider for affine-shifted dependent exponentials**, parameterized by any
downstream `UOK` decider `D` (`twrRead (chainC ...)`). -/
def affExpDecideG (D : UE → Option Bool) (e : UE) : Option Bool :=
  depTryPlans D (depAffPlans e) e

theorem affExpDecideG_ok (D : UE → Option Bool) (hD : UOK D) : UOK (affExpDecideG D) :=
  fun e ans h ↦ depTryPlans_ok D hD (depAffPlans e) e ans h

/-- **Combined `UOKF` decider for dependent exponentials** (README Missing Lemma 3):
affine-shifted constant factoring (`affExpDecideG`, `UOK`), general proportional dependent
exponentials (`gdepDecideG`, `UOKF`), and polynomial proportional normalization (`normDepRun`,
`UOKF`), all feeding `D` and `twrRead D`. -/
def uDecideDepExpFG (D : UE → Option Bool) (e : UE) : Option Bool :=
  let Dfull := fun w ↦ (D w).orElse fun _ ↦ twrRead D w
  ((affExpDecideG Dfull e).orElse fun _ ↦ gdepDecideG Dfull e).orElse fun _ ↦
    normDepRun Dfull e

theorem uDecideDepExpFG_okF (D : UE → Option Bool) (hD : UOK D) :
    UOKF (uDecideDepExpFG D) := by
  have hDf : UOK (fun w ↦ (D w).orElse fun _ ↦ twrRead D w) := hD.orElse (twrRead_ok D hD)
  exact ((affExpDecideG_ok _ hDf).toF.orElse (gdepDecideG_okF _ hDf)).orElse
    (normDepRun_okF _ hDf)

/-- Default `UOKF` decider for dependent exponentials (with `chainC` default). -/
def uDecideDepExpF (e : UE) : Option Bool :=
  uDecideDepExpFG (chainC (fun _ _ _ ↦ none) (fun _ ↦ none)) e

theorem uDecideDepExpF_okF : UOKF uDecideDepExpF :=
  uDecideDepExpFG_okF _ (chainC_ok _ _)

/-! ### Part 3: Non-homogeneous constant-offset sums over `ℚ(κ) = RFC.RatFuncC ℚ` -/

/-- **Exponential constant-offset relation (`κ = exp(c₀)`)**: there exists a nonzero constant
`κ ∈ E` transcendental over `ℚ` (true of `Real.exp c₀` for `c₀ ∈ ℚ \ {0}` by
Lindemann–Weierstrass) such that `p a − q b = m c₀` implies `(exp a)^p = κ^m (exp b)^q`. -/
def ExpConstRel {E : Type*} [Field E] [CharZero E] [Differential E]
    (c₀ : ℚ) (x : E) (ρ : UE → E) (e : UE) : Prop :=
  ∃ κ : E, κ′ = 0 ∧ κ ≠ 0 ∧
    (∀ Q : ℚ[X], Q ≠ 0 → Q.eval₂ (algebraMap ℚ E) κ ≠ 0) ∧
    ∀ a b : UE, UE.exp a ∈ e.nodes → UE.exp b ∈ e.nodes → ∀ (p q m : ℤ),
      (p : E) * UE.val x ρ a - (q : E) * UE.val x ρ b = (m : E) * (c₀ : E) →
      ρ (.exp a) ^ p = κ ^ m * ρ (.exp b) ^ q

/-- `Tower2Spec.exp` over `ℚ(λ) = RFC.RatFuncC ℚ` (`λ = .log (.cst c)`). -/
def lamExp1 (c : ℚ) (a1 e : UE) : Option Bool :=
  if nodesIn e [.log (.cst c), .exp a1] && decide (c ≠ 1) then
    (polyL (.log (.cst c)) a1).bind fun p ↦
      if CPoly.trim (CPoly.deriv p) ≠ [] then
        (toMEcx (.log (.cst c)) (.exp a1) (.log (.cst c)) e).map fun t ↦
          Tower.decideExp p (fun _ ↦ RFC.tvar) t
      else none
  else none

/-- `Tower3Spec.primExp` over `ℚ(λ) = RFC.RatFuncC ℚ` (`λ = .log (.cst c)`, `t₁ = exp a₁`,
`t₂ = log u₂` with `u₂ ∈ ℚ(λ)(x)(exp a₁)`). -/
def lamPrimExp (c : ℚ) (a1 u2 e : UE) : Option Bool :=
  if nodesIn e [.log (.cst c), .exp a1, .log u2] && decide (c ≠ 1) then
    (polyL (.log (.cst c)) a1).bind fun p ↦
    (toMEcx (.log (.cst c)) (.exp a1) (.exp a1) u2).bind fun tU ↦
      let cs : ℕ → RFC.RatFuncC ℚ := fun _ ↦ RFC.tvar
      let WU := Tower.depLogCodeW (Tower.expW p) cs tU
      if (Tower.Tower3Spec.primExp p WU.1 WU.2).certs then
        (toMEcx (.log (.cst c)) (.exp a1) (.log u2) e).map fun t ↦
          Tower.decide3 (.primExp p WU.1 WU.2) cs t
      else none
  else none

theorem lamExp1_ok (c : ℚ) (a1 : UE) : UOK (lamExp1 c a1) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold lamExp1 at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN, hc1⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hda
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hl', ι, hιg, hιc⟩ := lam_embed x ρ e c hR (hmem _ List.mem_cons_self) hc1
  have hτ := hR.2.1 a1 (hmem _ (by simp))
  have ht₁ : (ρ (.exp a1))′ = eval₂ ι x (derivative (toPoly p)) * ρ (.exp a1) := by
    rw [hτ.1, polyL_val x ρ (.log (.cst c)) ι hιg a1 p hp, deriv_eval₂_const ι hιc x hx]
  have gen : ∀ z : E, z ∈ Subfield.closure (({x, ρ (.exp a1)} : Set E) ∪ {z : E | z′ = 0}) := by
    intro z
    refine Subfield.closure_le.mpr ?_ (hG z)
    rintro w (⟨k, rfl⟩ | hwx | ⟨s, hs, rfl⟩)
    · refine Subfield.subset_closure (Or.inr ?_)
      change (algebraMap Kc E k)′ = 0; rw [deriv_algebraMap, hC, map_zero]
    · rw [hwx]; exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
    · have hs' := hsub s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl
      · exact Subfield.subset_closure (Or.inr hl')
      · exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ rfl))
  let _ : Differential (RFC.RatFuncC ℚ) := ⟨0⟩
  have key := Tower.decideExp_spec (R := RFC.RatFuncC ℚ) (L := E) (fun _ ↦ rfl) p hda
    ι x (ρ (.exp a1)) hιc hx ht₁ hτ.2 gen (fun _ ↦ RFC.tvar) t
  have hv : t.ev (Tower.envE ι x (ρ (.exp a1)) fun _ ↦ RFC.tvar) = UE.val x ρ e :=
    toMEcx_val x ρ (.log (.cst c)) (.exp a1) (.log (.cst c))
      (Tower.envE ι x (ρ (.exp a1)) fun _ ↦ RFC.tvar) rfl rfl hιg hιg e t ht
  rw [hv] at key
  exact key.symm

set_option maxHeartbeats 1600000 in
theorem lamPrimExp_ok (c : ℚ) (a1 u2 : UE) : UOK (lamPrimExp c a1 u2) := by
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold lamPrimExp at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN, hc1⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tU, htU, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp at h
  split_ifs at h with hcert
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hl', ι, hιg, hιc⟩ := lam_embed x ρ e c hR (hmem _ List.mem_cons_self) hc1
  have hτ := hR.2.1 a1 (hmem _ (by simp))
  have hL₂ := hR.2.2.1 u2 (hmem _ (by simp))
  have ht₁ : (ρ (.exp a1))′ = eval₂ ι x (derivative (toPoly p)) * ρ (.exp a1) := by
    rw [hτ.1, polyL_val x ρ (.log (.cst c)) ι hιg a1 p hp, deriv_eval₂_const ι hιc x hx]
  have hvu : tU.ev (Tower.envA ι x (ρ (.exp a1)) fun _ ↦ RFC.tvar) = UE.val x ρ u2 :=
    toMEcx_val x ρ (.log (.cst c)) (.exp a1) (.exp a1) _ rfl rfl rfl hιg u2 tU htU
  have ht₂ : (ρ (.log u2))′ =
      (tU.ev (Tower.envA ι x (ρ (.exp a1)) fun _ ↦ RFC.tvar))′ /
        tU.ev (Tower.envA ι x (ρ (.exp a1)) fun _ ↦ RFC.tvar) := by
    rw [hvu]; exact hL₂.1
  let _ : Differential (RFC.RatFuncC ℚ) := ⟨0⟩
  have key := Tower.dep_decide3_primExp_code (R := RFC.RatFuncC ℚ) (L := E) (fun _ ↦ rfl) p _ tU
    hcert ι x (ρ (.exp a1)) (ρ (.log u2)) hιc hx ht₁ hτ.2 ht₂
    (gen_three_c hC x ρ e (.log (.cst c)) (.exp a1) (.log u2) hsub hl' hG) t
  rw [toMEcx_val x ρ (.log (.cst c)) _ _ _ rfl rfl rfl hιg e t ht] at key
  exact key.symm

/-- Combined `UOK` decider over `ℚ(λ) = RFC.RatFuncC ℚ` (`exp`, `primExp`, `cxDecide`). -/
def lamTowerDecide (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  let cLogs := ns.filterMap fun s ↦ match s with | .log (.cst c) => some c | _ => none
  let exps := ns.filterMap fun s ↦ match s with | .exp a => some a | _ => none
  let uLogs := ns.filterMap fun s ↦ match s with
    | .log (.cst _) => none
    | .log u => some u
    | _ => none
  match cLogs, exps, uLogs with
  | [c], [a1], [] => (lamExp1 c a1 e).orElse fun _ ↦ cxDecide e
  | [c], [a1], [u2] => (lamPrimExp c a1 u2 e).orElse fun _ ↦ cxDecide e
  | _, _, _ => cxDecide e

theorem lamTowerDecide_ok : UOK lamTowerDecide := by
  have hcx : UOK cxDecide := fun e ans h _ _ _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG ↦
    cxDecide_spec e ans h hC x ρ hx hR hG
  intro e ans h Kc E _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG
  unfold lamTowerDecide at h
  dsimp only at h
  split at h
  · rename_i c a1 _ _ _
    exact ((lamExp1_ok c a1).orElse hcx) e ans h Kc E hC hc x ρ hx hR hG
  · rename_i c a1 u2 _ _ _
    exact ((lamPrimExp_ok c a1 u2).orElse hcx) e ans h Kc E hC hc x ρ hx hR hG
  · exact hcx e ans h Kc E hC hc x ρ hx hR hG

/-- Plan for `ExpConstRel c₀`: `aᵢ = kᵢ b + mᵢ c₀` (`∑ uᵢ kᵢ = 1`),
rewriting `.exp aᵢ ↦ (.log (.cst qLam))^{mᵢ} · (.exp b)^{kᵢ}`. -/
structure ExpConstPlan where
  b : UE
  qLam : ℚ
  items : List (UE × ℤ × ℤ × ℤ)
  deriving DecidableEq, Repr

def depTermConstPow (qLam : ℚ) (b : UE) (m k : ℤ) : UE :=
  let wk := depPowZU (.exp b) k
  if m = 0 then wk else .mul (depPowZU (.log (.cst qLam)) m) wk

def ExpConstPlan.toNodeMap (P : ExpConstPlan) : NodeMapPlan :=
  { items := P.items.map fun ⟨a, k, _, m⟩ ↦ (a, depTermConstPow P.qLam P.b m k)
    newNodes := if P.items.any (fun ⟨_, _, _, m⟩ ↦ m != 0) then
        [.log (.cst P.qLam), .exp P.b]
      else [.exp P.b] }

def ExpConstPlan.ok (P : ExpConstPlan) (c₀ : ℚ) (e : UE) : Bool :=
  let nm := P.toNodeMap
  nm.ok e &&
  decide (P.qLam ≠ 1) && decide (P.qLam ≠ 0) &&
  decide (UE.log (.cst P.qLam) ∉ e.nodes) &&
  decide ((P.items.map fun x : UE × ℤ × ℤ × ℤ ↦ x.2.2.1 * x.2.1).sum = (1 : ℤ)) &&
  P.b.nodes.all (fun s ↦ decide (s ∈ e.nodes) && nm.kept s) &&
  P.items.all (fun ⟨a, k, _, m⟩ ↦
    decide (k ≠ 0) &&
    decide (UE.exp a ∈ e.nodes) &&
    REL.zeroNF e (.add a (.neg (.add (.mul (.cst (k : ℚ)) P.b) (.cst ((m : ℚ) * c₀))))))

def expConstRun (D : UE → Option Bool) (c₀ : ℚ) (P : ExpConstPlan) (e : UE) : Option Bool :=
  if P.ok c₀ e then D (P.toNodeMap.sub e) else none

set_option maxHeartbeats 3200000 in
theorem expConstRun_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (D : UE → Option Bool) (hD : UOK D) (c₀ : ℚ) (P : ExpConstPlan) (e : UE) (ans : Bool)
    (h : expConstRun D c₀ P e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hECR : ExpConstRel c₀ x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold expConstRun at h
  split_ifs at h with hok
  simp only [ExpConstPlan.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hnm, hq1⟩, hq0⟩, _⟩, hbez⟩, hbNodes⟩, hitChk⟩ := hok
  obtain ⟨κ, hκ', hκ0, hκTr, hκRel⟩ := hECR
  set nm := P.toNodeMap
  set mSum : ℤ := (P.items.map fun ⟨_, _, u, m⟩ ↦ u * m).sum
  set v0 : E := (P.items.map fun ⟨a, _, u, _⟩ ↦ ρ (.exp a) ^ u).prod
  set w : E := κ ^ (-mSum) * v0
  let ν : UE → E := fun n ↦
    if n = .log (.cst P.qLam) then κ else if n = .exp P.b then w else 0
  have hit_ne : ∀ p ∈ P.items.map (fun x : UE × ℤ × ℤ × ℤ ↦ (ρ (.exp x.1), x.2.2.1)), p.1 ≠ 0 := by
    intro p hp
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
    exact (hR.2.1 it.1 (hitChk it hit).1.2).2
  have hwd := depF_wprod_deriv (P.items.map fun x : UE × ℤ × ℤ × ℤ ↦ (ρ (.exp x.1), x.2.2.1)) hit_ne
  simp only [List.map_map, Function.comp_def] at hwd
  have hw0 : w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hκ0) hwd.1
  have hit_val : ∀ it ∈ P.items,
      UE.val x ρ it.1 = (it.2.1 : E) * UE.val x ρ P.b + (it.2.2.2 : E) * (c₀ : E) := by
    intro it hit
    have hz := REL.zeroNF_val x ρ e _ hR hx (hitChk it hit).2
    simp only [UE.val, Rat.cast_mul, Rat.cast_intCast] at hz
    linear_combination hz
  have hv0' : v0′ = (UE.val x ρ P.b)′ * v0 := by
    have hsum : (P.items.map fun it : UE × ℤ × ℤ × ℤ ↦
        (it.2.2.1 : E) * ((ρ (.exp it.1))′ / ρ (.exp it.1))).sum = (UE.val x ρ P.b)′ := by
      have heq : (P.items.map fun it : UE × ℤ × ℤ × ℤ ↦
          (it.2.2.1 : E) * ((ρ (.exp it.1))′ / ρ (.exp it.1))) =
          P.items.map fun it : UE × ℤ × ℤ × ℤ ↦
            ((it.2.2.1 * it.2.1 : ℤ) : E) * (UE.val x ρ P.b)′ := by
        refine List.map_congr_left fun it hit ↦ ?_
        obtain ⟨hd1, hd2⟩ := hR.2.1 it.1 (hitChk it hit).1.2
        rw [hd1, mul_div_cancel_right₀ _ hd2, hit_val it hit, map_add, Derivation.leibniz,
          Derivation.leibniz, smul_eq_mul, smul_eq_mul, depF_deriv_intCast,
          depF_deriv_intCast, Differential.deriv_ratCast_L]
        simp only [smul_eq_mul, mul_zero, add_zero]; push_cast; ring
      rw [heq]
      have hpull : ∀ l : List (UE × ℤ × ℤ × ℤ),
          (l.map fun it ↦ ((it.2.2.1 * it.2.1 : ℤ) : E) * (UE.val x ρ P.b)′).sum =
            (((l.map fun it ↦ it.2.2.1 * it.2.1).sum : ℤ) : E) * (UE.val x ρ P.b)′ := by
        intro l
        induction l with
        | nil => simp
        | cons _ rest ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
      rw [hpull, hbez]; simp
    exact hwd.2.trans (by rw [hsum])
  have hκpow' : ∀ z : ℤ, (κ ^ z)′ = 0 := by
    intro z
    have h1 := depF_wprod_deriv [(κ, z)] (by simp [hκ0])
    simpa [hκ'] using h1.2
  have hw' : w′ = (UE.val x ρ P.b)′ * w := by
    show (κ ^ (-mSum) * v0)′ = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hκpow', hv0']
    ring
  have hwk : ∀ it ∈ P.items, κ ^ it.2.2.2 * w ^ it.2.1 = ρ (.exp it.1) := by
    intro ⟨a₀, k₀, u₀, m₀⟩ hit₀
    have hθ₀ : ρ (.exp a₀) ≠ 0 := (hR.2.1 a₀ (hitChk _ hit₀).1.2).2
    have hprod_rel : ∀ l : List (UE × ℤ × ℤ × ℤ),
        (∀ it ∈ l, ρ (.exp it.1) ^ k₀ = κ ^ (k₀ * it.2.2.2 - it.2.1 * m₀) *
          ρ (.exp a₀) ^ it.2.1) →
        ((l.map fun ⟨a, _, u, _⟩ ↦ ρ (.exp a) ^ u).prod) ^ k₀ =
          κ ^ ((l.map fun x ↦ x.2.2.1 * (k₀ * x.2.2.2 - x.2.1 * m₀)).sum) *
            ρ (.exp a₀) ^ ((l.map fun x ↦ x.2.2.1 * x.2.1).sum) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd rest ih =>
        intro hrel
        obtain ⟨a, k, u, m⟩ := hd
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [mul_zpow, ih (fun j hj ↦ hrel j (List.mem_cons_of_mem _ hj)),
          ← zpow_mul, mul_comm u k₀, zpow_mul, hrel _ List.mem_cons_self, mul_zpow,
          ← zpow_mul, ← zpow_mul]
        have he1 : (k₀ * m - k * m₀) * u +
            (rest.map fun x : UE × ℤ × ℤ × ℤ ↦ x.2.2.1 * (k₀ * x.2.2.2 - x.2.1 * m₀)).sum =
            u * (k₀ * m - k * m₀) +
            (rest.map fun x : UE × ℤ × ℤ × ℤ ↦ x.2.2.1 * (k₀ * x.2.2.2 - x.2.1 * m₀)).sum := by
          ring
        have he2 : k * u + (rest.map fun x : UE × ℤ × ℤ × ℤ ↦ x.2.2.1 * x.2.1).sum =
            u * k + (rest.map fun x : UE × ℤ × ℤ × ℤ ↦ x.2.2.1 * x.2.1).sum := by ring
        calc (κ ^ ((k₀ * m - k * m₀) * u) * ρ (.exp a₀) ^ (k * u)) *
              (κ ^ (rest.map fun x ↦ x.2.2.1 * (k₀ * x.2.2.2 - x.2.1 * m₀)).sum *
                ρ (.exp a₀) ^ (rest.map fun x ↦ x.2.2.1 * x.2.1).sum)
            = (κ ^ ((k₀ * m - k * m₀) * u) *
                κ ^ (rest.map fun x ↦ x.2.2.1 * (k₀ * x.2.2.2 - x.2.1 * m₀)).sum) *
              (ρ (.exp a₀) ^ (k * u) *
                ρ (.exp a₀) ^ (rest.map fun x ↦ x.2.2.1 * x.2.1).sum) := by ring
          _ = _ := by rw [← zpow_add₀ hκ0, ← zpow_add₀ hθ₀, he1, he2]
    have hv0k := hprod_rel P.items fun it hit ↦
      hκRel it.1 a₀ (hitChk it hit).1.2 (hitChk _ hit₀).1.2 k₀ it.2.1
        (k₀ * it.2.2.2 - it.2.1 * m₀) (by
          rw [hit_val it hit, hit_val _ hit₀]; push_cast; ring)
    have hexp_gen : ∀ l : List (UE × ℤ × ℤ × ℤ),
        (l.map fun x ↦ x.2.2.1 * (k₀ * x.2.2.2 - x.2.1 * m₀)).sum =
          k₀ * (l.map fun x ↦ x.2.2.1 * x.2.2.2).sum -
            m₀ * (l.map fun x ↦ x.2.2.1 * x.2.1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    have hexp_eq : (P.items.map fun x ↦ x.2.2.1 * (k₀ * x.2.2.2 - x.2.1 * m₀)).sum =
        k₀ * mSum - m₀ * (P.items.map fun x ↦ x.2.2.1 * x.2.1).sum := hexp_gen P.items
    rw [hexp_eq, hbez, zpow_one] at hv0k
    show κ ^ m₀ * (κ ^ (-mSum) * v0) ^ k₀ = ρ (.exp a₀)
    rw [mul_zpow, hv0k, ← zpow_mul]
    calc κ ^ m₀ * (κ ^ (-mSum * k₀) * (κ ^ (k₀ * mSum - m₀ * 1) * ρ (.exp a₀)))
        = (κ ^ m₀ * (κ ^ (-mSum * k₀) * κ ^ (k₀ * mSum - m₀ * 1))) * ρ (.exp a₀) := by ring
      _ = (κ ^ (m₀ + (-mSum * k₀ + (k₀ * mSum - m₀ * 1)))) * ρ (.exp a₀) := by
          rw [← zpow_add₀ hκ0, ← zpow_add₀ hκ0]
      _ = 1 * ρ (.exp a₀) := by
          have : m₀ + (-mSum * k₀ + (k₀ * mSum - m₀ * 1)) = 0 := by ring
          rw [this, zpow_zero]
      _ = ρ (.exp a₀) := one_mul _
  have hval_b : UE.val x (nm.rho e ρ ν) P.b = UE.val x ρ P.b :=
    nm.val_kept e hnm x ρ ν P.b hbNodes
  have hκMem : κ ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})) := by
    obtain ⟨c', hc'⟩ := hconst κ hκ'
    rw [← hc']; exact (adjoin Kc _).algebraMap_mem c'
  have hwMem : w ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})) := by
    refine mul_mem (zpow_mem hκMem _) ?_
    have hprod : ∀ l : List (UE × ℤ × ℤ × ℤ), (∀ it ∈ l, UE.exp it.1 ∈ e.nodes) →
        (l.map fun ⟨a, _, u, _⟩ ↦ ρ (.exp a) ^ u).prod ∈
          adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})) := by
      intro l
      induction l with
      | nil => intro _; exact one_mem _
      | cons it rest ih =>
        intro hmem
        have hm1 : ρ (.exp it.1) ∈ adjoin Kc (insert x (ρ '' {s | s ∈ e.nodes})) :=
          subset_adjoin Kc _ (Or.inr ⟨_, hmem it List.mem_cons_self, rfl⟩)
        exact mul_mem (zpow_mem hm1 _)
          (ih fun j hj ↦ hmem j (List.mem_cons_of_mem _ hj))
    exact hprod P.items fun it hit ↦ (hitChk it hit).1.2
  have hmem_expb : UE.exp P.b ∈ nm.newNodes := by
    simp only [nm, ExpConstPlan.toNodeMap]; split_ifs <;> simp
  obtain ⟨hR', hG', hve⟩ := nm.sound e hnm x ρ ν hR hG
    (fun m hm ↦ by
      simp only [nm, ExpConstPlan.toNodeMap] at hm
      split_ifs at hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · simp [ν, hκMem]
        · simp [ν, hwMem]
      · simp only [List.mem_singleton] at hm
        subst hm; simp [ν, hwMem])
    (fun _ _ hm ↦ by simp only [nm, ExpConstPlan.toNodeMap] at hm; split_ifs at hm <;> simp at hm)
    (fun b' hm ↦ by
      have hbEq : b' = P.b := by
        simp only [nm, ExpConstPlan.toNodeMap] at hm
        split_ifs at hm <;> simp at hm <;> exact hm
      subst hbEq
      simp only [ν, reduceCtorEq, ↓reduceIte, hval_b]
      exact ⟨hw', hw0⟩)
    (fun b' hm ↦ by
      have hbEq : b' = .cst P.qLam := by
        simp only [nm, ExpConstPlan.toNodeMap] at hm
        split_ifs at hm <;> simp at hm
        exact hm
      subst hbEq
      simp only [ν, ↓reduceIte, UE.val, Differential.deriv_ratCast_L, zero_div]
      exact ⟨hκ', Rat.cast_ne_zero.mpr hq0⟩)
    (fun _ hm ↦ by simp only [nm, ExpConstPlan.toNodeMap] at hm; split_ifs at hm <;> simp at hm)
    (fun c hm _ Q hQ ↦ by
      have hcEq : c = P.qLam := by
        simp only [nm, ExpConstPlan.toNodeMap] at hm
        split_ifs at hm <;> simp at hm
        exact hm
      subst hcEq
      simp only [ν, ↓reduceIte]; exact hκTr Q hQ)
    (fun itPair hitPair ↦ by
      simp only [nm, ExpConstPlan.toNodeMap, List.mem_map] at hitPair
      obtain ⟨it, hit, rfl⟩ := hitPair
      obtain ⟨a, k, u, m⟩ := it
      have hrho_b : nm.rho e ρ ν (.exp P.b) = w := by
        simp [NodeMapPlan.rho, hmem_expb, ν]
      unfold depTermConstPow
      split_ifs with hm0
      · subst hm0
        rw [val_depPowZU _ _ _ _ (hitChk _ hit).1.1, UE.val, hrho_b]
        have := hwk (a, k, u, 0) hit
        simpa using this
      · have hany : (P.items.any fun x ↦ x.2.2.2 != 0) = true :=
          List.any_eq_true.mpr ⟨(a, k, u, m), hit, bne_iff_ne.mpr hm0⟩
        have hmem_lam : UE.log (.cst P.qLam) ∈ nm.newNodes := by
          simp [nm, ExpConstPlan.toNodeMap, hany]
        have hrho_lam : nm.rho e ρ ν (.log (.cst P.qLam)) = κ := by
          simp [NodeMapPlan.rho, hmem_lam, ν]
        rw [UE.val, val_depPowZU _ _ _ _ hm0, val_depPowZU _ _ _ _ (hitChk _ hit).1.1,
          UE.val, UE.val, hrho_lam, hrho_b]
        exact hwk (a, k, u, m) hit)
  have key := hD (nm.sub e) ans h Kc E hC hconst x (nm.rho e ρ ν) hx hR' hG'
  rw [hve] at key
  exact key

/-- Untrusted planner for `ExpConstPlan` given `c₀ ≠ 0`. -/
def expConstPlan? (c₀ : ℚ) (e : UE) : Option ExpConstPlan :=
  if c₀ = 0 then none
  else
    let exps := (expNodes e).filterMap fun n ↦ match n with | .exp a => some a | _ => none
    let qLam : ℚ :=
      ((List.range 64).find? (fun k ↦
        !decide (UE.log (.cst ((k + 2 : ℕ) : ℚ)) ∈ e.nodes))).map
        (fun k ↦ ((k + 2 : ℕ) : ℚ)) |>.getD 97
    exps.findSome? fun a₀ ↦
      let grp := exps.filterMap fun a ↦
        (depAffRel? e a₀ a).map fun ⟨q, c⟩ ↦ (a, q, c)
      match depBuildGroup a₀ grp with
      | some (b, items) =>
        if items.all (fun ⟨_, _, _, c⟩ ↦ (c / c₀).den = 1) then
          let pItems := items.map fun ⟨a, k, u, c⟩ ↦ (a, k, u, (c / c₀).num)
          let P : ExpConstPlan := { b := b, qLam := qLam, items := pItems }
          if P.ok c₀ e then some P else none
        else none
      | none => none

/-- Propose a nonzero rational unit `c₀` for the constant offsets of dependent exponentials in `e`
(greatest common rational unit of all `cᵢ`). -/
def expConstUnit? (e : UE) : Option ℚ :=
  let exps := (expNodes e).filterMap fun n ↦ match n with | .exp a => some a | _ => none
  exps.findSome? fun a₀ ↦
    let grp := exps.filterMap fun a ↦
      (depAffRel? e a₀ a).map fun ⟨q, c⟩ ↦ (a, q, c)
    match depBuildGroup a₀ grp with
    | some (_, items) =>
      let cs := (items.map fun ⟨_, _, _, c⟩ ↦ c).filter (· ≠ 0)
      if cs.isEmpty then none
      else
        let denLcm : ℕ := cs.foldl (fun acc c ↦ Nat.lcm acc c.den) 1
        let numGcd : ℕ := cs.foldl (fun acc c ↦ Nat.gcd acc (c * (denLcm : ℚ)).num.natAbs) 0
        if numGcd = 0 then none
        else some ((numGcd : ℚ) / (denLcm : ℚ))
    | none => none

/-- **Decision procedure for non-homogeneous constant-offset dependent exponentials** over
`ℚ(κ) = RFC.RatFuncC ℚ` (`κ = exp(c₀)`). -/
def uDecideDepExpCG (D : UE → Option Bool) (c₀ : ℚ) (e : UE) : Option Bool :=
  match expConstPlan? c₀ e with
  | some P =>
    let D' := fun w ↦ (lamTowerDecide w).orElse fun _ ↦ (D w).orElse fun _ ↦ twrRead D w
    expConstRun D' c₀ P e
  | none => none

theorem uDecideDepExpCG_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (D : UE → Option Bool) (hD : UOK D) (c₀ : ℚ) (e : UE) (ans : Bool)
    (h : uDecideDepExpCG D c₀ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hECR : ExpConstRel c₀ x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold uDecideDepExpCG at h
  split at h
  · next P _ =>
    have hD' : UOK (fun w ↦ (lamTowerDecide w).orElse fun _ ↦ (D w).orElse fun _ ↦ twrRead D w) :=
      lamTowerDecide_ok.orElse (hD.orElse (twrRead_ok D hD))
    exact expConstRun_spec _ hD' c₀ P e ans h hC hconst x ρ hx hR hG hECR
  · cases h

def uDecideDepExpC (c₀ : ℚ) (e : UE) : Option Bool :=
  uDecideDepExpCG (chainC (fun _ _ _ ↦ none) (fun _ ↦ none)) c₀ e

theorem uDecideDepExpC_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (c₀ : ℚ) (e : UE) (ans : Bool) (h : uDecideDepExpC c₀ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e)
    (hECR : ExpConstRel c₀ x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  uDecideDepExpCG_spec _ (chainC_ok _ _) c₀ e ans h hC hconst x ρ hx hR hG hECR

end Uni
