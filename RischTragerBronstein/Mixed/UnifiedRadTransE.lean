import RischTragerBronstein.Mixed.UnifiedRadTrans
import RischTragerBronstein.Mixed.UnifiedRadNormG

/-!
# Radicals of transcendental functions: a stronger nonzero test for the denominators

`rtDecide` (`UnifiedRadTrans.lean`) inverts a polynomial of its normal forms only when the test
`nzD` knows it nonzero. For `P = A y + B` with `y = √p` (`2 log x √(log x) + 4 √(log x) +
4 log x`) the test `nzRoot` needs `B² − A² p` to be a polynomial in `x` (times a monomial); here it
is `−4 L (L² + 4)` with `L = log x`, nonzero by its derivative but not a polynomial in `x`.

* `nzE`: `nzD` at depth `1` (the test of `rtCheck`), or `P = A y + B` for a square root `y` of
  `e` with `B² − A² p` (reduced) known nonzero by `nzD` at depth `2` (`nzE_ne`).
* `axCheckE`, `rtCheckE` (`rtCheckE_hei`): the checks of `axCheckD`, `rtCheck` with `nzE`.
* `rtDecideE` (`rtDecideE_spec`): the proposals of `RTS.cands` (untrusted) checked by
  `rtCheckE`: *elementary* when one passes. It answers whenever `rtDecide` does, and costs
  more only on the polynomials `A y + B` that `nzD` does not know nonzero.
* `rtDecideP` (`rtDecideP_spec`): a proposal `F`, `Ls` from any untrusted search (the tool's
  candidate search in the tower of the integrand) checked by `rtCheckE`; `rtDecidePD`
  (`rtDecidePD_spec`, function semantics): the same after `normDep`, the proposal normalized by
  the same plan; `rtDecidePR` (`rtDecidePR_spec`): `rtDecideP`, else after the normalization of
  a radical of a rational radicand (`RNG.rnRun`, `√(((x + 1)eˣ + 2)/eˣ) = √(((x + 1)eˣ + 2)eˣ)/eˣ`),
  the proposal rewritten by the same replacement; `rtDecidePRD` (`rtDecidePRD_spec`, function
  semantics): `rtDecidePR` after `normDep`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace RTX

open LD AX

/-- `P = A y + B` for a square root `y` (`y² = p`, a radical of `e`) absent from `A` and `B`,
with `B² − A² p` (reduced) known nonzero by the test `t`. -/
def nzRootW (e : UE) (t : Pol → Bool) (P : Pol) : Bool :=
  decide (P.length ≤ 24) && (radsOf e).any fun r ↦
    decide (r.2.1 = 2) && P.any (fun u ↦ decide (u.1.getD r.1 0 ≠ 0)) &&
      match splitY r.1 P with
      | some (Ap, Bp) => t (clE e (pmul Bp Bp ++ pneg (pmul (pmul Ap Ap) r.2.2)))
      | none => false

/-- **The nonzero test** `nzE`: `nzD` at depth `1` (that of `rtCheck`), or `nzRootW` with
`nzD` at depth `2`. -/
def nzE (e : UE) (f : ℕ → Bool) (P : Pol) : Bool :=
  nzD e f 1 P || nzRootW e (nzD e f 2) (clE e P)

section SemE

variable {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E) (e : UE)
  (hR : Realizes x ρ e) (hx : x′ = 1)
include hR hx

lemma nzRootW_ne (t : Pol → Bool)
    (ht : ∀ P, t P = true → pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0)
    (P : Pol) (h : nzRootW e t P = true) : pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := by
  unfold nzRootW at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, -⟩, h⟩ := h
  split at h
  · next Ap Bp hs =>
    have hP := splitY_val (gA x ρ (UE.x :: e.nodes)) r.1 P Ap Bp hs
    have hy := radsOf_ok x ρ e hR hx r hr
    rw [hn] at hy
    have hW := ht _ h
    rw [pev_clE x ρ e hR hx, pev_append, pev_pneg, pev_pmul, pev_pmul, pev_pmul] at hW
    intro h0
    apply hW
    rw [hP] at h0
    have hB : pev (gA x ρ (UE.x :: e.nodes)) Bp =
        -(pev (gA x ρ (UE.x :: e.nodes)) Ap * gA x ρ (UE.x :: e.nodes) r.1) := by
      linear_combination h0
    rw [hB, ← hy]
    ring
  · cases h

lemma nzE_ne (f : ℕ → Bool) (hf : ∀ i, f i = true → gA x ρ (UE.x :: e.nodes) i ≠ 0)
    (P : Pol) (h : nzE e f P = true) : pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := by
  unfold nzE at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact nzD_ne x ρ e hR hx f hf 1 P h
  · rw [← pev_clE x ρ e hR hx P]
    exact nzRootW_ne x ρ e hR hx _ (nzD_ne x ρ e hR hx f hf 2) _ h

end SemE

/-- **The check of `axCheckD` with the nonzero test `nzE`.** -/
def axCheckE (fl : List Bool) (e F R T : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && R.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    T.nodes.all (fun n ↦ decide (n ∈ e.nodes)) && LD.ldSum (UE.x :: e.nodes) R && atSum T &&
    match dnf (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
        (nzE e (fun j ↦ fl.getD j false)) (smE e (fun j ↦ fl.getD j false)) F with
    | none => false
    | some rs =>
      match nf4 (UE.x :: e.nodes) (fun j ↦ fl.getD j false) (clE e)
          (nzE e (fun j ↦ fl.getD j false)) (smE e (fun j ↦ fl.getD j false))
          (sInv (.add e (.neg (.add R T)))) with
      | some r => propG (clE e) r rs.2
      | none => false

theorem axCheckE_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (fl : List Bool) (e F R T : UE) (hR : Realizes x ρ e) (hx : x′ = 1)
    (hfl : ∀ j, fl.getD j false = true → gA x ρ (UE.x :: e.nodes) j ≠ 0)
    (h : axCheckE fl e F R T = true) : HasElementaryIntegral (UE.val x ρ e) := by
  unfold axCheckE at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hF, hRn⟩, hTn⟩, hl⟩, ht⟩, hm⟩ := h
  have hcl := pev_clE x ρ e hR hx
  have hX := nzE_ne x ρ e hR hx _ hfl
  split at hm
  · simp at hm
  · next rr hd =>
    split at hm
    · next r hr =>
      have hsm := smE_ok x ρ e hR hx _ hfl
      obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
      obtain ⟨⟨n₁, q₁⟩, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      obtain ⟨q, hq⟩ := propG_val (clE e) _ hcl r rr.2 hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      have hRe := ldSum_hei x ρ hR hx R hRn hl
      have hTe := atSum_hei x ρ e hR hx T hTn ht
      have h1 : UE.val x ρ e + -(UE.val x ρ R + UE.val x ρ T) = q * (UE.val x ρ F)′ := by
        have := v₁
        simp only [UE.val, AX.ev] at this
        rw [this, hq, hdv]
        rfl
      have heq : UE.val x ρ e =
          ((q : E) * UE.val x ρ F)′ + (UE.val x ρ R + UE.val x ρ T) := by
        rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
        linear_combination h1
      rw [heq]
      exact (hasElementaryIntegral_of_deriv _).add (hRe.add hTe)
    · simp at hm

/-- **The check of `rtCheck` with the nonzero test `nzE`.** -/
def rtCheckE (e F R T : UE) (Ls : List (ℚ × UE)) : Bool :=
  Ls.all (fun p ↦ p.2.nodes.all fun n ↦ decide (n ∈ e.nodes)) &&
    match lgUE Ls with
    | some L =>
      L.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
        axCheckE (fListD (.add e (.neg L)) 1) (.add e (.neg L)) F R T
    | none => false

theorem rtCheckE_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F R T : UE) (Ls : List (ℚ × UE)) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : rtCheckE e F R T Ls = true) : HasElementaryIntegral (UE.val x ρ e) := by
  unfold rtCheckE at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hm⟩ := h
  split at hm
  · next L hL =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hLn, hc⟩ := hm
    have hR' : Realizes x ρ (.add e (.neg L)) := realizes_of_sub x ρ (by
      intro n hn'
      simp only [UE.nodes, List.mem_append] at hn'
      rcases hn' with hn' | hn'
      · exact hn'
      · exact hLn n hn') hR
    have h1 := axCheckE_hei x ρ _ _ F R T hR' hx (fListD_ok x ρ _ hR' hx 1) hc
    have h2 := lgUE_hei x ρ e hR hx Ls L (fun p hp n hn' ↦ hn p hp n hn') hL
    have heq : UE.val x ρ e = UE.val x ρ (.add e (.neg L)) + UE.val x ρ L := by
      simp only [UE.val]
      ring
    rw [heq]
    exact h1.add h2
  · simp at hm

/-- **The proposals of `RTS.cands` checked by `rtCheckE`: elementary.** (`rtDecide` with the
nonzero test `nzE`, which contains that of `rtCheck`.) -/
def rtDecideE (e : UE) : Option Bool :=
  let cs := RTS.cands e
  if cs.isEmpty then none
  else if cs.any (fun p ↦ rtCheckE e p.1 p.2.1 p.2.2.1 p.2.2.2) then some true else none

/-- **Every answer of `rtDecideE` is the decision.** -/
theorem rtDecideE_spec {E : Type*} [Field E] [CharZero E] [Differential E] (e : UE) (ans : Bool)
    (h : rtDecideE e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  simp only [rtDecideE] at h
  split_ifs at h with h0 ht
  obtain rfl := Option.some.inj h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
  exact ⟨fun _ ↦ rtCheckE_hei x ρ e p.1 p.2.1 p.2.2.1 p.2.2.2 hR hx hp, fun _ ↦ rfl⟩

lemma rtDecideE_ok : UOK rtDecideE := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
  rtDecideE_spec e ans h x ρ hx hR

/-- **A proposal from outside checked by `rtCheckE`**: `F` and logarithmic terms `Ls` (from any
untrusted search, e.g. the tool's candidate search in the tower of the integrand); *elementary*
when `e − L = q F′` passes. -/
def rtDecideP (F : UE) (Ls : List (ℚ × UE)) (e : UE) : Option Bool :=
  if rtCheckE e F (.cst 0) (.cst 0) Ls then some true else none

/-- **Every answer of `rtDecideP` is the decision**, for every proposal. -/
theorem rtDecideP_spec {E : Type*} [Field E] [CharZero E] [Differential E] (F : UE)
    (Ls : List (ℚ × UE)) (e : UE) (ans : Bool) (h : rtDecideP F Ls e = some ans) (x : E)
    (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  simp only [rtDecideP] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  exact ⟨fun _ ↦ rtCheckE_hei x ρ e F _ _ Ls hR hx hc, fun _ ↦ rfl⟩

/-- **`rtDecideP` after the normalization of dependent nodes** (`normDep`: `exp(2x) = exp(x)²`,
`exp(−x) = exp(x)⁻¹`), the proposal normalized by the same plan. -/
def rtDecidePD (F : UE) (Ls : List (ℚ × UE)) (e : UE) : Option Bool :=
  if depOK e then
    rtDecideP ((depPlan e).sub F) (Ls.map fun p ↦ (p.1, (depPlan e).sub p.2)) (normDep e)
  else none

/-- **Every answer of `rtDecidePD` is the decision in the function semantics** (`RealizesF`),
for every proposal. -/
theorem rtDecidePD_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential E]
    [CharZero E] (F : UE) (Ls : List (ℚ × UE)) (e : UE) (ans : Bool)
    (h : rtDecidePD F Ls e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1)
    (hRF : RealizesF x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rtDecidePD at h
  split_ifs at h with hd
  obtain ⟨ρ', hR', -, hv'⟩ := normDep_spec e hd x ρ hRF hG
  rw [← hv']
  exact rtDecideP_spec _ _ _ ans h x ρ' hx hR'

/-- **`rtDecideP` after the normalization of a radical of a rational radicand**
(`RNG.rnRun`: `y = root(n, P/(M Q))` replaced by `y′/G` with `y′ = root(n, P H)`,
`Gⁿ = M Q H`), the proposal rewritten by the same replacement. -/
def rtDecidePN (F : UE) (Ls : List (ℚ × UE)) (e : UE) : Option Bool :=
  match RNG.stepD e with
  | some (y, t, _) =>
    RNG.rnRun (rtDecideP (repl y t F) (Ls.map fun p ↦ (p.1, repl y t p.2))) e
  | none => none

/-- **`rtDecideP`, else `rtDecidePN`.** -/
def rtDecidePR (F : UE) (Ls : List (ℚ × UE)) (e : UE) : Option Bool :=
  (rtDecideP F Ls e).orElse fun _ ↦ rtDecidePN F Ls e

lemma rtDecideP_ok (F : UE) (Ls : List (ℚ × UE)) : UOK (rtDecideP F Ls) :=
  fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦ rtDecideP_spec F Ls e ans h x ρ hx hR

lemma rtDecidePR_ok (F : UE) (Ls : List (ℚ × UE)) : UOK (rtDecidePR F Ls) := by
  intro e ans h
  unfold rtDecidePR at h
  rcases orElse_some_T h with h | h
  · exact rtDecideP_ok F Ls e ans h
  · unfold rtDecidePN at h
    split at h
    · next y t _ _ => exact RNG.rnRun_ok _ (rtDecideP_ok _ _) e ans h
    · cases h

/-- **Every answer of `rtDecidePR` is the decision**, for every proposal, in the shape of
`uDecideS_spec`. -/
theorem rtDecidePR_spec (F : UE) (Ls : List (ℚ × UE)) (e : UE) (ans : Bool)
    (h : rtDecidePR F Ls e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) :=
  rtDecidePR_ok F Ls e ans h Kc E hC hconst x ρ hx hR hG

/-- **`rtDecidePR` after `normDep`**, the proposal normalized by the same plan. -/
def rtDecidePRD (F : UE) (Ls : List (ℚ × UE)) (e : UE) : Option Bool :=
  if depOK e then
    rtDecidePR ((depPlan e).sub F) (Ls.map fun p ↦ (p.1, (depPlan e).sub p.2)) (normDep e)
  else none

/-- **Every answer of `rtDecidePRD` is the decision in the function semantics** (`RealizesF`),
for every proposal. -/
theorem rtDecidePRD_spec (F : UE) (Ls : List (ℚ × UE)) (e : UE) (ans : Bool)
    (h : rtDecidePRD F Ls e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hRF : RealizesF x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold rtDecidePRD at h
  split_ifs at h with hd
  obtain ⟨ρ', hR', hG', hv'⟩ := normDep_spec e hd x ρ hRF hG
  rw [← hv']
  exact rtDecidePR_spec _ _ _ ans h hC hconst x ρ' hx hR' hG'

/-- An arctangent node in an expression of at most `260` constructors (the tool's choice). -/
def atanGate (e : UE) : Bool :=
  decide (uSize e ≤ 260) && e.nodes.any fun n ↦ match n with
    | .atan _ => true
    | _ => false

/-- **When to try the tower candidate early** (the tool's choice, no part of a theorem): an
arctangent with a radical of a transcendental radicand (`rtGate`) or with a square root in its
argument (`AX.axGate`). -/
def atanRadGate (e : UE) : Bool :=
  atanGate e && (rtGate e || AX.axGate e)

end RTX

end Uni
