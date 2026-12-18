import RischTragerBronstein.Mixed.LogConstRw
import RischTragerBronstein.Mixed.UnifiedLogK
import RischTragerBronstein.Mixed.ExpLaurentDecide

/-!
# Towers over `ℚ(λ₁, λ₂)(x)`: two independent constant logarithms (a158)

`log(2x) log(3x)` read as `(λ₁ + log x)(λ₂ + log x)`, `log(2x)/log(3x)`, Rubi's
`(3 log(5x¹⁹) + 2)/(11 log(13x¹⁷) + 7)`: the expression has the two constant nodes
`λ₁ = log(cst c₁)`, `λ₂ = log(cst c₂)`, `c₁`, `c₂` positive and multiplicatively independent
(`baseOK [c₁, c₂]`, checked from the prime factorizations), and one or two tower nodes over
`ℚ(λ₁, λ₂)(x)`, decided by the shapes of `LamTower.lean` over the computable field
`QLL = RFC.RatFuncC (RFC.RatFuncC ℚ)` (`λ₁ = tvar`, `λ₂ = algebraMap tvar`).

`Realizes` only says that each `log c` is transcendental over `ℚ`; the algebraic independence of
`log c₁` and `log c₂` is the named hypothesis **`Lam2Hyp`** (`log c₂` transcendental over `ℚ`,
`log c₁` over `ℚ(log c₂)`):

* `frL2` (`frL2_val`), `polyL2` (`polyL2_val`): rational functions and polynomials of `x` over
  `ℚ(λ₁, λ₂)`;
* `lam2For` (`lam2For_spec`), **`lam2Decide`**, **`lam2Decide_ok : UOKL2 lam2Decide`**: correct
  in every realization satisfying `Lam2Hyp`;
* **`RM.lam2Hyp_real`**: `Lam2Hyp` holds for the functions (`Uni.lam2_transc_real`, Schanuel's
  theorem); **`RM.uokl2_real`**: a decider proved `UOKL2` decides the functions;
  **`RM.lam2Read_real`**: `lam2Decide` on a reading decides the function of the reading.

The decider uses no axiom (`lam2Decide_ok`: `propext`, `Classical.choice`, `Quot.sound`); the
real-model theorems use `RTB.Schanuel.schanuel`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace UE

/-- A rational function of `x` over a field `R`, the nodes `rl₁`, `rl₂` read as `l₁`, `l₂`. -/
def frL2 {R : Type*} [Field R] [DecidableEq R] (rl₁ rl₂ : UE) (l₁ l₂ : R) :
    UE → Option (CPoly R × CPoly R)
  | .x => some ([0, 1], [1])
  | .cst q => some ([((q : ℚ) : R)], [1])
  | .add a b => (frL2 rl₁ rl₂ l₁ l₂ a).bind fun u ↦ (frL2 rl₁ rl₂ l₁ l₂ b).bind fun v ↦
      some (CPoly.add (CPoly.mul u.1 v.2) (CPoly.mul v.1 u.2), CPoly.mul u.2 v.2)
  | .mul a b => (frL2 rl₁ rl₂ l₁ l₂ a).bind fun u ↦ (frL2 rl₁ rl₂ l₁ l₂ b).bind fun v ↦
      some (CPoly.mul u.1 v.1, CPoly.mul u.2 v.2)
  | .neg a => (frL2 rl₁ rl₂ l₁ l₂ a).bind fun u ↦ some (CPoly.neg u.1, u.2)
  | .inv a => (frL2 rl₁ rl₂ l₁ l₂ a).bind fun u ↦
      if CPoly.isZero u.1 then none else some (u.2, u.1)
  | .log a => if UE.log a = rl₁ then some ([l₁], [1])
      else if UE.log a = rl₂ then some ([l₂], [1]) else none
  | .root _ _ => none
  | .exp _ => none
  | .atan _ => none

lemma frL2_val {R : Type*} [Field R] [DecidableEq R] [CharZero R]
    {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)
    (rl₁ rl₂ : UE) (l₁ l₂ : R) (ι : R →+* E) (hι₁ : ι l₁ = ρ rl₁) (hι₂ : ι l₂ = ρ rl₂)
    (hinj : ∀ P : R[X], eval₂ ι x P = 0 → P = 0) :
    ∀ (e : UE) (w : CPoly R × CPoly R), frL2 rl₁ rl₂ l₁ l₂ e = some w →
      toPoly w.2 ≠ 0 ∧ UE.val x ρ e = eval₂ ι x (toPoly w.1) / eval₂ ι x (toPoly w.2)
  | .x, w, h => by
    obtain rfl := Option.some.inj h
    exact ⟨by simp [CPoly.toPoly], by simp [UE.val, CPoly.toPoly]⟩
  | .cst q, w, h => by
    obtain rfl := Option.some.inj h
    exact ⟨by simp [CPoly.toPoly], by simp [UE.val, CPoly.toPoly]⟩
  | .add a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ hinj a u hu
    obtain ⟨hv0, hvb⟩ := frL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, toPoly_add, toPoly_mul, toPoly_mul, toPoly_mul, eval₂_add, eval₂_mul,
      eval₂_mul, eval₂_mul]
    field_simp
  | .mul a b, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ hinj a u hu
    obtain ⟨hv0, hvb⟩ := frL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul]
    field_simp
  | .neg a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ hinj a u hu
    exact ⟨hu0, by rw [UE.val, hua, toPoly_neg, eval₂_neg, neg_div]⟩
  | .inv a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ hinj a u hu
    have hn0 : toPoly u.1 ≠ 0 := fun h0 ↦ hz ((CPoly.isZero_iff _).mpr h0)
    exact ⟨hn0, by rw [UE.val, hua, inv_div]⟩
  | .log a, w, h => by
    by_cases hr : UE.log a = rl₁
    · rw [frL2, if_pos hr] at h
      obtain rfl := Option.some.inj h
      refine ⟨by simp [CPoly.toPoly], ?_⟩
      rw [UE.val, hr, ← hι₁]
      simp [CPoly.toPoly]
    · by_cases hr₂ : UE.log a = rl₂
      · rw [frL2, if_neg hr, if_pos hr₂] at h
        obtain rfl := Option.some.inj h
        refine ⟨by simp [CPoly.toPoly], ?_⟩
        rw [UE.val, hr₂, ← hι₂]
        simp [CPoly.toPoly]
      · rw [frL2, if_neg hr, if_neg hr₂] at h
        cases h
  | .root _ _, _, h | .exp _, _, h | .atan _, _, h => by cases h

/-- A polynomial in `x` over a field `R`, the nodes `rl₁`, `rl₂` read as `l₁`, `l₂`. -/
def polyL2 {R : Type*} [Field R] [DecidableEq R] (rl₁ rl₂ : UE) (l₁ l₂ : R) :
    UE → Option (CPoly R)
  | .x => some [0, 1]
  | .cst q => some [((q : ℚ) : R)]
  | .add a b => (polyL2 rl₁ rl₂ l₁ l₂ a).bind fun p ↦ (polyL2 rl₁ rl₂ l₁ l₂ b).bind fun q ↦
      some (CPoly.add p q)
  | .mul a b => (polyL2 rl₁ rl₂ l₁ l₂ a).bind fun p ↦ (polyL2 rl₁ rl₂ l₁ l₂ b).bind fun q ↦
      some (CPoly.mul p q)
  | .neg a => (polyL2 rl₁ rl₂ l₁ l₂ a).bind fun p ↦ some (CPoly.neg p)
  | .inv a => (polyL2 rl₁ rl₂ l₁ l₂ a).bind fun p ↦
      match trim p with
      | [c] => some [c⁻¹]
      | _ => none
  | .log a => if UE.log a = rl₁ then some [l₁]
      else if UE.log a = rl₂ then some [l₂] else none
  | .root _ _ => none
  | .exp _ => none
  | .atan _ => none

lemma polyL2_val {R : Type*} [Field R] [DecidableEq R] [CharZero R]
    {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)
    (rl₁ rl₂ : UE) (l₁ l₂ : R) (ι : R →+* E) (hι₁ : ι l₁ = ρ rl₁) (hι₂ : ι l₂ = ρ rl₂) :
    ∀ (a : UE) (p : CPoly R), polyL2 rl₁ rl₂ l₁ l₂ a = some p →
      UE.val x ρ a = eval₂ ι x (toPoly p)
  | .x, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, CPoly.toPoly]
  | .cst q, p, h => by
    obtain rfl := Option.some.inj h
    simp [UE.val, CPoly.toPoly]
  | .add a b, p, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ a u hu,
      polyL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ b v hv, toPoly_add, eval₂_add]
  | .mul a b, p, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ a u hu,
      polyL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ b v hv, toPoly_mul, eval₂_mul]
  | .neg a, p, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [UE.val, polyL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ a u hu, toPoly_neg, eval₂_neg]
  | .inv a, p, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    have hv := polyL2_val x ρ rl₁ rl₂ l₁ l₂ ι hι₁ hι₂ a u hu
    split at h
    · rename_i c hc
      obtain rfl := Option.some.inj h
      have ht : toPoly u = C c := by rw [← toPoly_trim, hc]; simp [CPoly.toPoly]
      rw [UE.val, hv, ht, eval₂_C]
      simp [CPoly.toPoly]
    · cases h
  | .log a, p, h => by
    by_cases hr : UE.log a = rl₁
    · rw [polyL2, if_pos hr] at h
      obtain rfl := Option.some.inj h
      rw [UE.val, hr, ← hι₁]
      simp [CPoly.toPoly]
    · by_cases hr₂ : UE.log a = rl₂
      · rw [polyL2, if_neg hr, if_pos hr₂] at h
        obtain rfl := Option.some.inj h
        rw [UE.val, hr₂, ← hι₂]
        simp [CPoly.toPoly]
      · rw [polyL2, if_neg hr, if_neg hr₂] at h
        cases h
  | .root _ _, _, h | .exp _, _, h | .atan _, _, h => by cases h

end UE

/-- The constants `λ₁`, `λ₂` and the field `ℚ(λ₂)(λ₁)`. -/
abbrev QL2 := RFC.RatFuncC (RFC.RatFuncC ℚ)

/-- `λ₁ = log c₁`, the outer variable. -/
def lam2L : QL2 := RFC.tvar

/-- `λ₂ = log c₂`, the inner variable. -/
def lam2M : QL2 := algebraMap (RFC.RatFuncC ℚ) QL2 RFC.tvar

/-- **The named hypothesis**: for multiplicatively independent positive rationals `c₁`, `c₂`
whose logarithms are nodes, `log c₂` is transcendental over `ℚ` and `log c₁` over `ℚ(log c₂)`
(i.e. `log c₁`, `log c₂` are algebraically independent; true of the real logarithms by
Schanuel's theorem, `RM.lam2Hyp_real`). -/
def Lam2Hyp {E : Type*} [Field E] [CharZero E] (ρ : UE → E) (e : UE) : Prop :=
  ∀ c₁ c₂ : ℚ, UE.log (.cst c₁) ∈ e.nodes → UE.log (.cst c₂) ∈ e.nodes →
    baseOK [c₁, c₂] = true →
    ∃ hM : RFC.Transc (algebraMap ℚ E) (ρ (.log (.cst c₂))),
      RFC.Transc (RFC.evalHom hM) (ρ (.log (.cst c₁)))

/-- A decision function correct on every realization satisfying `Lam2Hyp`. -/
def UOKL2 (D : UE → Option Bool) : Prop :=
  ∀ (e₀ : UE) (ans : Bool), D e₀ = some ans →
    ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
    [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
    (∀ c : K', c′ = 0) → (∀ z : F', z′ = 0 → z ∈ Set.range (algebraMap K' F')) →
    ∀ (x : F') (ρ : UE → F'), x′ = 1 → UE.Realizes x ρ e₀ → UE.Gen K' x ρ e₀ →
    Lam2Hyp ρ e₀ →
    (ans = true ↔ HasElementaryIntegral (UE.val x ρ e₀))

/-- The atoms: `1 ↦ t₁`, `2 ↦ t₂`, then `λ₁`, `λ₂`. -/
def lam2For (c₁ c₂ : ℚ) (sh : PKKShape) (e : UE) : Option Bool :=
  let r₁ : UE := .log (.cst c₁)
  let r₂ : UE := .log (.cst c₂)
  let cs := csKK lam2L lam2M
  match sh with
  | .one isA u =>
    (UE.frL2 r₁ r₂ lam2L lam2M u).bind fun w ↦
      let η := etaCR isA w
      let Iη := CPoly.integrateRational η.1 η.2
      if etaCOK isA w η && CPoly.rationalCheck η.1 η.2 Iη && !CPoly.isZero Iη.r then
        (toMEc (atomKK1 r₁ r₂ (primNodeNF isA u)) e).map fun tr ↦
          Tower.decidePrim η.1 η.2 Iη cs tr
      else none
  | .exp1 _ => none
  | .hexp1 arg =>
    (UE.frL2 r₁ r₂ lam2L lam2M arg).bind fun w ↦
      let η := etaExpR w
      let μ := Tower.hexpMuR η.1 η.2
      if etaExpOK w η && (Tower.Tower2Spec.hyperexp η.1 η.2 μ).certs then
        (toMEc (atomKK1 r₁ r₂ (.exp arg : UE)) e).map fun tr ↦
          Tower.decideHexpNF η.1 η.2 μ cs tr
      else none
  | .two isA₁ u₁ isA₂ u₂ =>
    (UE.frL2 r₁ r₂ lam2L lam2M u₁).bind fun w₁ ↦ (UE.frL2 r₁ r₂ lam2L lam2M u₂).bind fun w₂ ↦
      let η₁ := etaCR isA₁ w₁
      let η₂ := etaCR isA₂ w₂
      let I₁ := CPoly.integrateRational η₁.1 η₁.2
      let I₂ := CPoly.integrateRational η₂.1 η₂.2
      let sp := Tower.Tower3Spec.prim2 η₁.1 η₁.2 η₂.1 η₂.2 I₁ I₂
      if etaCOK isA₁ w₁ η₁ && etaCOK isA₂ w₂ η₂ && sp.certs then
        (toMEc (atomKK2 r₁ r₂ (primNodeNF isA₁ u₁) (primNodeNF isA₂ u₂)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none
  | .ep isA u arg =>
    (UE.frL2 r₁ r₂ lam2L lam2M u).bind fun w ↦ (UE.polyL2 r₁ r₂ lam2L lam2M arg).bind fun a ↦
      let η := etaCR isA w
      let Iη := CPoly.integrateRational η.1 η.2
      let sp := Tower.Tower3Spec.expPrim η.1 η.2 Iη a
      if etaCOK isA w η && sp.certs then
        (toMEc (atomKK2 r₁ r₂ (primNodeNF isA u) (.exp arg : UE)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none
  | .exp2 _ _ => none
  | .hp isA u arg =>
    (UE.frL2 r₁ r₂ lam2L lam2M u).bind fun w₁ ↦ (UE.frL2 r₁ r₂ lam2L lam2M arg).bind fun w₂ ↦
      let η := etaCR isA w₁
      let Iη := CPoly.integrateRational η.1 η.2
      let G := etaExpR w₂
      let μ := Tower.hexpMuR G.1 G.2
      let sp := Tower.Tower3Spec.hexpPrim η.1 η.2 Iη G.1 G.2 μ
      if etaCOK isA w₁ η && etaExpOK w₂ G && sp.certs then
        (toMEc (atomKK2 r₁ r₂ (primNodeNF isA u) (.exp arg : UE)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none
  | .eh argH argE =>
    (UE.frL2 r₁ r₂ lam2L lam2M argH).bind fun w₁ ↦
      (UE.polyL2 r₁ r₂ lam2L lam2M argE).bind fun a ↦
      let H := etaExpR w₁
      let μ := Tower.hexpMuR H.1 H.2
      let sp := Tower.Tower3Spec.expHexp H.1 H.2 μ a
      if etaExpOK w₁ H && sp.certs then
        (toMEc (atomKK2 r₁ r₂ (.exp argH : UE) (.exp argE : UE)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
/-- **Correctness of `lam2For`** over `ℚ(λ₂)(λ₁)`, given the embedding of the two constants. -/
theorem lam2For_spec (c₁ c₂ : ℚ) (sh : PKKShape) (e : UE) (ans : Bool)
    (h : lam2For c₁ c₂ sh e = some ans)
    (hsub : ∀ s ∈ e.nodes, s ∈ UE.log (.cst c₁) :: UE.log (.cst c₂) :: sh.nodes)
    (hmem : ∀ s ∈ sh.nodes, s ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) (hl₁' : (ρ (.log (.cst c₁)))′ = 0) (hl₂' : (ρ (.log (.cst c₂)))′ = 0)
    (hM : RFC.Transc (algebraMap ℚ E) (ρ (.log (.cst c₂))))
    (hL : RFC.Transc (RFC.evalHom hM) (ρ (.log (.cst c₁)))) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  obtain ⟨ι, hιdef⟩ : ∃ ι : QL2 →+* E, ι = RFC.evalHom hL := ⟨_, rfl⟩
  have hι₁ : ι lam2L = ρ (.log (.cst c₁)) := by rw [hιdef]; exact RFC.evalHom_tvar hL
  have hι₂ : ι lam2M = ρ (.log (.cst c₂)) := by
    rw [hιdef, lam2M, RFC.evalHom_cst, RFC.evalHom_tvar]
  have hMc : ∀ k, (RFC.evalHom hM k)′ = 0 := fun k ↦ evalHom_deriv _ hl₂' hM k
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact evalHomG_deriv _ hMc _ hl₁' hL r
  letI : Differential QL2 := ⟨0⟩
  have hinj : ∀ P : QL2[X], eval₂ ι x P = 0 → P = 0 :=
    fun P hP ↦ Tower.transc_x (R := QL2) (fun _ ↦ rfl) ι hιc x hx P hP
  have hpl : ∀ (a : UE) (p : CPoly QL2),
      UE.polyL2 (.log (.cst c₁)) (.log (.cst c₂)) lam2L lam2M a = some p →
      UE.val x ρ a = eval₂ ι x (toPoly p) :=
    fun a p hp ↦ UE.polyL2_val x ρ _ _ _ _ ι hι₁ hι₂ a p hp
  unfold lam2For at h
  cases sh with
  | one isA u =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨hok, hrc⟩, hr0⟩ := hchk
    obtain ⟨hw0, hwv⟩ := UE.frL2_val x ρ _ _ _ _ ι hι₁ hι₂ hinj u w hw
    have hm : primNodeNF isA u ∈ e.nodes := hmem _ (List.mem_singleton.mpr rfl)
    have htd := etaC_deriv x ρ hx ι hιc hinj isA u w _ hw0 hwv hok e hR hm
    have key := Tower.decidePrim_spec (R := QL2) (L := E) (fun _ ↦ rfl) _ _ _ hrc hr0
      ι x (ρ (primNodeNF isA u)) hιc hx htd
      (genKK1 hC x ρ e _ _ _ hsub hl₁' hl₂' hG) (csKK lam2L lam2M) tr
    rw [ev_atomKK1 ι x ρ _ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | exp1 arg => cases h
  | hexp1 arg =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hcert⟩ := hchk
    obtain ⟨hw0, hwv⟩ := UE.frL2_val x ρ _ _ _ _ ι hι₁ hι₂ hinj arg w hw
    have hm : UE.exp arg ∈ e.nodes := hmem _ (List.mem_singleton.mpr rfl)
    have htd := etaExpK_deriv x ρ hx ι hιc hinj arg w _ hw0 hwv hok e hR hm
    have hτ0 := (hR.2.1 arg hm).2
    have key := Tower.decideHexpNF_spec (R := QL2) (L := E) (fun _ ↦ rfl) _ _ _ hcert
      ι x (ρ (.exp arg)) hιc hx htd hτ0 (genKK1 hC x ρ e _ _ _ hsub hl₁' hl₂' hG)
      (csKK lam2L lam2M) tr
    rw [ev_atomKK1 ι x ρ _ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | two isA₁ u₁ isA₂ u₂ =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w₂, hw₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hok₁, hok₂⟩, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := UE.frL2_val x ρ _ _ _ _ ι hι₁ hι₂ hinj u₁ w₁ hw₁
    obtain ⟨hw₂0, hw₂v⟩ := UE.frL2_val x ρ _ _ _ _ ι hι₁ hι₂ hinj u₂ w₂ hw₂
    have hm₁ : primNodeNF isA₁ u₁ ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : primNodeNF isA₂ u₂ ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA₁ u₁ w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have ht₂ := etaC_deriv x ρ hx ι hιc hinj isA₂ u₂ w₂ _ hw₂0 hw₂v hok₂ e hR hm₂
    have key := Tower.decide3_prim2_spec (R := QL2) (L := E) (fun _ ↦ rfl) _ _ _ _ _ _
      hcert ι x (ρ (primNodeNF isA₁ u₁)) (ρ (primNodeNF isA₂ u₂)) hιc hx ht₁ ht₂
      (genKK2 hC x ρ e _ _ _ _ hsub hl₁' hl₂' hG) (csKK lam2L lam2M) tr
    rw [ev_atomKK2 ι x ρ _ _ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | ep isA u arg =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hcert⟩ := hchk
    obtain ⟨hw0, hwv⟩ := UE.frL2_val x ρ _ _ _ _ ι hι₁ hι₂ hinj u w hw
    have hm₁ : primNodeNF isA u ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : UE.exp arg ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA u w _ hw0 hwv hok e hR hm₁
    have hτ := hR.2.1 arg hm₂
    have ht₂ : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
      rw [hτ.1, hpl arg a ha, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decide3_expPrim_spec (R := QL2) (L := E) (fun _ ↦ rfl) _ _ _ a
      hcert ι x (ρ (primNodeNF isA u)) (ρ (.exp arg)) hιc hx ht₁ ht₂ hτ.2
      (genKK2 hC x ρ e _ _ _ _ hsub hl₁' hl₂' hG) (csKK lam2L lam2M) tr
    rw [ev_atomKK2 ι x ρ _ _ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | exp2 arg₁ arg₂ => cases h
  | hp isA u arg =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w₂, hw₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hok₁, hok₂⟩, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := UE.frL2_val x ρ _ _ _ _ ι hι₁ hι₂ hinj u w₁ hw₁
    obtain ⟨hw₂0, hw₂v⟩ := UE.frL2_val x ρ _ _ _ _ ι hι₁ hι₂ hinj arg w₂ hw₂
    have hm₁ : primNodeNF isA u ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : UE.exp arg ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA u w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have ht₂ := etaExpK_deriv x ρ hx ι hιc hinj arg w₂ _ hw₂0 hw₂v hok₂ e hR hm₂
    have hcert' := hcert
    simp only [Tower.Tower3Spec.certs, Bool.and_eq_true, Bool.not_eq_true'] at hcert'
    have h₁0 : ρ (primNodeNF isA u) ≠ 0 :=
      prim_ne_zero_of_cert ι x _ hinj _ _ _ hcert'.1.1.1.1.1 hcert'.1.1.1.1.2 ht₁
    have h₂0 := (hR.2.1 arg hm₂).2
    have key := Tower.decide3_hexpPrim_spec (R := QL2) (L := E) (fun _ ↦ rfl)
      _ _ _ _ _ _ hcert ι x (ρ (primNodeNF isA u)) (ρ (.exp arg)) hιc hx ht₁ ht₂ h₁0 h₂0
      (genKK2 hC x ρ e _ _ _ _ hsub hl₁' hl₂' hG) (csKK lam2L lam2M) tr
    rw [ev_atomKK2 ι x ρ _ _ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | eh argH argE =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok₁, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := UE.frL2_val x ρ _ _ _ _ ι hι₁ hι₂ hinj argH w₁ hw₁
    have hm₁ : UE.exp argH ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : UE.exp argE ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaExpK_deriv x ρ hx ι hιc hinj argH w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have hτ₁ := hR.2.1 argH hm₁
    have hτ₂ := hR.2.1 argE hm₂
    have ht₂ : (ρ (.exp argE))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp argE) := by
      rw [hτ₂.1, hpl argE a ha, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decide3_expHexp_spec (R := QL2) (L := E) (fun _ ↦ rfl)
      _ _ _ a hcert ι x (ρ (.exp argH)) (ρ (.exp argE)) hιc hx ht₁ ht₂ hτ₁.2 hτ₂.2
      (genKK2 hC x ρ e _ _ _ _ hsub hl₁' hl₂' hG) (csKK lam2L lam2M) tr
    rw [ev_atomKK2 ι x ρ _ _ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm

end Spec

/-- The constants `c` of the nodes `log(cst c)`, without repetition. -/
def lam2Consts (ns : List UE) : List ℚ :=
  ns.filterMap fun s ↦ match s with
    | .log (.cst c) => some c
    | _ => none

/-- **Towers of height one or two over `ℚ(λ₁, λ₂)(x)`**, `λᵢ = log cᵢ` (exactly two constant
logarithm nodes, `c₁`, `c₂` positive and multiplicatively independent, `baseOK`): the shapes of
`lamShapesOf` read from the other nodes, the first that answers. -/
def lam2Decide (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  match lam2Consts ns with
  | [c₁, c₂] =>
    if baseOK [c₁, c₂] then
      let ts := ns.filter fun s ↦ !decide (s = .log (.cst c₁)) && !decide (s = .log (.cst c₂))
      (lamShapesOf ts).findSome? fun sh ↦
        if (sh.nodes.all fun s ↦ decide (s ∈ ts)) && (ts.all fun s ↦ decide (s ∈ sh.nodes))
        then lam2For c₁ c₂ sh e else none
    else none
  | _ => none

lemma mem_lam2Consts {ns : List UE} {c : ℚ} (h : c ∈ lam2Consts ns) : UE.log (.cst c) ∈ ns := by
  obtain ⟨s, hs, hsc⟩ := List.mem_filterMap.mp h
  match s, hsc with
  | .log (.cst c'), hsc => cases hsc; exact hs

/-- **`lam2Decide` is correct under `Lam2Hyp`** (`UOKL2`). -/
theorem lam2Decide_ok : UOKL2 lam2Decide := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG hH
  unfold lam2Decide at h
  dsimp only at h
  split at h
  · rename_i c₁ c₂ hcs
    split_ifs at h with hb
    obtain ⟨sh, -, hsh⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at hsh with hnd
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnd
    obtain ⟨hA, hB⟩ := hnd
    have hm₁ : UE.log (.cst c₁) ∈ e.nodes :=
      List.mem_eraseDups.mp (mem_lam2Consts (by rw [hcs]; exact List.mem_cons_self ..))
    have hm₂ : UE.log (.cst c₂) ∈ e.nodes :=
      List.mem_eraseDups.mp (mem_lam2Consts (by rw [hcs]; simp))
    have hd : ∀ c : ℚ, UE.log (.cst c) ∈ e.nodes → (ρ (.log (.cst c)))′ = 0 := by
      intro c hc
      rw [(hR.2.2.1 (.cst c) hc).1]
      change ((c : F'))′ / (c : F') = 0
      rw [Differential.deriv_ratCast_L, zero_div]
    obtain ⟨hM, hL⟩ := hH c₁ c₂ hm₁ hm₂ hb
    refine lam2For_spec c₁ c₂ sh e ans hsh (fun s hs ↦ ?_) (fun s hs ↦ ?_) hC x ρ hx hR hG
      (hd c₁ hm₁) (hd c₂ hm₂) hM hL
    · have hs' : s ∈ e.nodes.eraseDups := List.mem_eraseDups.mpr hs
      by_cases hs₁ : s = .log (.cst c₁)
      · rw [hs₁]; exact List.mem_cons_self ..
      · by_cases hs₂ : s = .log (.cst c₂)
        · rw [hs₂]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · have : s ∈ e.nodes.eraseDups.filter fun s ↦
              !decide (s = .log (.cst c₁)) && !decide (s = .log (.cst c₂)) :=
            List.mem_filter.mpr ⟨hs', by simp [hs₁, hs₂]⟩
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hB s this))
    · exact List.mem_eraseDups.mp (List.mem_filter.mp (hA s hs)).1
  · cases h

/-! ### The functions: `Lam2Hyp` by Schanuel's theorem -/

namespace RM

open RTB.Germ RTB.Germ.Mer

variable {z₀ : ℂ} {ov : UE → Option ℂ}

/-- Multiplicative independence from `baseOK`. -/
lemma baseOK_indep {c₁ c₂ : ℚ} (hb : baseOK [c₁, c₂] = true) :
    0 < c₁ ∧ 0 < c₂ ∧ ∀ p q : ℤ, c₁ ^ p = c₂ ^ q → p = 0 ∧ q = 0 := by
  have hpos : ∀ c ∈ [c₁, c₂], 0 < c := by
    have := hb
    simp only [baseOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this.1
  have h₁ : 0 < c₁ := hpos c₁ (by simp)
  have h₂ : 0 < c₂ := hpos c₂ (by simp)
  refine ⟨h₁, h₂, fun p q hpq ↦ ?_⟩
  have hz := prod_one_zero [(c₁, p), (c₂, -q)] (by simpa using hb) (by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg]
    rw [hpq]; exact mul_inv_cancel₀ (zpow_ne_zero _ h₂.ne'))
  exact ⟨hz (c₁, p) (by simp), by simpa using hz (c₂, -q) (by simp)⟩

/-- The function of a constant logarithm node: `log c`, `c > 0`, the real logarithm. -/
lemma ρR_logc {e : UE} (hg : Good z₀ ov e) {c : ℚ} (hc : 0 < c)
    (hm : UE.log (.cst c) ∈ e.nodes) :
    ρR z₀ ov e (.log (.cst c)) = algebraMap ℂ (RF z₀ ov e) ((Real.log c : ℝ) : ℂ) := by
  rw [ρR_const hm (c := ((Real.log c : ℝ) : ℂ)) ?_ (good_of_node e hg _ hm)]
  funext z
  change Complex.log ((c : ℚ) : ℂ) = _
  rw [Complex.ofReal_log (by exact_mod_cast hc.le)]
  push_cast; rfl

/-- **`Lam2Hyp` holds for the functions**: `log c₁`, `log c₂` algebraically independent for
multiplicatively independent positive rationals (`Uni.lam2_transc_real`, from Schanuel's
theorem). -/
theorem lam2Hyp_real (e : UE) (hg : Good z₀ ov e) : Lam2Hyp (ρR z₀ ov e) e := by
  intro c₁ c₂ hm₁ hm₂ hb
  obtain ⟨h₁, h₂, hind⟩ := baseOK_indep hb
  letI : Algebra ℝ (RF z₀ ov e) :=
    ((algebraMap ℂ (RF z₀ ov e)).comp Complex.ofRealHom).toAlgebra
  have hr : ∀ c : ℚ, 0 < c → UE.log (.cst c) ∈ e.nodes →
      ρR z₀ ov e (.log (.cst c)) = algebraMap ℝ (RF z₀ ov e) (Real.log c) :=
    fun c hc hm ↦ ρR_logc hg hc hm
  obtain ⟨hM, hL⟩ := lam2_transc_real (E := RF z₀ ov e) h₁ h₂ hind
  rw [hr c₁ h₁ hm₁]
  revert hM hL
  rw [hr c₂ h₂ hm₂]
  exact fun hM hL ↦ ⟨hM, hL⟩

/-- **A decider proved `UOKL2` decides the functions** (`Lam2Hyp` by Schanuel's theorem). -/
theorem uokl2_real {D : UE → Option Bool} (hD : UOKL2 D) {e : UE} {ans : Bool}
    (h : D e = some ans) (z₀ : ℂ) (ov : UE → Option ℂ) (hg : Good z₀ ov e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov e) := by
  letI := cDiff
  haveI := DF_diffAlg (T z₀ ov e)
  exact hD e ans h ℂ (RF z₀ ov e) (fun _ ↦ rfl) (DF_const _) (xR z₀ ov e) (ρR z₀ ov e)
    (xR_deriv e) (realizes_R e hg) (gen_R e hg) (lam2Hyp_real e hg)

/-- **`lam2Decide` on the reading `lcRead b e`** (or any reading) decides the function of the
reading, whose real values are those of the input where the arguments of its logarithms are
nonzero (`lcRead_rv`). -/
theorem lam2Read_real (e : UE) {ans : Bool} (h : lam2Decide e = some ans)
    (z₀ : ℂ) (ov : UE → Option ℂ) (hg : Good z₀ ov e) :
    ans = true ↔ HasElementaryIntegral (gR z₀ ov e) :=
  uokl2_real lam2Decide_ok h z₀ ov hg

end RM

end Uni
