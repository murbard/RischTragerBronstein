import RischTragerBronstein.Mixed.UnifiedConstPrimKK
import RischTragerBronstein.Mixed.UnifiedCxL
import RischTragerBronstein.Mixed.RatFuncCRoots

/-!
# Towers over `ℚ(λ)(x)`, `λ = log c` the logarithm of a rational constant (a154)

`5^(2 + 3/x)/x⁷ = exp(λ (2 + 3/x))/x⁷`, `2^(3 + 5/(11x + 7))/(11x + 7)⁶`, `log(3x)/(log x + 1)`
read as `(λ + log x)/(log x + 1)` with `λ = log 3`, `(log 2 + log x) log(x + 1)`: an expression
whose nodes are the constant node `λ = log(cst c)` (`c ≠ 1`, transcendental over `ℚ` by the fifth
clause of `Realizes`; true of the real logarithm by Hermite–Lindemann, `SchanuelReal.lean`) and
one or two tower nodes over `ℚ(λ)(x)`:

* `one`: a primitive `log u` or `atan u`, `u ∈ ℚ(λ)(x)` (`Tower.decidePrim`);
* `hexp1`: a hyperexponential `exp a`, `a ∈ ℚ(λ)(x)` (`Tower.decideHexpNF`; `cʳ⁽ˣ⁾` with `r`
  rational: `exp(λ r)`, `(exp(λ r))′ = λ r′ exp(λ r)`);
* `two`: two primitives (`Tower.decide3`, `prim2`);
* `hp`: a primitive and a hyperexponential (`Tower.decide3`, `hexpPrim`);
* `ep`: a primitive and an exponential of a polynomial (`Tower.decide3`, `expPrim`);
* `eh`: a hyperexponential and an exponential of a polynomial (`Tower.decide3`, `expHexp`),

all over the computable field `RFC.RatFuncC ℚ` (natural-number test and rational roots of
`RatFuncCRoots.lean`), embedded in the constants by `RFC.evalHom` (`λ ↦ ρ(log c)`).

* `frL` (`frL_val`): a rational function of `x` over `ℚ(λ)`;
* `lamFor` (`lamFor_spec`), **`lamDecide`**, **`lamDecide_ok : UOK lamDecide`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace UE

/-- A rational function of `x` over a field `R`, the node `rl` read as the constant `lam`. -/
def frL {R : Type*} [Field R] [DecidableEq R] (rl : UE) (lam : R) :
    UE → Option (CPoly R × CPoly R)
  | .x => some ([0, 1], [1])
  | .cst q => some ([((q : ℚ) : R)], [1])
  | .add a b => (frL rl lam a).bind fun u ↦ (frL rl lam b).bind fun v ↦
      some (CPoly.add (CPoly.mul u.1 v.2) (CPoly.mul v.1 u.2), CPoly.mul u.2 v.2)
  | .mul a b => (frL rl lam a).bind fun u ↦ (frL rl lam b).bind fun v ↦
      some (CPoly.mul u.1 v.1, CPoly.mul u.2 v.2)
  | .neg a => (frL rl lam a).bind fun u ↦ some (CPoly.neg u.1, u.2)
  | .inv a => (frL rl lam a).bind fun u ↦ if CPoly.isZero u.1 then none else some (u.2, u.1)
  | .log a => if UE.log a = rl then some ([lam], [1]) else none
  | .root _ _ => none
  | .exp _ => none
  | .atan _ => none

lemma frL_val {R : Type*} [Field R] [DecidableEq R] [CharZero R]
    {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E)
    (rl : UE) (lam : R) (ι : R →+* E) (hι : ι lam = ρ rl)
    (hinj : ∀ P : R[X], eval₂ ι x P = 0 → P = 0) :
    ∀ (e : UE) (w : CPoly R × CPoly R), frL rl lam e = some w →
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
    obtain ⟨hu0, hua⟩ := frL_val x ρ rl lam ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := frL_val x ρ rl lam ι hι hinj b v hv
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
    obtain ⟨hu0, hua⟩ := frL_val x ρ rl lam ι hι hinj a u hu
    obtain ⟨hv0, hvb⟩ := frL_val x ρ rl lam ι hι hinj b v hv
    have hu1 : eval₂ ι x (toPoly u.2) ≠ 0 := fun h0 ↦ hu0 (hinj _ h0)
    have hv1 : eval₂ ι x (toPoly v.2) ≠ 0 := fun h0 ↦ hv0 (hinj _ h0)
    refine ⟨by rw [toPoly_mul]; exact mul_ne_zero hu0 hv0, ?_⟩
    rw [UE.val, hua, hvb, toPoly_mul, toPoly_mul, eval₂_mul, eval₂_mul]
    field_simp
  | .neg a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frL_val x ρ rl lam ι hι hinj a u hu
    exact ⟨hu0, by rw [UE.val, hua, toPoly_neg, eval₂_neg, neg_div]⟩
  | .inv a, w, h => by
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hz
    obtain rfl := Option.some.inj h
    obtain ⟨hu0, hua⟩ := frL_val x ρ rl lam ι hι hinj a u hu
    have hn0 : toPoly u.1 ≠ 0 := fun h0 ↦ hz ((CPoly.isZero_iff _).mpr h0)
    exact ⟨hn0, by rw [UE.val, hua, inv_div]⟩
  | .log a, w, h => by
    by_cases hr : UE.log a = rl
    · rw [frL, if_pos hr] at h
      obtain rfl := Option.some.inj h
      refine ⟨by simp [CPoly.toPoly], ?_⟩
      rw [UE.val, hr, ← hι]
      simp [CPoly.toPoly]
    · rw [frL, if_neg hr] at h
      cases h
  | .root _ _, _, h | .exp _, _, h | .atan _, _, h => by cases h

end UE

/-- The constant `λ` and the field `ℚ(λ)`. -/
abbrev QL := RFC.RatFuncC ℚ

/-- The atoms: `1 ↦ t₁`, `2 ↦ t₂`, `3 ↦ λ` (and `2 ↦ λ` with one tower node). -/
def lamFor (c : ℚ) (sh : PKKShape) (e : UE) : Option Bool :=
  let rl : UE := .log (.cst c)
  let lam : QL := RFC.tvar
  let cs := csKK lam lam
  match sh with
  | .one isA u =>
    (UE.frL rl lam u).bind fun w ↦
      let η := etaCR isA w
      let Iη := CPoly.integrateRational η.1 η.2
      if etaCOK isA w η && CPoly.rationalCheck η.1 η.2 Iη && !CPoly.isZero Iη.r then
        (toMEc (atomKK1 rl rl (primNodeNF isA u)) e).map fun tr ↦
          Tower.decidePrim η.1 η.2 Iη cs tr
      else none
  | .exp1 _ => none
  | .hexp1 arg =>
    (UE.frL rl lam arg).bind fun w ↦
      let η := etaExpR w
      let μ := Tower.hexpMuR η.1 η.2
      if etaExpOK w η && (Tower.Tower2Spec.hyperexp η.1 η.2 μ).certs then
        (toMEc (atomKK1 rl rl (.exp arg : UE)) e).map fun tr ↦
          Tower.decideHexpNF η.1 η.2 μ cs tr
      else none
  | .two isA₁ u₁ isA₂ u₂ =>
    (UE.frL rl lam u₁).bind fun w₁ ↦ (UE.frL rl lam u₂).bind fun w₂ ↦
      let η₁ := etaCR isA₁ w₁
      let η₂ := etaCR isA₂ w₂
      let I₁ := CPoly.integrateRational η₁.1 η₁.2
      let I₂ := CPoly.integrateRational η₂.1 η₂.2
      let sp := Tower.Tower3Spec.prim2 η₁.1 η₁.2 η₂.1 η₂.2 I₁ I₂
      if etaCOK isA₁ w₁ η₁ && etaCOK isA₂ w₂ η₂ && sp.certs then
        (toMEc (atomKK2 rl rl (primNodeNF isA₁ u₁) (primNodeNF isA₂ u₂)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none
  | .ep isA u arg =>
    (UE.frL rl lam u).bind fun w ↦ (UE.polyL rl arg).bind fun a ↦
      let η := etaCR isA w
      let Iη := CPoly.integrateRational η.1 η.2
      let sp := Tower.Tower3Spec.expPrim η.1 η.2 Iη a
      if etaCOK isA w η && sp.certs then
        (toMEc (atomKK2 rl rl (primNodeNF isA u) (.exp arg : UE)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none
  | .exp2 _ _ => none
  | .hp isA u arg =>
    (UE.frL rl lam u).bind fun w₁ ↦ (UE.frL rl lam arg).bind fun w₂ ↦
      let η := etaCR isA w₁
      let Iη := CPoly.integrateRational η.1 η.2
      let G := etaExpR w₂
      let μ := Tower.hexpMuR G.1 G.2
      let sp := Tower.Tower3Spec.hexpPrim η.1 η.2 Iη G.1 G.2 μ
      if etaCOK isA w₁ η && etaExpOK w₂ G && sp.certs then
        (toMEc (atomKK2 rl rl (primNodeNF isA u) (.exp arg : UE)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none
  | .eh argH argE =>
    (UE.frL rl lam argH).bind fun w₁ ↦ (UE.polyL rl argE).bind fun a ↦
      let H := etaExpR w₁
      let μ := Tower.hexpMuR H.1 H.2
      let sp := Tower.Tower3Spec.expHexp H.1 H.2 μ a
      if etaExpOK w₁ H && sp.certs then
        (toMEc (atomKK2 rl rl (.exp argH : UE) (.exp argE : UE)) e).map fun tr ↦
          Tower.decide3 sp cs tr
      else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 3200000 in
/-- **Correctness of `lamFor`** for the shapes over `ℚ(λ)`. -/
theorem lamFor_spec (c : ℚ) (hc1 : c ≠ 1) (sh : PKKShape) (e : UE) (ans : Bool)
    (h : lamFor c sh e = some ans)
    (hsub : ∀ s ∈ e.nodes, s ∈ UE.log (.cst c) :: UE.log (.cst c) :: sh.nodes)
    (hmem : ∀ s ∈ UE.log (.cst c) :: sh.nodes, s ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  have hlm : UE.log (.cst c) ∈ e.nodes := hmem _ (List.mem_cons_self ..)
  have hlam := hR.2.2.1 (.cst c) hlm
  have hl' : (ρ (.log (.cst c)))′ = 0 := by
    rw [hlam.1]
    change ((c : E))′ / (c : E) = 0
    rw [Differential.deriv_ratCast_L, zero_div]
  have hz : RFC.Transc (algebraMap ℚ E) (ρ (.log (.cst c))) := hR.2.2.2.2 c hlm hc1
  obtain ⟨ι, hιdef⟩ : ∃ ι : QL →+* E, ι = RFC.evalHom hz := ⟨_, rfl⟩
  have hιg : ι RFC.tvar = ρ (.log (.cst c)) := by rw [hιdef]; exact RFC.evalHom_tvar hz
  have hιc : ∀ r, (ι r)′ = 0 := fun r ↦ by rw [hιdef]; exact evalHom_deriv _ hl' hz r
  letI : Differential QL := ⟨0⟩
  have hinj : ∀ P : QL[X], eval₂ ι x P = 0 → P = 0 :=
    fun P hP ↦ Tower.transc_x (R := QL) (fun _ ↦ rfl) ι hιc x hx P hP
  have hsh : ∀ s ∈ sh.nodes, s ∈ e.nodes := fun s hs ↦ hmem s (List.mem_cons_of_mem _ hs)
  have hpl : ∀ (a : UE) (p : CPoly QL), UE.polyL (.log (.cst c)) a = some p →
      UE.val x ρ a = eval₂ ι x (toPoly p) :=
    fun a p hp ↦ UE.polyL_val x ρ (.log (.cst c)) ι hιg a p hp
  unfold lamFor at h
  cases sh with
  | one isA u =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨hok, hrc⟩, hr0⟩ := hchk
    obtain ⟨hw0, hwv⟩ := UE.frL_val x ρ _ _ ι hιg hinj u w hw
    have hm : primNodeNF isA u ∈ e.nodes := hsh _ (List.mem_singleton.mpr rfl)
    have htd := etaC_deriv x ρ hx ι hιc hinj isA u w _ hw0 hwv hok e hR hm
    have key := Tower.decidePrim_spec (R := QL) (L := E) (fun _ ↦ rfl) _ _ _ hrc hr0
      ι x (ρ (primNodeNF isA u)) hιc hx htd
      (genKK1 hC x ρ e _ _ _ hsub hl' hl' hG) (csKK RFC.tvar RFC.tvar) tr
    rw [ev_atomKK1 ι x ρ _ _ _ _ _ hιg hιg e tr htr] at key
    exact key.symm
  | exp1 arg => cases h
  | hexp1 arg =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hcert⟩ := hchk
    obtain ⟨hw0, hwv⟩ := UE.frL_val x ρ _ _ ι hιg hinj arg w hw
    have hm : UE.exp arg ∈ e.nodes := hsh _ (List.mem_singleton.mpr rfl)
    have htd := etaExpK_deriv x ρ hx ι hιc hinj arg w _ hw0 hwv hok e hR hm
    have hτ0 := (hR.2.1 arg hm).2
    have key := Tower.decideHexpNF_spec (R := QL) (L := E) (fun _ ↦ rfl) _ _ _ hcert
      ι x (ρ (.exp arg)) hιc hx htd hτ0 (genKK1 hC x ρ e _ _ _ hsub hl' hl' hG) (csKK RFC.tvar RFC.tvar) tr
    rw [ev_atomKK1 ι x ρ _ _ _ _ _ hιg hιg e tr htr] at key
    exact key.symm
  | two isA₁ u₁ isA₂ u₂ =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w₂, hw₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hok₁, hok₂⟩, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := UE.frL_val x ρ _ _ ι hιg hinj u₁ w₁ hw₁
    obtain ⟨hw₂0, hw₂v⟩ := UE.frL_val x ρ _ _ ι hιg hinj u₂ w₂ hw₂
    have hm₁ : primNodeNF isA₁ u₁ ∈ e.nodes := hsh _ (List.mem_cons_self ..)
    have hm₂ : primNodeNF isA₂ u₂ ∈ e.nodes :=
      hsh _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA₁ u₁ w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have ht₂ := etaC_deriv x ρ hx ι hιc hinj isA₂ u₂ w₂ _ hw₂0 hw₂v hok₂ e hR hm₂
    have key := Tower.decide3_prim2_spec (R := QL) (L := E) (fun _ ↦ rfl) _ _ _ _ _ _
      hcert ι x (ρ (primNodeNF isA₁ u₁)) (ρ (primNodeNF isA₂ u₂)) hιc hx ht₁ ht₂
      (genKK2 hC x ρ e _ _ _ _ hsub hl' hl' hG) (csKK RFC.tvar RFC.tvar) tr
    rw [ev_atomKK2 ι x ρ _ _ _ _ _ _ hιg hιg e tr htr] at key
    exact key.symm
  | ep isA u arg =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hcert⟩ := hchk
    obtain ⟨hw0, hwv⟩ := UE.frL_val x ρ _ _ ι hιg hinj u w hw
    have hm₁ : primNodeNF isA u ∈ e.nodes := hsh _ (List.mem_cons_self ..)
    have hm₂ : UE.exp arg ∈ e.nodes :=
      hsh _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA u w _ hw0 hwv hok e hR hm₁
    have hτ := hR.2.1 arg hm₂
    have ht₂ : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
      rw [hτ.1, hpl arg a ha, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decide3_expPrim_spec (R := QL) (L := E) (fun _ ↦ rfl) _ _ _ a
      hcert ι x (ρ (primNodeNF isA u)) (ρ (.exp arg)) hιc hx ht₁ ht₂ hτ.2
      (genKK2 hC x ρ e _ _ _ _ hsub hl' hl' hG) (csKK RFC.tvar RFC.tvar) tr
    rw [ev_atomKK2 ι x ρ _ _ _ _ _ _ hιg hιg e tr htr] at key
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
    obtain ⟨hw₁0, hw₁v⟩ := UE.frL_val x ρ _ _ ι hιg hinj u w₁ hw₁
    obtain ⟨hw₂0, hw₂v⟩ := UE.frL_val x ρ _ _ ι hιg hinj arg w₂ hw₂
    have hm₁ : primNodeNF isA u ∈ e.nodes := hsh _ (List.mem_cons_self ..)
    have hm₂ : UE.exp arg ∈ e.nodes :=
      hsh _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA u w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have ht₂ := etaExpK_deriv x ρ hx ι hιc hinj arg w₂ _ hw₂0 hw₂v hok₂ e hR hm₂
    have hcert' := hcert
    simp only [Tower.Tower3Spec.certs, Bool.and_eq_true, Bool.not_eq_true'] at hcert'
    have h₁0 : ρ (primNodeNF isA u) ≠ 0 :=
      prim_ne_zero_of_cert ι x _ hinj _ _ _ hcert'.1.1.1.1.1 hcert'.1.1.1.1.2 ht₁
    have h₂0 := (hR.2.1 arg hm₂).2
    have key := Tower.decide3_hexpPrim_spec (R := QL) (L := E) (fun _ ↦ rfl)
      _ _ _ _ _ _ hcert ι x (ρ (primNodeNF isA u)) (ρ (.exp arg)) hιc hx ht₁ ht₂ h₁0 h₂0
      (genKK2 hC x ρ e _ _ _ _ hsub hl' hl' hG) (csKK RFC.tvar RFC.tvar) tr
    rw [ev_atomKK2 ι x ρ _ _ _ _ _ _ hιg hιg e tr htr] at key
    exact key.symm
  | eh argH argE =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok₁, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := UE.frL_val x ρ _ _ ι hιg hinj argH w₁ hw₁
    have hm₁ : UE.exp argH ∈ e.nodes := hsh _ (List.mem_cons_self ..)
    have hm₂ : UE.exp argE ∈ e.nodes :=
      hsh _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaExpK_deriv x ρ hx ι hιc hinj argH w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have hτ₁ := hR.2.1 argH hm₁
    have hτ₂ := hR.2.1 argE hm₂
    have ht₂ : (ρ (.exp argE))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp argE) := by
      rw [hτ₂.1, hpl argE a ha, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decide3_expHexp_spec (R := QL) (L := E) (fun _ ↦ rfl)
      _ _ _ a hcert ι x (ρ (.exp argH)) (ρ (.exp argE)) hιc hx ht₁ ht₂ hτ₁.2 hτ₂.2
      (genKK2 hC x ρ e _ _ _ _ hsub hl' hl' hG) (csKK RFC.tvar RFC.tvar) tr
    rw [ev_atomKK2 ι x ρ _ _ _ _ _ _ hιg hιg e tr htr] at key
    exact key.symm

end Spec

/-- The tower node as a primitive `(isA, u)`, not the constant node. -/
def lamPrim : UE → Option (Bool × UE)
  | .log (.cst _) => none
  | .log u => some (false, u)
  | .atan u => some (true, u)
  | _ => none

/-- Candidate shapes for the tower nodes `ts` (at most two). -/
def lamShapesOf (ts : List UE) : List PKKShape :=
  match ts with
  | [t] =>
    match lamPrim t, t with
    | some p, _ => [.one p.1 p.2]
    | none, .exp a => [.hexp1 a]
    | _, _ => []
  | [t₁, t₂] =>
    match lamPrim t₁, lamPrim t₂, t₁, t₂ with
    | some p₁, some p₂, _, _ => [.two p₁.1 p₁.2 p₂.1 p₂.2]
    | some p₁, none, _, .exp a => [.hp p₁.1 p₁.2 a, .ep p₁.1 p₁.2 a]
    | none, some p₂, .exp a, _ => [.hp p₂.1 p₂.2 a, .ep p₂.1 p₂.2 a]
    | none, none, .exp a₁, .exp a₂ => [.eh a₁ a₂, .eh a₂ a₁]
    | _, _, _, _ => []
  | _ => []

/-- **Towers of height one or two over `ℚ(λ)(x)`, `λ = log c`** (one constant logarithm node,
`c ≠ 1`): the shapes read from the other nodes, the first that answers. -/
def lamDecide (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  match ns.filterMap (fun s ↦ match s with
      | .log (.cst c) => some c
      | _ => none) with
  | [c] =>
    if c = 1 then none else
    let ts := ns.filter fun s ↦ !decide (s = .log (.cst c))
    (lamShapesOf ts).findSome? fun sh ↦
      if (sh.nodes.all fun s ↦ decide (s ∈ ts)) && (ts.all fun s ↦ decide (s ∈ sh.nodes))
      then lamFor c sh e else none
  | _ => none

/-- **`lamDecide` is correct (`Uni.UOK`)**: no hypothesis beyond `Realizes` (whose fifth clause
says `log c` is transcendental) and `Gen`. -/
theorem lamDecide_ok : UOK lamDecide := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold lamDecide at h
  dsimp only at h
  split at h
  · rename_i c hcs
    split_ifs at h with hc1
    obtain ⟨sh, -, hsh⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at hsh with hnd
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnd
    obtain ⟨hA, hB⟩ := hnd
    have hcm : UE.log (.cst c) ∈ e.nodes.eraseDups := by
      have : c ∈ (e.nodes.eraseDups.filterMap fun s ↦ match s with
          | .log (.cst c) => some c
          | _ => none) := by rw [hcs]; exact List.mem_singleton_self c
      obtain ⟨s, hs, hsc⟩ := List.mem_filterMap.mp this
      match s, hsc with
      | .log (.cst c'), hsc => cases hsc; exact hs
    refine lamFor_spec c hc1 sh e ans hsh (fun s hs ↦ ?_) (fun s hs ↦ ?_) hC x ρ hx hR hG
    · have hs' : s ∈ e.nodes.eraseDups := List.mem_eraseDups.mpr hs
      by_cases hsc : s = .log (.cst c)
      · rw [hsc]; exact List.mem_cons_self ..
      · have : s ∈ e.nodes.eraseDups.filter fun s ↦ !decide (s = .log (.cst c)) :=
          List.mem_filter.mpr ⟨hs', by simp [hsc]⟩
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hB s this))
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact List.mem_eraseDups.mp hcm
      · exact List.mem_eraseDups.mp (List.mem_filter.mp (hA s hs)).1
  · cases h

end Uni
