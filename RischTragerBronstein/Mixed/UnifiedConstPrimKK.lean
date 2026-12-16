import RischTragerBronstein.Mixed.UnifiedEulerK

/-!
# Multi-constant primitive & exponential towers over `ℚ(κ₁, κ₂)`

An expression mixing two algebraic constants `κ₁ = root n₁ C₁` (`C₁ = c₁ ∈ ℚ`),
`κ₂ = root n₂ C₂` (`C₂ = c₂ ∈ ℚ`) — including `ℚ(i, √d)` from trigonometric readings `runTrigG` /
`runTrigN` — with height-2 and height-3 primitive (`log u`, `atan u`, `u ∈ ℚ(κ₁, κ₂)(x)`),
polynomial-exponential (`exp a`, `a ∈ ℚ(κ₁, κ₂)[x]`), and hyperexponential (`exp v`,
`v ∈ ℚ(κ₁, κ₂)(x)`) tower generators is decided over the checked primitive-element number field
`K = NFC.NF M = ℚ[γ]/(M)` (`γ = κ₂ + t κ₁`, certified by `kkCheck` across every irreducible factor
`f₁` of `k₁^{n₁} − c₁`):

* `frC` (`frC_val`): rational functions of `x` over any constant field `R` with a constant map;
* `etaC`, `etaCR`, `etaCOK` (`etaC_deriv`): checked derivatives of `log u` (`u′/u`) and `atan u`
  (`u′/(1 + u²)`) over `R`;
* `PKKShape` (`pkkFor`, `pkkFor_spec`): `one` (`Tower.decidePrim`), `exp1` (`Tower.decideExp`),
  `hexp1` (`Tower.decideHexp`), `two` (`Tower3Spec.prim2`), `ep` (`Tower3Spec.expPrim`),
  `exp2` (`Tower.decideExpExp`), `hp` (`Tower3Spec.hexpPrim`), `eh` (`Tower3Spec.expHexp`);
* **`pkkDecide`**, **`pkkDecide_ok : UOK pkkDecide`**;
* **`tDecidePKK`** (`tDecidePKK_spec`) and **`tDecidePKKN`** (`tDecidePKKN_spec`): trigonometric
  integrands with an algebraic constant and `log`/`atan`/`exp` (`sin(x) log(x + √2)`,
  `cos(x)/(x + √2)`, `(sin(x) log(x + √2))′`, `cos(x) exp(1/(x + √2))`);
* **`uDecideEulerPKK`**, **`uDecideEulerPKK_ok : UOK`**: generalized Euler conics composed with
  `pkkDecide` (`log(x + √(3 x² + √2))`, `√(3 x² + √2) eˣ`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-! ### Tower shapes beside two algebraic constants `(κ₁, κ₂)` -/

/-- Tower shapes over `ℚ(κ₁, κ₂)(x)`. -/
inductive PKKShape
  | one (isA : Bool) (u : UE)
  | exp1 (arg : UE)
  | hexp1 (arg : UE)
  | two (isA₁ : Bool) (u₁ : UE) (isA₂ : Bool) (u₂ : UE)
  | ep (isA : Bool) (u : UE) (arg : UE)
  | exp2 (arg₁ arg₂ : UE)
  | hp (isA : Bool) (u : UE) (arg : UE)
  | eh (argH argE : UE)

def PKKShape.nodes : PKKShape → List UE
  | .one isA u => [primNodeNF isA u]
  | .exp1 arg => [.exp arg]
  | .hexp1 arg => [.exp arg]
  | .two isA₁ u₁ isA₂ u₂ => [primNodeNF isA₁ u₁, primNodeNF isA₂ u₂]
  | .ep isA u arg => [primNodeNF isA u, .exp arg]
  | .exp2 arg₁ arg₂ => [.exp arg₁, .exp arg₂]
  | .hp isA u arg => [primNodeNF isA u, .exp arg]
  | .eh argH argE => [.exp argH, .exp argE]

/-- Constant map for two arbitrary root nodes `rκ₁, rκ₂`. -/
def kkCstU {R : Type*} (rκ₁ rκ₂ : UE) (k₁ k₂ : R) (s : UE) : Option R :=
  if s = rκ₁ then some k₁ else if s = rκ₂ then some k₂ else none

lemma kkCstU_spec {R E : Type*} (rκ₁ rκ₂ : UE) (k₁ k₂ : R) (ρ : UE → E)
    (ι : R → E) (h₁ : ι k₁ = ρ rκ₁) (h₂ : ι k₂ = ρ rκ₂) :
    ∀ s r, kkCstU rκ₁ rκ₂ k₁ k₂ s = some r → ι r = ρ s := by
  intro s r hs
  unfold kkCstU at hs
  split_ifs at hs with hs₁ hs₂
  · obtain rfl := Option.some.inj hs; rw [hs₁, h₁]
  · obtain rfl := Option.some.inj hs; rw [hs₂, h₂]

/-- Atom map for 1 tower node `t₁` and 2 constants `rκ₁, rκ₂`: `1 ↦ t₁`, `2 ↦ κ₁`, `3 ↦ κ₂`. -/
def atomKK1 (rκ₁ rκ₂ t₁ : UE) (s : UE) : Option ℕ :=
  if s = t₁ then some 1
  else if s = rκ₁ then some 2
  else if s = rκ₂ then some 3 else none

/-- Atom map for 2 tower nodes `t₁, t₂` and 2 constants `rκ₁, rκ₂`:
`1 ↦ t₁`, `2 ↦ t₂`, `3 ↦ κ₁`, `4 ↦ κ₂`. -/
def atomKK2 (rκ₁ rκ₂ t₁ t₂ : UE) (s : UE) : Option ℕ :=
  if s = t₁ then some 1
  else if s = t₂ then some 2
  else if s = rκ₁ then some 3
  else if s = rκ₂ then some 4 else none

/-- Decision over `NFC.NF M` for one factor `f₁` of `k₁^{n₁} − c₁` checked by `kkCheck`. -/
def pkkFor (f₁ M : CPoly ℚ) (n₂ : ℕ) (c₂ t : ℚ) (r₁ r₂ : CPoly ℚ)
    (rκ₁ rκ₂ : UE) (sh : PKKShape) (e : UE) : Option Bool :=
  if hf₁ : Kron.irredQ f₁ = true then
    if hM : Kron.irredQ M = true then
      haveI : Fact (Irreducible (toPoly f₁)) := ⟨Kron.irredQ_sound f₁ hf₁⟩
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      if kkCheck f₁ M n₂ c₂ t r₁ r₂ then
        let k₁ := NFC.mk M r₁
        let k₂ := NFC.mk M r₂
        let cst := kkCstU rκ₁ rκ₂ k₁ k₂
        let cs := csKK k₁ k₂
        match sh with
        | .one isA u =>
          (frC cst u).bind fun w ↦
            let η := etaCR isA w
            let Iη := CPoly.integrateRational η.1 η.2
            if etaCOK isA w η && CPoly.rationalCheck η.1 η.2 Iη && !CPoly.isZero Iη.r then
              (toMEc (atomKK1 rκ₁ rκ₂ (primNodeNF isA u)) e).map fun tr ↦
                Tower.decidePrim η.1 η.2 Iη cs tr
            else none
        | .exp1 arg =>
          (polyC cst arg).bind fun a ↦
            if trim (CPoly.deriv a) = [] then none
            else (toMEc (atomKK1 rκ₁ rκ₂ (.exp arg : UE)) e).map fun tr ↦
              Tower.decideExp a cs tr
        | .hexp1 arg =>
          (frC cst arg).bind fun w ↦
            let η := etaExpR w
            let μ := Tower.hexpMuR η.1 η.2
            if etaExpOK w η && (Tower.Tower2Spec.hyperexp η.1 η.2 μ).certs then
              (toMEc (atomKK1 rκ₁ rκ₂ (.exp arg : UE)) e).map fun tr ↦
                Tower.decideHexpNF η.1 η.2 μ cs tr
            else none
        | .two isA₁ u₁ isA₂ u₂ =>
          (frC cst u₁).bind fun w₁ ↦ (frC cst u₂).bind fun w₂ ↦
            let η₁ := etaCR isA₁ w₁
            let η₂ := etaCR isA₂ w₂
            let I₁ := CPoly.integrateRational η₁.1 η₁.2
            let I₂ := CPoly.integrateRational η₂.1 η₂.2
            let sp := Tower.Tower3Spec.prim2 η₁.1 η₁.2 η₂.1 η₂.2 I₁ I₂
            if etaCOK isA₁ w₁ η₁ && etaCOK isA₂ w₂ η₂ && sp.certs then
              (toMEc (atomKK2 rκ₁ rκ₂ (primNodeNF isA₁ u₁) (primNodeNF isA₂ u₂)) e).map fun tr ↦
                Tower.decide3 sp cs tr
            else none
        | .ep isA u arg =>
          (frC cst u).bind fun w ↦ (polyC cst arg).bind fun a ↦
            let η := etaCR isA w
            let Iη := CPoly.integrateRational η.1 η.2
            let sp := Tower.Tower3Spec.expPrim η.1 η.2 Iη a
            if etaCOK isA w η && sp.certs then
              (toMEc (atomKK2 rκ₁ rκ₂ (primNodeNF isA u) (.exp arg : UE)) e).map fun tr ↦
                Tower.decide3 sp cs tr
            else none
        | .exp2 arg₁ arg₂ =>
          (polyC cst arg₁).bind fun a₁ ↦ (polyC cst arg₂).bind fun a₂ ↦
            if trim (CPoly.deriv a₁) = [] then none
            else if trim (CPoly.deriv a₂) = [] then none
            else if Tower.expIndZCheck (NFC.ratTest M) a₁ a₂ then
              (toMEc (atomKK2 rκ₁ rκ₂ (.exp arg₁ : UE) (.exp arg₂ : UE)) e).map fun tr ↦
                Tower.decideExpExp a₁ a₂ cs tr
            else none
        | .hp isA u arg =>
          (frC cst u).bind fun w₁ ↦ (frC cst arg).bind fun w₂ ↦
            let η := etaCR isA w₁
            let Iη := CPoly.integrateRational η.1 η.2
            let G := etaExpR w₂
            let μ := Tower.hexpMuR G.1 G.2
            let sp := Tower.Tower3Spec.hexpPrim η.1 η.2 Iη G.1 G.2 μ
            if etaCOK isA w₁ η && etaExpOK w₂ G && sp.certs then
              (toMEc (atomKK2 rκ₁ rκ₂ (primNodeNF isA u) (.exp arg : UE)) e).map fun tr ↦
                Tower.decide3 sp cs tr
            else none
        | .eh argH argE =>
          (frC cst argH).bind fun w₁ ↦ (polyC cst argE).bind fun a ↦
            let H := etaExpR w₁
            let μ := Tower.hexpMuR H.1 H.2
            let sp := Tower.Tower3Spec.expHexp H.1 H.2 μ a
            if etaExpOK w₁ H && sp.certs then
              (toMEc (atomKK2 rκ₁ rκ₂ (.exp argH : UE) (.exp argE : UE)) e).map fun tr ↦
                Tower.decide3 sp cs tr
            else none
      else none
    else none
  else none

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

lemma genKK1 (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (e κ₁ κ₂ t : UE)
    (hsub : ∀ s ∈ e.nodes, s ∈ [κ₁, κ₂, t]) (h₁ : (ρ κ₁)′ = 0) (h₂ : (ρ κ₂)′ = 0)
    (hG : Gen Kc x ρ e) :
    ∀ z : E, z ∈ Subfield.closure (({x, ρ t} : Set E) ∪ {c : E | c′ = 0}) := by
  intro z
  refine Subfield.closure_le.mpr ?_ (hG z)
  rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
  · exact Subfield.subset_closure (Or.inr (by
      change (algebraMap Kc E k)′ = 0; rw [deriv_algebraMap, hC, map_zero]))
  · exact Subfield.subset_closure (Or.inl (Or.inl rfl))
  · have hs' := hsub s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Subfield.subset_closure (Or.inr h₁)
    · exact Subfield.subset_closure (Or.inr h₂)
    · exact Subfield.subset_closure (Or.inl (Or.inr rfl))

lemma genKK2 (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (e κ₁ κ₂ t₁ t₂ : UE)
    (hsub : ∀ s ∈ e.nodes, s ∈ [κ₁, κ₂, t₁, t₂]) (h₁ : (ρ κ₁)′ = 0) (h₂ : (ρ κ₂)′ = 0)
    (hG : Gen Kc x ρ e) :
    ∀ z : E, z ∈ Subfield.closure (({x, ρ t₁, ρ t₂} : Set E) ∪ {c : E | c′ = 0}) := by
  intro z
  refine Subfield.closure_le.mpr ?_ (hG z)
  rintro w (⟨k, rfl⟩ | rfl | ⟨s, hs, rfl⟩)
  · exact Subfield.subset_closure (Or.inr (by
      change (algebraMap Kc E k)′ = 0; rw [deriv_algebraMap, hC, map_zero]))
  · exact Subfield.subset_closure (Or.inl (Set.mem_insert _ _))
  · have hs' := hsub s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl
    · exact Subfield.subset_closure (Or.inr h₁)
    · exact Subfield.subset_closure (Or.inr h₂)
    · exact Subfield.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Subfield.subset_closure
        (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))

lemma ev_atomKK1 {R : Type*} [Field R] (ι : R →+* E) (x : E) (ρ : UE → E)
    (rκ₁ rκ₂ t₁ : UE) (k₁ k₂ : R) (h₁ : ι k₁ = ρ rκ₁) (h₂ : ι k₂ = ρ rκ₂)
    (e : UE) (tr : ME) (ht : toMEc (atomKK1 rκ₁ rκ₂ t₁) e = some tr) :
    tr.ev (Tower.envE ι x (ρ t₁) (csKK k₁ k₂)) = UE.val x ρ e := by
  refine toMEc_val x ρ _ _ rfl ?_ e tr ht
  intro s k hs
  unfold atomKK1 at hs
  split_ifs at hs with g1 g2 g3 <;> obtain rfl := Option.some.inj hs
  · rw [g1]; rfl
  · rw [g2]; exact h₁
  · rw [g3]; exact h₂

lemma ev_atomKK2 {R : Type*} [Field R] (ι : R →+* E) (x : E) (ρ : UE → E)
    (rκ₁ rκ₂ t₁ t₂ : UE) (k₁ k₂ : R) (h₁ : ι k₁ = ρ rκ₁) (h₂ : ι k₂ = ρ rκ₂)
    (e : UE) (tr : ME) (ht : toMEc (atomKK2 rκ₁ rκ₂ t₁ t₂) e = some tr) :
    tr.ev (Tower.envEE ι x (ρ t₁) (ρ t₂) (csKK k₁ k₂)) = UE.val x ρ e := by
  refine toMEc_val x ρ _ _ rfl ?_ e tr ht
  intro s k hs
  unfold atomKK2 at hs
  split_ifs at hs with g1 g2 g3 g4 <;> obtain rfl := Option.some.inj hs
  · rw [g1]; rfl
  · rw [g2]; rfl
  · rw [g3]; exact h₁
  · rw [g4]; exact h₂

/-- A primitive whose derivative `En(x)/Ed(x)` is certified non-exact cannot vanish in `E`. -/
lemma prim_ne_zero_of_cert {R : Type*} [Field R] [DecidableEq R] [CharZero R]
    (ι : R →+* E) (x t : E) (hinj : ∀ P : R[X], eval₂ ι x P = 0 → P = 0)
    (En Ed : CPoly R) (Iη : CPoly.RationalIntegral R)
    (hrc : CPoly.rationalCheck En Ed Iη = true) (hr0 : CPoly.isZero Iη.r = false)
    (ht : t′ = eval₂ ι x (toPoly En) / eval₂ ι x (toPoly Ed)) : t ≠ 0 := by
  rintro rfl
  rw [Derivation.map_zero] at ht
  have hEd0 : toPoly Ed ≠ 0 := by
    rw [CPoly.rationalCheck, Bool.and_eq_true] at hrc
    exact ((CPoly.hermiteCheck_iff _ _ _).mp hrc.1).1
  have hEdx : eval₂ ι x (toPoly Ed) ≠ 0 := fun h0 ↦ hEd0 (hinj _ h0)
  have hEnx : eval₂ ι x (toPoly En) = 0 :=
    (div_eq_zero_iff.mp ht.symm).resolve_right hEdx
  have hEn0 : toPoly En = 0 := hinj _ hEnx
  letI : Differential R := ⟨0⟩
  letI : Differential R[X] := polynomialOfDeriv (1 : R[X])
  letI : Differential (RatFunc R) := ratFuncOfDeriv (1 : R[X])
  have hDA0 : DifferentialAlgebra R[X] (RatFunc R) := differentialAlgebra_ofFractionRing _ _
  have hDx : ∀ P : R[X], P′ = derivative P :=
    fun P ↦ implicitDeriv_one_of_trivial (fun _ : R ↦ rfl) P
  obtain ⟨hdec, hsq, hdeg⟩ :=
    CPoly.rationalCheck_sound_map (K := RatFunc R) (RingHom.id R) hDx En Ed Iη hrc
  simp only [Polynomial.map_id, hEn0, map_zero, zero_div] at hdec
  simp only [Polynomial.map_id] at hsq hdeg
  have hr_ne : toPoly Iη.r ≠ 0 := fun h0 ↦ by
    rw [(CPoly.isZero_iff _).mpr h0] at hr0; cases hr0
  refine hr_ne (eq_zero_of_deriv_eq_proper_fraction (K := RatFunc R) hDx _ _ hsq hdeg
    (-(algebraMap R[X] (RatFunc R) (toPoly Iη.gn) /
      algebraMap R[X] (RatFunc R) (toPoly Iη.gd) +
      algebraMap R[X] (RatFunc R) (toPoly Iη.Q))) ?_)
  rw [map_neg]
  linear_combination hdec

set_option maxHeartbeats 3200000 in
/-- **Correctness of `pkkFor` for all 8 multi-constant tower shapes over `ℚ(κ₁, κ₂)`.** -/
theorem pkkFor_spec (f₁ M : CPoly ℚ) (n₂ : ℕ) (c₂ t : ℚ) (r₁ r₂ : CPoly ℚ)
    (rκ₁ rκ₂ : UE) (sh : PKKShape) (e : UE) (ans : Bool)
    (h : pkkFor f₁ M n₂ c₂ t r₁ r₂ rκ₁ rκ₂ sh e = some ans)
    (hsub : ∀ s ∈ e.nodes, s ∈ rκ₁ :: rκ₂ :: sh.nodes)
    (hmem : ∀ s ∈ sh.nodes, s ∈ e.nodes)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e)
    (hroot₁ : aeval (ρ rκ₁) (toPoly f₁) = 0) (hpow₂ : ρ rκ₂ ^ n₂ = (c₂ : E))
    (hκ₁' : (ρ rκ₁)′ = 0) (hκ₂' : (ρ rκ₂)′ = 0) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold pkkFor at h
  split_ifs at h with hf₁ hM hk
  haveI : Fact (Irreducible (toPoly f₁)) := ⟨Kron.irredQ_sound f₁ hf₁⟩
  haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
  obtain ⟨ι, hι₁, hι₂, hιc⟩ := kkCheck_embed f₁ M n₂ c₂ t r₁ r₂ hk _ _ hroot₁ hpow₂ hκ₁' hκ₂'
  letI : Differential (NFC.NF M) := ⟨0⟩
  have hinj : ∀ P : (NFC.NF M)[X], eval₂ ι x P = 0 → P = 0 :=
    fun P hP ↦ Tower.transc_x (R := NFC.NF M) (fun _ ↦ rfl) ι hιc x hx P hP
  have hcst := kkCstU_spec rκ₁ rκ₂ (NFC.mk M r₁) (NFC.mk M r₂) ρ ι hι₁ hι₂
  let cs := csKK (NFC.mk M r₁) (NFC.mk M r₂)
  cases sh with
  | one isA u =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨hok, hrc⟩, hr0⟩ := hchk
    obtain ⟨hw0, hwv⟩ := frC_val x ρ _ ι hcst hinj u w hw
    have hm : primNodeNF isA u ∈ e.nodes := hmem _ (List.mem_singleton.mpr rfl)
    have htd := etaC_deriv x ρ hx ι hιc hinj isA u w _ hw0 hwv hok e hR hm
    have key := Tower.decidePrim_spec (R := NFC.NF M) (L := E) (fun _ ↦ rfl) _ _ _ hrc hr0
      ι x (ρ (primNodeNF isA u)) hιc hx htd (genKK1 hC x ρ e rκ₁ rκ₂ _ hsub hκ₁' hκ₂' hG) cs tr
    rw [ev_atomKK1 ι x ρ rκ₁ rκ₂ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | exp1 arg =>
    dsimp only at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hda
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm : UE.exp arg ∈ e.nodes := hmem _ (List.mem_singleton.mpr rfl)
    have hτ := hR.2.1 arg hm
    have htd : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
      rw [hτ.1, polyC_val x ρ _ ι hcst arg a ha, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decideExp_spec (R := NFC.NF M) (L := E) (fun _ ↦ rfl) a hda
      ι x (ρ (.exp arg)) hιc hx htd hτ.2 (genKK1 hC x ρ e rκ₁ rκ₂ _ hsub hκ₁' hκ₂' hG) cs tr
    rw [ev_atomKK1 ι x ρ rκ₁ rκ₂ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | hexp1 arg =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hcert⟩ := hchk
    obtain ⟨hw0, hwv⟩ := frC_val x ρ _ ι hcst hinj arg w hw
    have hm : UE.exp arg ∈ e.nodes := hmem _ (List.mem_singleton.mpr rfl)
    have htd := etaExpK_deriv x ρ hx ι hιc hinj arg w _ hw0 hwv hok e hR hm
    have hτ0 := (hR.2.1 arg hm).2
    have key := Tower.decideHexpNF_spec (R := NFC.NF M) (L := E) (fun _ ↦ rfl) _ _ _ hcert
      ι x (ρ (.exp arg)) hιc hx htd hτ0 (genKK1 hC x ρ e rκ₁ rκ₂ _ hsub hκ₁' hκ₂' hG) cs tr
    rw [ev_atomKK1 ι x ρ rκ₁ rκ₂ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | two isA₁ u₁ isA₂ u₂ =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w₂, hw₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hok₁, hok₂⟩, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := frC_val x ρ _ ι hcst hinj u₁ w₁ hw₁
    obtain ⟨hw₂0, hw₂v⟩ := frC_val x ρ _ ι hcst hinj u₂ w₂ hw₂
    have hm₁ : primNodeNF isA₁ u₁ ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : primNodeNF isA₂ u₂ ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA₁ u₁ w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have ht₂ := etaC_deriv x ρ hx ι hιc hinj isA₂ u₂ w₂ _ hw₂0 hw₂v hok₂ e hR hm₂
    have key := Tower.decide3_prim2_spec (R := NFC.NF M) (L := E) (fun _ ↦ rfl) _ _ _ _ _ _
      hcert ι x (ρ (primNodeNF isA₁ u₁)) (ρ (primNodeNF isA₂ u₂)) hιc hx ht₁ ht₂
      (genKK2 hC x ρ e rκ₁ rκ₂ _ _ hsub hκ₁' hκ₂' hG) cs tr
    rw [ev_atomKK2 ι x ρ rκ₁ rκ₂ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | ep isA u arg =>
    dsimp only at h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hcert⟩ := hchk
    obtain ⟨hw0, hwv⟩ := frC_val x ρ _ ι hcst hinj u w hw
    have hm₁ : primNodeNF isA u ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : UE.exp arg ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaC_deriv x ρ hx ι hιc hinj isA u w _ hw0 hwv hok e hR hm₁
    have hτ := hR.2.1 arg hm₂
    have ht₂ : (ρ (.exp arg))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp arg) := by
      rw [hτ.1, polyC_val x ρ _ ι hcst arg a ha, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decide3_expPrim_spec (R := NFC.NF M) (L := E) (fun _ ↦ rfl) _ _ _ a
      hcert ι x (ρ (primNodeNF isA u)) (ρ (.exp arg)) hιc hx ht₁ ht₂ hτ.2
      (genKK2 hC x ρ e rκ₁ rκ₂ _ _ hsub hκ₁' hκ₂' hG) cs tr
    rw [ev_atomKK2 ι x ρ rκ₁ rκ₂ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | exp2 arg₁ arg₂ =>
    dsimp only at h
    obtain ⟨a₁, ha₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a₂, ha₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hd₁ hd₂ hind
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm₁ : UE.exp arg₁ ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : UE.exp arg₂ ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have hτ₁ := hR.2.1 arg₁ hm₁
    have hτ₂ := hR.2.1 arg₂ hm₂
    have ht₁ : (ρ (.exp arg₁))′ = eval₂ ι x (derivative (toPoly a₁)) * ρ (.exp arg₁) := by
      rw [hτ₁.1, polyC_val x ρ _ ι hcst arg₁ a₁ ha₁, deriv_eval₂_const ι hιc x hx]
    have ht₂ : (ρ (.exp arg₂))′ = eval₂ ι x (derivative (toPoly a₂)) * ρ (.exp arg₂) := by
      rw [hτ₂.1, polyC_val x ρ _ ι hcst arg₂ a₂ ha₂, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decideExpExp_spec (R := NFC.NF M) (L := E) (fun _ ↦ rfl) a₁ a₂ hd₁ hd₂
      (Tower.expIndZCheck_sound (NFC.ratTest M) (NFC.ratTest_ratCast M) hind) ι x
      (ρ (.exp arg₁)) (ρ (.exp arg₂)) hιc hx ht₁ hτ₁.2 ht₂ hτ₂.2
      (genKK2 hC x ρ e rκ₁ rκ₂ _ _ hsub hκ₁' hκ₂' hG) cs tr
    rw [ev_atomKK2 ι x ρ rκ₁ rκ₂ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | hp isA u arg =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w₂, hw₂, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hok₁, hok₂⟩, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := frC_val x ρ _ ι hcst hinj u w₁ hw₁
    obtain ⟨hw₂0, hw₂v⟩ := frC_val x ρ _ ι hcst hinj arg w₂ hw₂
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
    have key := Tower.decide3_hexpPrim_spec (R := NFC.NF M) (L := E) (fun _ ↦ rfl)
      _ _ _ _ _ _ hcert ι x (ρ (primNodeNF isA u)) (ρ (.exp arg)) hιc hx ht₁ ht₂ h₁0 h₂0
      (genKK2 hC x ρ e rκ₁ rκ₂ _ _ hsub hκ₁' hκ₂' hG) cs tr
    rw [ev_atomKK2 ι x ρ rκ₁ rκ₂ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm
  | eh argH argE =>
    dsimp only at h
    obtain ⟨w₁, hw₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hchk
    obtain ⟨tr, htr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok₁, hcert⟩ := hchk
    obtain ⟨hw₁0, hw₁v⟩ := frC_val x ρ _ ι hcst hinj argH w₁ hw₁
    have hm₁ : UE.exp argH ∈ e.nodes := hmem _ (List.mem_cons_self ..)
    have hm₂ : UE.exp argE ∈ e.nodes :=
      hmem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have ht₁ := etaExpK_deriv x ρ hx ι hιc hinj argH w₁ _ hw₁0 hw₁v hok₁ e hR hm₁
    have hτ₁ := hR.2.1 argH hm₁
    have hτ₂ := hR.2.1 argE hm₂
    have ht₂ : (ρ (.exp argE))′ = eval₂ ι x (derivative (toPoly a)) * ρ (.exp argE) := by
      rw [hτ₂.1, polyC_val x ρ _ ι hcst argE a ha, deriv_eval₂_const ι hιc x hx]
    have key := Tower.decide3_expHexp_spec (R := NFC.NF M) (L := E) (fun _ ↦ rfl)
      _ _ _ a hcert ι x (ρ (.exp argH)) (ρ (.exp argE)) hιc hx ht₁ ht₂ hτ₁.2 hτ₂.2
      (genKK2 hC x ρ e rκ₁ rκ₂ _ _ hsub hκ₁' hκ₂' hG) cs tr
    rw [ev_atomKK2 ι x ρ rκ₁ rκ₂ _ _ _ _ hι₁ hι₂ e tr htr] at key
    exact key.symm

end Spec

/-! ### Untrusted primitive-element search for any factor `f₁` and certificate runner -/

/-- Search `(M, t, r₁, r₂)` passing `kkCheck f₁ M n₂ c₂ t r₁ r₂` for an irreducible factor `f₁`. -/
def kkSearchFactor (f₁ : CPoly ℚ) (n₂ : ℕ) (c₂ : ℚ) :
    Option (CPoly ℚ × ℚ × CPoly ℚ × CPoly ℚ) :=
  if hf : Kron.irredQ f₁ = true then
    haveI : Fact (Irreducible (toPoly f₁)) := ⟨Kron.irredQ_sound f₁ hf⟩
    match NFC.extStep f₁ (EllQuad.liftK (powSubC n₂ c₂)) with
    | none => none
    | some ⟨M, hM⟩ =>
      haveI : Fact (Irreducible (toPoly M)) := ⟨Kron.irredQ_sound M hM⟩
      let θs := (NFC.rootsInZ M (EllQuad.liftK f₁)).getD []
      let αs := (NFC.rootsInZ M (EllQuad.liftK (powSubC n₂ c₂))).getD []
      θs.findSome? fun θ ↦ αs.findSome? fun α ↦
        if θ = 0 then none
        else
          let q := (NFC.mk M [0, 1] - α) / θ
          if NFC.ratTest M q then
            let t := q.1.getD 0 0
            if kkCheck f₁ M n₂ c₂ t θ.1 α.1 then some (M, t, θ.1, α.1) else none
          else none
  else none

/-- Run `pkkFor` across every factor `(f₁, M, t, r₁, r₂)` in a certified factorisation
`k₁^{n₁} − c₁ = s₀ ∏ fs`, answering when all factors agree. -/
def runPKK (certs : List (CPoly ℚ × CPoly ℚ × ℚ × CPoly ℚ × CPoly ℚ)) (s₀ : ℚ)
    (n₁ : ℕ) (C₁ : UE) (c₁ : ℚ) (n₂ : ℕ) (C₂ : UE) (c₂ : ℚ) (sh : PKKShape) (e : UE) :
    Option Bool :=
  let rκ₁ := UE.root n₁ C₁
  let rκ₂ := UE.root n₂ C₂
  let fs := certs.map Prod.fst
  if nodesIn e (rκ₁ :: rκ₂ :: sh.nodes) &&
      decide (0 < n₁) && decide (0 < n₂) &&
      (polyOf C₁ == some [c₁]) && (polyOf C₂ == some [c₂]) &&
      isZero (CPoly.sub (CPoly.smul s₀ (fs.foldl CPoly.mul [1])) (powSubC n₁ c₁)) then
    match certs with
    | [] => none
    | (f₀, M₀, t₀, r₁₀, r₂₀) :: cs' =>
      (pkkFor f₀ M₀ n₂ c₂ t₀ r₁₀ r₂₀ rκ₁ rκ₂ sh e).bind fun b ↦
        if cs'.all (fun ⟨f, M, t, r₁, r₂⟩ ↦
            pkkFor f M n₂ c₂ t r₁ r₂ rκ₁ rκ₂ sh e == some b) then
          some b
        else none
  else none

theorem runPKK_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (certs : List (CPoly ℚ × CPoly ℚ × ℚ × CPoly ℚ × CPoly ℚ)) (s₀ : ℚ)
    (n₁ : ℕ) (C₁ : UE) (c₁ : ℚ) (n₂ : ℕ) (C₂ : UE) (c₂ : ℚ) (sh : PKKShape) (e : UE)
    (ans : Bool) (h : runPKK certs s₀ n₁ C₁ c₁ n₂ C₂ c₂ sh e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold runPKK at h
  dsimp only at h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hN, hn₁⟩, hn₂⟩, hpC₁⟩, hpC₂⟩, hprod⟩ := hchk
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  set rκ₁ := UE.root n₁ C₁
  set rκ₂ := UE.root n₂ C₂
  have hκ₁n : ρ rκ₁ ^ n₁ = (c₁ : E) := by
    rw [← P_cst x c₁, ← polyOf_val x ρ C₁ [c₁] hpC₁]
    exact hR.1 n₁ C₁ (hmem _ (List.mem_cons_self ..))
  have hκ₂n : ρ rκ₂ ^ n₂ = (c₂ : E) := by
    rw [← P_cst x c₂, ← polyOf_val x ρ C₂ [c₂] hpC₂]
    exact hR.1 n₂ C₂ (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hκ₁' := kappa_deriv n₁ hn₁ c₁ _ hκ₁n
  have hκ₂' := kappa_deriv n₂ hn₂ c₂ _ hκ₂n
  obtain ⟨f, hfs, hf0⟩ := kappa_root (certs.map Prod.fst) s₀ n₁ hn₁ c₁ hprod _ hκ₁n
  cases certs with
  | nil => cases h
  | cons c₀ cs' =>
    rcases c₀ with ⟨f₀, M₀, t₀, r₁₀, r₂₀⟩
    dsimp only at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hall
    obtain rfl := Option.some.inj h
    obtain ⟨⟨f', M, t, r₁, r₂⟩, hmem_c, rfl⟩ := List.mem_map.mp hfs
    have hfb : pkkFor f' M n₂ c₂ t r₁ r₂ rκ₁ rκ₂ sh e = some b := by
      rcases List.mem_cons.mp hmem_c with h_eq | hc'
      · cases h_eq; exact hb
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall _ hc')
    exact pkkFor_spec f' M n₂ c₂ t r₁ r₂ rκ₁ rκ₂ sh e b hfb hsub
      (fun s hs ↦ hmem s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
      hC x ρ hx hR hG hf0 hκ₂n hκ₁' hκ₂'

/-- Build `certs` for `(n₁, c₁, n₂, c₂)` via `autoK` + `kkSearchFactor`. -/
def buildKKCerts (n₁ : ℕ) (c₁ : ℚ) (n₂ : ℕ) (c₂ : ℚ) :
    Option (List (CPoly ℚ × CPoly ℚ × ℚ × CPoly ℚ × CPoly ℚ) × ℚ) :=
  if 0 < n₁ ∧ n₁ ≤ 12 ∧ 0 < n₂ ∧ n₂ ≤ 12 then
    let (fs, s₀) := autoK n₁ c₁
    (fs.mapM fun f₁ ↦ (kkSearchFactor f₁ n₂ c₂).map fun r ↦ (f₁, r)).map fun cs ↦ (cs, s₀)
  else none

/-- Try running a shape `sh` for either ordering `(κ₁, κ₂)` or `(κ₂, κ₁)`. -/
def tryPKK (n₁ : ℕ) (C₁ : UE) (c₁ : ℚ) (n₂ : ℕ) (C₂ : UE) (c₂ : ℚ)
    (sh : PKKShape) (e : UE) : Option Bool :=
  ((buildKKCerts n₁ c₁ n₂ c₂).bind fun ⟨cs, s₀⟩ ↦
      runPKK cs s₀ n₁ C₁ c₁ n₂ C₂ c₂ sh e).orElse fun _ ↦
    (buildKKCerts n₂ c₂ n₁ c₁).bind fun ⟨cs, s₀⟩ ↦
      runPKK cs s₀ n₂ C₂ c₂ n₁ C₁ c₁ sh e

lemma tryPKK_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (n₁ : ℕ) (C₁ : UE) (c₁ : ℚ) (n₂ : ℕ) (C₂ : UE) (c₂ : ℚ) (sh : PKKShape) (e : UE)
    (ans : Bool) (h : tryPKK n₁ C₁ c₁ n₂ C₂ c₂ sh e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e)
    (hG : Gen Kc x ρ e) : ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold tryPKK at h
  rcases orElse_some_T h with h1 | h2
  · obtain ⟨⟨cs, s₀⟩, -, h1⟩ := Option.bind_eq_some_iff.mp h1
    exact runPKK_spec cs s₀ n₁ C₁ c₁ n₂ C₂ c₂ sh e ans h1 hC x ρ hx hR hG
  · obtain ⟨⟨cs, s₀⟩, -, h2⟩ := Option.bind_eq_some_iff.mp h2
    exact runPKK_spec cs s₀ n₂ C₂ c₂ n₁ C₁ c₁ sh e ans h2 hC x ρ hx hR hG

/-- Candidate shapes read from the non-constant tower nodes `ts` (at most two). -/
def pkkShapesOf (ts : List UE) : List PKKShape :=
  match ts with
  | [t] =>
    match pkPrimNF t, t with
    | some p, _ => [.one p.1 p.2]
    | none, .exp a => [.exp1 a, .hexp1 a]
    | _, _ => []
  | [t₁, t₂] =>
    match pkPrimNF t₁, pkPrimNF t₂, t₁, t₂ with
    | some p₁, some p₂, _, _ => [.two p₁.1 p₁.2 p₂.1 p₂.2]
    | some p₁, none, _, .exp a => [.ep p₁.1 p₁.2 a, .hp p₁.1 p₁.2 a]
    | none, some p₂, .exp a, _ => [.ep p₂.1 p₂.2 a, .hp p₂.1 p₂.2 a]
    | none, none, .exp a₁, .exp a₂ => [.exp2 a₁ a₂, .exp2 a₂ a₁, .eh a₁ a₂, .eh a₂ a₁]
    | _, _, _, _ => []
  | _ => []

/-- **Multi-constant primitive/exponential tower decider over `ℚ(κ₁, κ₂)`.** -/
def pkkDecide (e : UE) : Option Bool :=
  let ns := e.nodes.eraseDups
  match ns.filterMap cstRootOf with
  | [(n₁, C₁, c₁), (n₂, C₂, c₂)] =>
    let ts := ns.filter fun s ↦ !decide (s = .root n₁ C₁) && !decide (s = .root n₂ C₂)
    (pkkShapesOf ts).findSome? fun sh ↦ tryPKK n₁ C₁ c₁ n₂ C₂ c₂ sh e
  | _ => none

/-- **`pkkDecide` is unconditionally sound (`Uni.UOK`).** -/
theorem pkkDecide_ok : UOK pkkDecide := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC _ x ρ hx hR hG
  unfold pkkDecide at h
  dsimp only at h
  split at h
  · obtain ⟨sh, -, hsh⟩ := List.exists_of_findSome?_eq_some h
    exact tryPKK_spec _ _ _ _ _ _ sh e ans hsh hC x ρ hx hR hG
  · cases h

/-! ### Trigonometric wrappers (`ℚ(i, κ)` + `log`/`atan`/`exp`) and Euler conic composition -/

/-- Combined 1- and 2-constant tower decider used inside trigonometric and Euler wrappers. -/
def pkkOr1Decide : UE → Option Bool :=
  eulerOr pkkDecide (eulerOr pk1NFDecide runRatK)

lemma pkkOr1Decide_ok : UOK pkkOr1Decide :=
  eulerOr_ok pkkDecide_ok (eulerOr_ok pk1NFDecide_ok runRatK_ok)

/-- **Single-argument trigonometric integrands with an algebraic constant and `log`/`atan`/`exp`**
(`sin(x) log(x + √2)`, `cos(x)/(x + √2)`, `(sin(x) log(x + √2))′`). -/
def tDecidePKK (b : UE) (e : UT) : Option Bool := runTrigG pkkOr1Decide b e

theorem tDecidePKK_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (b : UE) (e : UT) (ans : Bool) (h : tDecidePKK b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigG_spec pkkOr1Decide pkkOr1Decide_ok b e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **Multi-argument trigonometric integrands with an algebraic constant and `log`/`atan`/`exp`**. -/
def tDecidePKKN (bs : List UE) (e : UTN) : Option Bool := runTrigN pkkOr1Decide bs e

theorem tDecidePKKN_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (bs : List UE) (e : UTN) (ans : Bool) (h : tDecidePKKN bs e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : ℕ → E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow bs))
    (hS : ∀ j < bs.length, (S j)′ = (UE.val x ρ (UTN.arg bs j))′ * C j)
    (hCd : ∀ j < bs.length, (C j)′ = -((UE.val x ρ (UTN.arg bs j))′ * S j))
    (hSC : ∀ j < bs.length, S j ^ 2 + C j ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc
      (insert x (S '' {j | j < bs.length} ∪ C '' {j | j < bs.length} ∪
        ρ '' {s | s ∈ (e.shadow bs).nodes}))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  runTrigN_spec pkkOr1Decide pkkOr1Decide_ok bs e ans h hC x ρ S C hx hR hS hCd hSC hG

/-- **Combined multi-constant tower + generalized Euler conic decider (`UOK`).** -/
def uDecideEulerPKK (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  eulerOr pkkDecide
    (eulerOr pk1NFDecide
      (eulerOr hexpNFDecide
        (eulerKRun (eulerOr pkkDecide (eulerKInner search cert)))))

theorem uDecideEulerPKK_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (uDecideEulerPKK search cert) :=
  eulerOr_ok pkkDecide_ok
    (eulerOr_ok pk1NFDecide_ok
      (eulerOr_ok hexpNFDecide_ok
        (eulerKRun_ok (eulerOr_ok pkkDecide_ok (eulerKInner_ok search cert)))))

end Uni
