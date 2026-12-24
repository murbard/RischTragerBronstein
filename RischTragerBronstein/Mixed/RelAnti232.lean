import RischTragerBronstein.Mixed.RelTors
import RischTragerBronstein.Mixed.KEEvenWK
import RischTragerBronstein.Mixed.UnifiedAntiPrint
import RischTragerBronstein.Mixed.UnifiedSqrtBranchP

/-!
# (a232) The antiderivative of the relation routes: `q F + ∑ c log D` from the checks made

The relation deciders (`uDecideRelE`, `uDecideRelT` and the tool's instances `uDecideRelX`,
`uDecideRelXEWK`, `uDecideRelTX`) answer *elementary* after

* a check `e = ∑ c D′/D + e′` in normal forms (`REL.relCheck`, `RLT.relCheckT`), and
* `e′ = 0`, or `e′ = q F′` for a proposal `F` (`REL.exactK`), or a second relation on `e′`, or
  the value of another decider on `e′`.

In the first three cases the checks prove more than the decision: the logarithms and `q F` are
an antiderivative. Here the same deciders returning that antiderivative, **with the same
decisions** (`…_fst`: the first component is the old decider, so every theorem about it stands)
and nothing computed twice:

* `REL.exactKQ` (= `REL.exactK` returning the ratio `q` of its cross multiplication,
  `exactKQ_isSome`), **`REL.exactKQ_eq`**: `e = (q F)′`;
* **`REL.relCheck_eq`**: `e = ∑ c D′ D⁻¹ + e′`; **`RLT.relCheckT_eq`**:
  `e = c U′ U⁻¹ − c Ū′ Ū⁻¹ + e′`;
* `RA232.Anti = (G, Ls)`, `RA232.IsAnti x ρ e (G, Ls)`: `e = G′ + ∑ c D′ D⁻¹` (the statement of
  `RTX.rtQG_eq`, `apRun_anti`: `G + ∑ c log D` is an antiderivative), `RA232.AOK DA`: every
  antiderivative returned by `DA` is one, in every differential field of characteristic zero
  with `x′ = 1` realizing the nodes of `e`, any choice of the roots;
* `RA232.dFA`, `uRelEA`, `uRelTA` (the deciders `dF`, `uDecideRelE`, `uDecideRelT` with the
  antiderivative when the leaf is `e′ = 0` or `exactK`), `dFA_fst`, `uRelEA_fst`, `uRelTA_fst`,
  **`uRelEA_aok`**, **`uRelTA_aok`**;
* `uRelPA` (any list of proposals), `uRelMA`, `uRelMNA` (the Mumford-pair proposers), `uRelGA`
  (`uDecideRelG`: the proposal `U = (√a − h)/(√a + h)` of `relProp`), with `…_fst`, `…_aok`;
* the tool's instances `uRelXA`, `uRelXEWKA`, `uRelTXA`, `uRelMXA`, `uRelMNXA`, `uRelBA`,
  `uRelKA` with `…_fst` (`= uDecideRelX`, `uDecideRelXEWK`, `uDecideRelTX`, `uDecideRelMX`,
  `uDecideRelMNX`, `uDecideRelB`, `uDecideRelK`) and **`…_anti`**.

When the remainder is decided by another decider (a Risch equation on the curve: `uDecideKEK`,
`uDecideKEW`, `uDecideKEWK`, `rtDecideE`, `uDecideS`, `uDecideTw`) the second component is
`none`: the decision alone, as before.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace REL

open LD AX RTX

/-- **`exactK` returning its ratio**: the nodes of `F` among those of `e`, and `e = q F′`. -/
def exactKQ (e F : UE) : Option ℚ :=
  if F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) then
    match dnf (UE.x :: e.nodes) (fun j ↦ (flK e 8).getD j false) (clE e)
        (fun P ↦ nzE e (fun j ↦ (flK e 8).getD j false) P ||
          nzT e (fun j ↦ (flK e 8).getD j false) 8 P)
        (smE e (fun j ↦ (flK e 8).getD j false)) F with
    | none => none
    | some rs =>
      match nf4 (UE.x :: e.nodes) (fun j ↦ (flK e 8).getD j false) (clE e)
          (fun P ↦ nzE e (fun j ↦ (flK e 8).getD j false) P ||
            nzT e (fun j ↦ (flK e 8).getD j false) 8 P)
          (smE e (fun j ↦ (flK e 8).getD j false)) (sInv e) with
      | some r => if propG (clE e) r rs.2 then some (propQ (clE e) r rs.2) else none
      | none => none
  else none

/-- `exactKQ` answers exactly when `exactK` holds. -/
lemma exactKQ_isSome (e F : UE) : (exactKQ e F).isSome = exactK e F := by
  unfold exactKQ exactK
  by_cases hF : (F.nodes.all fun n ↦ decide (n ∈ e.nodes)) = true
  · rw [if_pos hF, hF, Bool.true_and]
    generalize dnf (UE.x :: e.nodes) _ _ _ _ F = d
    cases d with
    | none => rfl
    | some rs =>
      simp only []
      generalize nf4 (UE.x :: e.nodes) _ _ _ _ (sInv e) = n
      cases n with
      | none => rfl
      | some r =>
        simp only []
        split_ifs with hm <;> simp [hm]
  · rw [if_neg hF]
    simp only [Bool.not_eq_true] at hF
    rw [hF]
    rfl

/-- **The identity behind `exactK`**: `e = (q F)′`. -/
theorem exactKQ_eq {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F : UE) (q : ℚ) (hR : Realizes x ρ e) (hx : x′ = 1) (h : exactKQ e F = some q) :
    UE.val x ρ e = ((q : E) * UE.val x ρ F)′ := by
  unfold exactKQ at h
  split_ifs at h with hF
  simp only [List.all_eq_true, decide_eq_true_eq] at hF
  have hfl := flK_ok x ρ e hR hx 8
  have hcl := pev_clE x ρ e hR hx
  have hX : ∀ P, (nzE e (fun j ↦ (flK e 8).getD j false) P ||
      nzT e (fun j ↦ (flK e 8).getD j false) 8 P) = true →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun P hP ↦ by
    rcases Bool.or_eq_true _ _ ▸ hP with hP | hP
    · exact nzE_ne x ρ e hR hx _ hfl P hP
    · exact nzT_ne x ρ e hR hx _ hfl 8 P hP
  have hsm := smE_ok x ρ e hR hx _ hfl
  split at h
  · simp at h
  · next rr hd =>
    split at h
    · next r hr =>
      split_ifs at h with hm
      obtain rfl := Option.some.inj h
      obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
      obtain ⟨⟨n₁, q₁⟩, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      have hq := propG_valQ (clE e) _ hcl r rr.2 hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      have h1 : UE.val x ρ e = (propQ (clE e) r rr.2 : E) * (UE.val x ρ F)′ := by
        have := v₁
        simp only [AX.ev] at this
        rw [this, hq, hdv]
        rfl
      rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
      exact h1
    · simp at h

/-- **The identity behind `relCheck`**: `e = ∑ c D′ D⁻¹ + e′`, and `e′` is realized. -/
theorem relCheck_eq {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e e' : UE) (Ls : List (ℚ × UE)) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : relCheck e e' Ls = true) :
    UE.val x ρ e = (Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum +
        UE.val x ρ e' ∧ Realizes x ρ e' := by
  unfold relCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hn'⟩, hm⟩ := h
  split at hm
  · next L hL =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
    obtain ⟨-, hz⟩ := hm
    have h0 := zeroNF_val x ρ e _ hR hx hz
    have h2 := lgUE_val x ρ e hR hx Ls L (fun p hp n hn'' ↦ hn p hp n hn'') hL
    refine ⟨?_, realizes_of_sub x ρ hn' hR⟩
    simp only [UE.val] at h0
    rw [← h2]
    linear_combination h0
  · simp at hm

end REL

namespace RLT

open LD AX RTX REL

/-- **The identity behind `relCheckT`**: `e = c U′ U⁻¹ − c Ū′ Ū⁻¹ + e′`. -/
theorem relCheckT_eq {E : Type*} [Field E] [CharZero E] [Differential E] (x : E)
    (ρ : UE → E) (e : UE) (pr : RelPT.PT) (hR : Realizes x ρ e) (hx : x′ = 1)
    (h : relCheckT e pr = true) :
    UE.val x ρ e = ((pr.1 : E) * (UE.val x ρ pr.2.2.1)′ * (UE.val x ρ pr.2.2.1)⁻¹ +
        (((-pr.1 : ℚ) : E) * (UE.val x ρ pr.2.2.2.1)′ * (UE.val x ρ pr.2.2.2.1)⁻¹ + 0)) +
      UE.val x ρ pr.2.2.2.2.2.1 := by
  obtain ⟨c, c0, U, Ub, fs, e', F⟩ := pr
  unfold relCheckT at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append] at h
  obtain ⟨⟨⟨hn, hc0⟩, hfs⟩, hm⟩ := h
  split at hm
  · next dU dUb hdU hdUb =>
    simp only [Bool.and_eq_true] at hm
    obtain ⟨hz1, hz2⟩ := hm
    have h1 := zeroNFK_val x ρ 16 e _ hR hx hz1
    have h2 := zeroNFK_val x ρ 16 e _ hR hx hz2
    have hvU := dUE_val x ρ hR hx U dU (fun n hn' ↦ hn n (Or.inl hn')) hdU
    have hvUb := dUE_val x ρ hR hx Ub dUb (fun n hn' ↦ hn n (Or.inr hn')) hdUb
    have hP := prodL_ne x ρ e hR hx fs (List.all_eq_true.mpr hfs)
    simp only [UE.val] at h1 h2
    rw [hvU, hvUb] at h1
    have hN : UE.val x ρ U * UE.val x ρ Ub ≠ 0 := by
      have : UE.val x ρ U * UE.val x ρ Ub = (c0 : E) * UE.val x ρ (prodL fs) := by
        linear_combination h2
      rw [this]
      exact mul_ne_zero (by exact_mod_cast hc0) hP
    have hU : UE.val x ρ U ≠ 0 := left_ne_zero_of_mul hN
    have hUb : UE.val x ρ Ub ≠ 0 := right_ne_zero_of_mul hN
    push_cast
    field_simp
    linear_combination h1
  · simp at hm

end RLT

namespace RA232

open REL RTX

/-- An antiderivative `G + ∑ c log D`: the part `G` in the field and the logarithms `(c, D)`. -/
abbrev Anti := UE × List (ℚ × UE)

section Sem

variable {E : Type} [Field E] [CharZero E] [Differential E]

/-- The value of the logarithmic derivatives: `∑ c D′ D⁻¹`. -/
noncomputable def lsum (x : E) (ρ : UE → E) (Ls : List (ℚ × UE)) : E :=
  (Ls.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum

lemma lsum_append (x : E) (ρ : UE → E) (L₁ L₂ : List (ℚ × UE)) :
    lsum x ρ (L₁ ++ L₂) = lsum x ρ L₁ + lsum x ρ L₂ := by
  simp [lsum, List.map_append, List.sum_append]

/-- **`G + ∑ c log D` is an antiderivative of `e`**: `e = G′ + ∑ c D′ D⁻¹`. -/
def IsAnti (x : E) (ρ : UE → E) (e : UE) (A : Anti) : Prop :=
  UE.val x ρ e = (UE.val x ρ A.1)′ + lsum x ρ A.2

end Sem

/-- Every antiderivative returned is one: in every differential field of characteristic zero
with `x′ = 1` realizing the nodes of `e`. -/
def AOK (DA : UE → Option (Bool × Option Anti)) : Prop :=
  ∀ (e : UE) (b : Bool) (A : Anti), DA e = some (b, some A) →
    ∀ {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E), x′ = 1 →
      Realizes x ρ e → IsAnti x ρ e A

/-- A decider without antiderivative. -/
def liftA (D : UE → Option Bool) (e : UE) : Option (Bool × Option Anti) :=
  (D e).map fun b ↦ (b, none)

lemma liftA_fst (D : UE → Option Bool) (e : UE) : (liftA D e).map (·.1) = D e := by
  unfold liftA
  cases D e <;> rfl

lemma liftA_aok (D : UE → Option Bool) : AOK (liftA D) := by
  intro e b A h
  unfold liftA at h
  cases hD : D e <;> simp [hD] at h

/-- The second decider when the first does not answer. -/
def orA (D₁ D₂ : UE → Option (Bool × Option Anti)) (e : UE) : Option (Bool × Option Anti) :=
  (D₁ e).orElse fun _ ↦ D₂ e

lemma orA_fst (D₁ D₂ : UE → Option (Bool × Option Anti)) (e : UE) :
    (orA D₁ D₂ e).map (·.1) = ((D₁ e).map (·.1)).orElse fun _ ↦ (D₂ e).map (·.1) := by
  unfold orA
  cases D₁ e <;> rfl

lemma orA_aok {D₁ D₂ : UE → Option (Bool × Option Anti)} (h₁ : AOK D₁) (h₂ : AOK D₂) :
    AOK (orA D₁ D₂) := by
  intro e b A h
  unfold orA at h
  cases hD : D₁ e with
  | none =>
    rw [hD] at h
    exact h₂ e b A h
  | some r =>
    rw [hD] at h
    obtain rfl := Option.some.inj h
    exact h₁ e b A hD

/-- The logarithms `Ls` added to an answer. -/
def addLs (Ls : List (ℚ × UE)) (r : Bool × Option Anti) : Bool × Option Anti :=
  (r.1, r.2.map fun A ↦ (A.1, Ls ++ A.2))

lemma map_addLs_fst (Ls : List (ℚ × UE)) (o : Option (Bool × Option Anti)) :
    (o.map (addLs Ls)).map (·.1) = o.map (·.1) := by
  cases o <;> rfl

lemma findSome?_map {α β γ : Type} (l : List α) (f : α → Option β) (g : β → γ) :
    (l.findSome? f).map g = l.findSome? fun a ↦ (f a).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    cases f a with
    | none => simpa using ih
    | some b => rfl

/-- **The decider of the remainder with its antiderivative**: `q F` when the proposal `F`
passes `exactK` (the remainder is `(q F)′`), else `DA`. -/
def dFA (DA : UE → Option (Bool × Option Anti)) (F : Option UE) (e' : UE) :
    Option (Bool × Option Anti) :=
  (match F with
    | some F => (exactKQ e' F).map fun q ↦ (true, some (UE.mul (.cst q) F, []))
    | none => none).orElse fun _ ↦ DA e'

lemma dFA_fst (DA : UE → Option (Bool × Option Anti)) (F : Option UE) (e' : UE) :
    (dFA DA F e').map (·.1) = dF (fun e ↦ (DA e).map (·.1)) F e' := by
  unfold dFA dF
  cases F with
  | none => rfl
  | some F =>
    simp only [exactD]
    rw [← exactKQ_isSome]
    cases exactKQ e' F <;> rfl

lemma dFA_aok {DA : UE → Option (Bool × Option Anti)} (hD : AOK DA) (F : Option UE) :
    AOK (dFA DA F) := by
  intro e b A h E _ _ _ x ρ hx hR
  unfold dFA at h
  cases F with
  | none => exact hD e b A (by simpa using h) x ρ hx hR
  | some F =>
    simp only at h
    cases hq : exactKQ e F with
    | none =>
      rw [hq] at h
      exact hD e b A (by simpa using h) x ρ hx hR
    | some q =>
      rw [hq] at h
      simp only [Option.map_some, Option.orElse_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have := exactKQ_eq x ρ e F q hR hx hq
      simp only [IsAnti, lsum, UE.val, List.map_nil, List.sum_nil, add_zero]
      exact this

/-- **The relation case over a list of proposals, with the antiderivative**: the logarithms
of the checked proposal, and the antiderivative of the remainder when `dFA DA` gives one. -/
def uRelPA (P : List RelPE.Prop3) (DA : UE → Option (Bool × Option Anti)) (e : UE) :
    Option (Bool × Option Anti) :=
  P.findSome? fun p ↦
    if p.2.1 = UE.cst 0 then
      (if relCheck e (.cst 0) p.1 then some (true, some (UE.cst 0, p.1)) else none)
    else if relCheck e p.2.1 p.1 = true ∧
        (e.nodes.all fun n ↦ decide (n ∈ p.2.1.nodes)) = true then
      (dFA DA p.2.2 p.2.1).map (addLs p.1)
    else none

/-- The decisions of `uRelPA`: `relE` when the remainder is `0`, else `relRun (dF D)`. -/
theorem uRelPA_fst (P : List RelPE.Prop3) (DA : UE → Option (Bool × Option Anti)) (e : UE) :
    (uRelPA P DA e).map (·.1) = P.findSome? fun p ↦
      if p.2.1 = UE.cst 0 then relE p.1 e
      else relRun (dF (fun e ↦ (DA e).map (·.1)) p.2.2) p.1 p.2.1 e := by
  unfold uRelPA
  rw [findSome?_map]
  congr 1
  funext p
  by_cases h0 : p.2.1 = UE.cst 0
  · rw [if_pos h0, if_pos h0]
    unfold relE
    split_ifs <;> rfl
  · rw [if_neg h0, if_neg h0]
    unfold relRun
    split_ifs
    · rw [map_addLs_fst, dFA_fst]
    · rfl

/-- **The antiderivatives of `uRelPA` are antiderivatives.** -/
theorem uRelPA_aok (P : UE → List RelPE.Prop3) {DA : UE → Option (Bool × Option Anti)}
    (hD : AOK DA) : AOK (fun e ↦ uRelPA (P e) DA e) := by
  intro e b A h E _ _ _ x ρ hx hR
  simp only [uRelPA] at h
  obtain ⟨p, -, h⟩ := List.exists_of_findSome?_eq_some h
  by_cases h0 : p.2.1 = UE.cst 0
  · rw [if_pos h0] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have := (relCheck_eq x ρ e _ p.1 hR hx hc).1
    simp only [IsAnti, lsum, UE.val] at this ⊢
    rw [this]
    simp
  · rw [if_neg h0] at h
    split_ifs at h with hc
    obtain ⟨hc, -⟩ := hc
    obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨b', A'⟩ := r
    cases A' with
    | none => simp [addLs] at h
    | some A' =>
      simp only [addLs, Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨heq, hR'⟩ := relCheck_eq x ρ e _ p.1 hR hx hc
      have hA := dFA_aok hD p.2.2 p.2.1 b' A' hr x ρ hx hR'
      simp only [IsAnti] at hA ⊢
      rw [lsum_append, heq, hA]
      simp only [lsum]
      ring

/-- **`uDecideRelE` with the antiderivative.** -/
def uRelEA (DA : UE → Option (Bool × Option Anti)) (e : UE) : Option (Bool × Option Anti) :=
  uRelPA (RelPE.relPropE e) DA e

/-- **The decisions of `uRelEA` are those of `uDecideRelE`.** -/
theorem uRelEA_fst (DA : UE → Option (Bool × Option Anti)) (e : UE) :
    (uRelEA DA e).map (·.1) = uDecideRelE (fun e ↦ (DA e).map (·.1)) e :=
  uRelPA_fst _ DA e

/-- **The antiderivatives of `uRelEA` are antiderivatives.** -/
theorem uRelEA_aok {DA : UE → Option (Bool × Option Anti)} (hD : AOK DA) : AOK (uRelEA DA) :=
  uRelPA_aok RelPE.relPropE hD

/-- **`uDecideRelM` with the antiderivative** (a Mumford pair). -/
def uRelMA (DA : UE → Option (Bool × Option Anti)) (e : UE) : Option (Bool × Option Anti) :=
  uRelPA (RelPM.relPropM e) DA e

theorem uRelMA_fst (DA : UE → Option (Bool × Option Anti)) (e : UE) :
    (uRelMA DA e).map (·.1) = uDecideRelM (fun e ↦ (DA e).map (·.1)) e :=
  uRelPA_fst _ DA e

theorem uRelMA_aok {DA : UE → Option (Bool × Option Anti)} (hD : AOK DA) : AOK (uRelMA DA) :=
  uRelPA_aok RelPM.relPropM hD

/-- **`uDecideRelMN` with the antiderivative** (several pole orbits). -/
def uRelMNA (DA : UE → Option (Bool × Option Anti)) (e : UE) : Option (Bool × Option Anti) :=
  uRelPA (RelPMN.relPropMN e) DA e

theorem uRelMNA_fst (DA : UE → Option (Bool × Option Anti)) (e : UE) :
    (uRelMNA DA e).map (·.1) = uDecideRelMN (fun e ↦ (DA e).map (·.1)) e :=
  uRelPA_fst _ DA e

theorem uRelMNA_aok {DA : UE → Option (Bool × Option Anti)} (hD : AOK DA) :
    AOK (uRelMNA DA) :=
  uRelPA_aok RelPMN.relPropMN hD

/-- **`uDecideRelG` with the antiderivative**: the proposal of `relProp`
(`U = (√a − h)/(√a + h)`), the logarithms alone when the remainder is `0`, else those of the
remainder added when `DA` gives an antiderivative. -/
def uRelGA (DA : UE → Option (Bool × Option Anti)) (e : UE) : Option (Bool × Option Anti) :=
  (RelP.relProp e).bind fun p ↦
    (if relCheck e (.cst 0) p.1 then some (true, some (UE.cst 0, p.1)) else none).orElse fun _ ↦
      if relCheck e p.2 p.1 = true ∧ (e.nodes.all fun n ↦ decide (n ∈ p.2.nodes)) = true then
        (DA p.2).map (addLs p.1)
      else none

theorem uRelGA_fst (DA : UE → Option (Bool × Option Anti)) (e : UE) :
    (uRelGA DA e).map (·.1) = uDecideRelG (fun e ↦ (DA e).map (·.1)) e := by
  unfold uRelGA uDecideRelG
  cases RelP.relProp e with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    unfold relE relRun
    by_cases h1 : relCheck e (.cst 0) p.1 = true
    · rw [if_pos h1, if_pos h1]
      rfl
    · rw [if_neg h1, if_neg h1]
      simp only [Option.orElse_none]
      split_ifs
      · rw [map_addLs_fst]
      · rfl

theorem uRelGA_aok {DA : UE → Option (Bool × Option Anti)} (hD : AOK DA) : AOK (uRelGA DA) := by
  intro e b A h E _ _ _ x ρ hx hR
  unfold uRelGA at h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : relCheck e (.cst 0) p.1 = true
  · rw [if_pos h1] at h
    simp only [Option.orElse_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have := (relCheck_eq x ρ e _ p.1 hR hx h1).1
    simp only [IsAnti, lsum, UE.val] at this ⊢
    rw [this]
    simp
  · rw [if_neg h1] at h
    simp only [Option.orElse_none] at h
    split_ifs at h with hc
    obtain ⟨hc, -⟩ := hc
    obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨b', A'⟩ := r
    cases A' with
    | none => simp [addLs] at h
    | some A' =>
      simp only [addLs, Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨heq, hR'⟩ := relCheck_eq x ρ e _ p.1 hR hx hc
      have hA := hD p.2 b' A' hr x ρ hx hR'
      simp only [IsAnti] at hA ⊢
      rw [lsum_append, heq, hA]
      simp only [lsum]
      ring

/-- The two logarithms of a proposal of `relPropT`: `c log U − c log Ū`. -/
def tLs (p : RelPT.PT) : List (ℚ × UE) := [(p.1, p.2.2.1), (-p.1, p.2.2.2.1)]

/-- **`uDecideRelT` with the antiderivative.** -/
def uRelTA (DA : UE → Option (Bool × Option Anti)) (e : UE) : Option (Bool × Option Anti) :=
  (RelPT.relPropT e).findSome? fun p ↦
    if RLT.relCheckT e p && (p.2.2.2.2.2.1.nodes.all fun n ↦ decide (n ∈ e.nodes)) &&
        (e.nodes.all fun n ↦ decide (n ∈ p.2.2.2.2.2.1.nodes)) then
      (dFA DA p.2.2.2.2.2.2 p.2.2.2.2.2.1).map (addLs (tLs p))
    else if RLT.relCheckT e p && decide (p.2.2.2.2.2.1 = .cst 0) then
      some (true, some (UE.cst 0, tLs p))
    else none

/-- **The decisions of `uRelTA` are those of `uDecideRelT`.** -/
theorem uRelTA_fst (DA : UE → Option (Bool × Option Anti)) (e : UE) :
    (uRelTA DA e).map (·.1) = uDecideRelT (fun e ↦ (DA e).map (·.1)) e := by
  unfold uRelTA uDecideRelT
  rw [findSome?_map]
  congr 1
  funext p
  split_ifs
  · rw [map_addLs_fst, dFA_fst]
  · rfl
  · rfl

/-- **The antiderivatives of `uRelTA` are antiderivatives.** -/
theorem uRelTA_aok {DA : UE → Option (Bool × Option Anti)} (hD : AOK DA) : AOK (uRelTA DA) := by
  intro e b A h E _ _ _ x ρ hx hR
  unfold uRelTA at h
  obtain ⟨p, -, h⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at h with h0 h1
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h0
    obtain ⟨⟨hck, hn1⟩, -⟩ := h0
    obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨b', A'⟩ := r
    cases A' with
    | none => simp [addLs] at h
    | some A' =>
      simp only [addLs, Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hR' : UE.Realizes x ρ p.2.2.2.2.2.1 := RTX.realizes_of_sub x ρ hn1 hR
      have heq := RLT.relCheckT_eq x ρ e p hR hx hck
      have hA := dFA_aok hD p.2.2.2.2.2.2 p.2.2.2.2.2.1 b' A' hr x ρ hx hR'
      simp only [IsAnti] at hA ⊢
      rw [lsum_append, heq, hA]
      simp only [lsum, tLs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨hck, h0'⟩ := h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have heq := RLT.relCheckT_eq x ρ e p hR hx hck
    rw [h0'] at heq
    simp only [IsAnti, lsum, tLs, UE.val, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at heq ⊢
    rw [heq]
    simp

/-! ### The tool's instances -/

/-- **`uDecideRelTX` with the antiderivative.** -/
def uRelTXA (e : UE) : Option (Bool × Option Anti) := uRelTA (liftA relDE) e

theorem uRelTXA_fst (e : UE) : (uRelTXA e).map (·.1) = uDecideRelTX e := by
  unfold uRelTXA uDecideRelTX
  rw [uRelTA_fst]
  congr 1
  funext e'
  exact liftA_fst _ _

/-- **The printed antiderivative of `uRelTXA` is one**: `e = G′ + ∑ c D′ D⁻¹`. -/
theorem uRelTXA_anti (e : UE) (b : Bool) (A : Anti) (h : uRelTXA e = some (b, some A))
    {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = (UE.val x ρ A.1)′ +
      (A.2.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum :=
  uRelTA_aok (liftA_aok _) e b A h x ρ hx hR

/-- **`uDecideRelX` with the antiderivative.** -/
def uRelXA (e : UE) : Option (Bool × Option Anti) :=
  uRelEA (orA (liftA relDE) (uRelEA (liftA relDE))) e

theorem uRelXA_fst (e : UE) : (uRelXA e).map (·.1) = uDecideRelX e := by
  unfold uRelXA uDecideRelX
  rw [uRelEA_fst]
  congr 1
  funext e'
  rw [orA_fst, liftA_fst, uRelEA_fst]
  congr 2
  funext _
  congr 1
  funext e''
  exact liftA_fst _ _

theorem uRelXA_anti (e : UE) (b : Bool) (A : Anti) (h : uRelXA e = some (b, some A))
    {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = (UE.val x ρ A.1)′ +
      (A.2.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum :=
  uRelEA_aok (orA_aok (liftA_aok _) (uRelEA_aok (liftA_aok _))) e b A h x ρ hx hR

/-- **`uDecideRelXEWK` with the antiderivative.** -/
def uRelXEWKA (e : UE) : Option (Bool × Option Anti) :=
  uRelEA (orA (liftA relDKWK) (uRelEA (liftA relDKWK))) e

theorem uRelXEWKA_fst (e : UE) : (uRelXEWKA e).map (·.1) = uDecideRelXEWK e := by
  unfold uRelXEWKA uDecideRelXEWK
  rw [uRelEA_fst]
  congr 1
  funext e'
  rw [orA_fst, liftA_fst, uRelEA_fst]
  congr 2
  funext _
  congr 1
  funext e''
  exact liftA_fst _ _

/-- **The printed antiderivative of `uRelXEWKA` is one**: `e = G′ + ∑ c D′ D⁻¹`. -/
theorem uRelXEWKA_anti (e : UE) (b : Bool) (A : Anti) (h : uRelXEWKA e = some (b, some A))
    {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = (UE.val x ρ A.1)′ +
      (A.2.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum :=
  uRelEA_aok (orA_aok (liftA_aok _) (uRelEA_aok (liftA_aok _))) e b A h x ρ hx hR

/-- **`uDecideRelMX` with the antiderivative.** -/
def uRelMXA (e : UE) : Option (Bool × Option Anti) := uRelMA (liftA relDE) e

theorem uRelMXA_fst (e : UE) : (uRelMXA e).map (·.1) = uDecideRelMX e := by
  unfold uRelMXA uDecideRelMX
  rw [uRelMA_fst]
  congr 1
  funext e'
  exact liftA_fst _ _

theorem uRelMXA_anti (e : UE) (b : Bool) (A : Anti) (h : uRelMXA e = some (b, some A))
    {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = (UE.val x ρ A.1)′ +
      (A.2.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum :=
  uRelMA_aok (liftA_aok _) e b A h x ρ hx hR

/-- **`uDecideRelMNX` with the antiderivative.** -/
def uRelMNXA (e : UE) : Option (Bool × Option Anti) := uRelMNA (liftA relDE) e

theorem uRelMNXA_fst (e : UE) : (uRelMNXA e).map (·.1) = uDecideRelMNX e := by
  unfold uRelMNXA uDecideRelMNX
  rw [uRelMNA_fst]
  congr 1
  funext e'
  exact liftA_fst _ _

theorem uRelMNXA_anti (e : UE) (b : Bool) (A : Anti) (h : uRelMNXA e = some (b, some A))
    {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = (UE.val x ρ A.1)′ +
      (A.2.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum :=
  uRelMNA_aok (liftA_aok _) e b A h x ρ hx hR

/-- **`uDecideRelB` with the antiderivative.** -/
def uRelBA (e : UE) : Option (Bool × Option Anti) :=
  orA (uRelGA (liftA relDB)) (uRelEA (orA (liftA relDB) (uRelEA (liftA relDB)))) e

theorem uRelBA_fst (e : UE) : (uRelBA e).map (·.1) = uDecideRelB e := by
  unfold uRelBA uDecideRelB
  rw [orA_fst, uRelGA_fst, uRelEA_fst]
  have h1 : (fun e ↦ (liftA relDB e).map (·.1)) = relDB := funext fun e' ↦ liftA_fst _ _
  have h2 : (fun e ↦ (orA (liftA relDB) (uRelEA (liftA relDB)) e).map (·.1)) =
      fun e' ↦ (relDB e').orElse fun _ ↦ uDecideRelE relDB e' := by
    funext e'
    rw [orA_fst, liftA_fst, uRelEA_fst, h1]
  rw [h1, h2]

theorem uRelBA_anti (e : UE) (b : Bool) (A : Anti) (h : uRelBA e = some (b, some A))
    {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = (UE.val x ρ A.1)′ +
      (A.2.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum :=
  orA_aok (uRelGA_aok (liftA_aok _))
    (uRelEA_aok (orA_aok (liftA_aok _) (uRelEA_aok (liftA_aok _)))) e b A h x ρ hx hR

/-- **`uDecideRelK` with the antiderivative** (the logarithm of `relProp` when the remainder
is `0`). -/
def uRelKA (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    Option (Bool × Option Anti) :=
  uRelGA (liftA fun e' ↦ (uDecideKP e').orElse fun _ ↦
    (uDecideS (srch e') e').orElse fun _ ↦ uDecideTw e') e

theorem uRelKA_fst (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE) :
    (uRelKA srch e).map (·.1) = uDecideRelK srch e := by
  unfold uRelKA
  rw [uRelGA_fst]
  have h1 : (fun e ↦ (liftA (fun e' ↦ (uDecideKP e').orElse fun _ ↦
      (uDecideS (srch e') e').orElse fun _ ↦ uDecideTw e') e).map (·.1)) =
      fun e' ↦ (uDecideKP e').orElse fun _ ↦
        (uDecideS (srch e') e').orElse fun _ ↦ uDecideTw e' := funext fun e' ↦ liftA_fst _ _
  rw [h1]
  rfl

theorem uRelKA_anti (srch : UE → (α : Type) → (UCert → Option α) → Option α) (e : UE)
    (b : Bool) (A : Anti) (h : uRelKA srch e = some (b, some A))
    {E : Type} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (hx : x′ = 1) (hR : Realizes x ρ e) :
    UE.val x ρ e = (UE.val x ρ A.1)′ +
      (A.2.map fun p ↦ (p.1 : E) * (UE.val x ρ p.2)′ * (UE.val x ρ p.2)⁻¹).sum :=
  uRelGA_aok (liftA_aok _) e b A h x ρ hx hR

end RA232

end Uni
