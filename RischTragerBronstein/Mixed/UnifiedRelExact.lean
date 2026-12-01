import RischTragerBronstein.Mixed.UnifiedRel

/-!
# An exact derivative, checked with the nonzero tests of the relation cases

`REL.exactK e F`: `e = q F′` (`q` a rational constant) in the normal forms over the nodes of `e`,
with the flags `flK e 8` (a root is nonzero when its radicand is, by `nzT` with 8 levels of
elimination) and the nonzero test `nzE || nzT … 8` for the polynomials inverted — the tests of
`REL.zeroNF`. `RTX.axCheckE` with the flags `fListD` does not know the radicand of
`√((e²ˣ + 1)² − x (eˣ − 1)²)` nonzero, so it cannot differentiate the root.

* **`exactK_hei`**: then `e` has an elementary integral;
* `exactD F`, **`exactD_ok`**: the decider that answers *elementary* under the check (`UOK`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

namespace REL

open LD AX RTX

/-- **The check**: the nodes of `F` among those of `e`, and `e = q F′`. -/
def exactK (e F : UE) : Bool :=
  F.nodes.all (fun n ↦ decide (n ∈ e.nodes)) &&
    match dnf (UE.x :: e.nodes) (fun j ↦ (flK e 8).getD j false) (clE e)
        (fun P ↦ nzE e (fun j ↦ (flK e 8).getD j false) P ||
          nzT e (fun j ↦ (flK e 8).getD j false) 8 P)
        (smE e (fun j ↦ (flK e 8).getD j false)) F with
    | none => false
    | some rs =>
      match nf4 (UE.x :: e.nodes) (fun j ↦ (flK e 8).getD j false) (clE e)
          (fun P ↦ nzE e (fun j ↦ (flK e 8).getD j false) P ||
            nzT e (fun j ↦ (flK e 8).getD j false) 8 P)
          (smE e (fun j ↦ (flK e 8).getD j false)) (sInv e) with
      | some r => propG (clE e) r rs.2
      | none => false

theorem exactK_hei {E : Type*} [Field E] [CharZero E] [Differential E] (x : E) (ρ : UE → E)
    (e F : UE) (hR : Realizes x ρ e) (hx : x′ = 1) (h : exactK e F = true) :
    HasElementaryIntegral (UE.val x ρ e) := by
  unfold exactK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hF, hm⟩ := h
  have hfl := flK_ok x ρ e hR hx 8
  have hcl := pev_clE x ρ e hR hx
  have hX : ∀ P, (nzE e (fun j ↦ (flK e 8).getD j false) P ||
      nzT e (fun j ↦ (flK e 8).getD j false) 8 P) = true →
      pev (gA x ρ (UE.x :: e.nodes)) P ≠ 0 := fun P hP ↦ by
    rcases Bool.or_eq_true _ _ ▸ hP with hP | hP
    · exact nzE_ne x ρ e hR hx _ hfl P hP
    · exact nzT_ne x ρ e hR hx _ hfl 8 P hP
  have hsm := smE_ok x ρ e hR hx _ hfl
  split at hm
  · simp at hm
  · next rr hd =>
    split at hm
    · next r hr =>
      obtain ⟨-, ⟨n₂, q₂⟩, -, hdv⟩ := dnf_val x ρ _ _ _ _ hfl hcl _ hsm e hR hx hX F rr hF hd
      obtain ⟨⟨n₁, q₁⟩, v₁⟩ := nf4_val x ρ _ _ _ _ hfl hcl _ hsm hX _ r hr
      rw [val_sInv] at v₁
      obtain ⟨q, hq⟩ := propG_val (clE e) _ hcl r rr.2 hm (mev_ne_zero _ _ _ hfl n₁) q₁
        (mev_ne_zero _ _ _ hfl n₂) q₂
      have h1 : UE.val x ρ e = q * (UE.val x ρ F)′ := by
        have := v₁
        simp only [AX.ev] at this
        rw [this, hq, hdv]
        rfl
      have heq : UE.val x ρ e = ((q : E) * UE.val x ρ F)′ := by
        rw [Derivation.leibniz, Differential.deriv_ratCast_L, smul_zero, add_zero, smul_eq_mul]
        exact h1
      rw [heq]
      exact hasElementaryIntegral_of_deriv _
    · simp at hm

/-- **A proposal `F` checked by `exactK`**: *elementary* when `e = q F′` passes. -/
def exactD (F : UE) (e : UE) : Option Bool := if exactK e F then some true else none

theorem exactD_spec {E : Type*} [Field E] [CharZero E] [Differential E] (F e : UE) (ans : Bool)
    (h : exactD F e = some ans) (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  unfold exactD at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  exact ⟨fun _ ↦ exactK_hei x ρ e F hR hx hc, fun _ ↦ rfl⟩

lemma exactD_ok (F : UE) : UOK (exactD F) := fun e ans h _ _ _ _ _ _ _ _ _ _ _ _ x ρ hx hR _ ↦
  exactD_spec F e ans h x ρ hx hR

end REL

end Uni
