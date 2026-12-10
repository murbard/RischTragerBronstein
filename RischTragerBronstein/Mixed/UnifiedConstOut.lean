import RischTragerBronstein.Mixed.UnifiedConstPow
import RischTragerBronstein.Mixed.UnifiedLogShift

/-!
# Algebraic constants outside the radicals: the routes together

* `cdDecide D`: constant summands (constant expressions of any kind, `akcC`) dropped:
  `∫ (f + c)` is elementary iff `∫ f` is (`c = (c x)′`); the field is the same over the constants
  (**`cdDecide_ok`**);
* `uOr D₁ D₂`: `D₁`, else `D₂` (`uOr_ok`);
* **`acsDecide_ok`**: `csDecide` (the split `f₀ + √d f₁`, `UnifiedConstSplit`), `lsDecide` (a
  logarithm shifted by a constant, `UnifiedLogShift`), each on `uDecideX`; then constant
  summands dropped before these; then `prDecide` (the power rule, `UnifiedConstPow`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- The summands that are not constant expressions. -/
def cdRest (e : UE) : UE :=
  match e with
  | .add a b =>
    if akcC a then cdRest b else if akcC b then cdRest a else .add (cdRest a) (cdRest b)
  | _ => e

/-- The constant summands. -/
def cdConst (e : UE) : UE :=
  match e with
  | .add a b =>
    if akcC a then .add a (cdConst b) else if akcC b then .add (cdConst a) b
    else .add (cdConst a) (cdConst b)
  | _ => .cst 0

lemma cdConst_akcC : ∀ e : UE, akcC (cdConst e) = true := by
  intro e
  induction e with
  | add a b iha ihb =>
    simp only [cdConst]
    split_ifs <;> simp_all [akcC]
  | _ => simp [cdConst, akcC]

lemma cd_nodes_rest : ∀ e : UE, ∀ t ∈ (cdRest e).nodes, t ∈ e.nodes := by
  intro e
  induction e with
  | add a b iha ihb =>
    intro t ht
    simp only [cdRest] at ht
    split_ifs at ht with h1 h2
    · simp [nodes, ihb t ht]
    · simp [nodes, iha t ht]
    · simp only [nodes, List.mem_append] at ht ⊢
      exact ht.imp (iha t) (ihb t)
  | _ => intro t ht; simpa [cdRest] using ht

lemma cd_nodes_const : ∀ e : UE, ∀ t ∈ (cdConst e).nodes, t ∈ e.nodes := by
  intro e
  induction e with
  | add a b iha ihb =>
    intro t ht
    simp only [cdConst] at ht
    split_ifs at ht with h1 h2
    · simp only [nodes, List.mem_append] at ht ⊢
      exact ht.imp id (ihb t)
    · simp only [nodes, List.mem_append] at ht ⊢
      exact ht.imp (iha t) id
    · simp only [nodes, List.mem_append] at ht ⊢
      exact ht.imp (iha t) (ihb t)
  | _ => intro t ht; simp [cdConst, nodes] at ht

lemma cd_nodes_cover : ∀ e : UE, ∀ t ∈ e.nodes, t ∈ (cdRest e).nodes ∨ t ∈ (cdConst e).nodes := by
  intro e
  induction e with
  | add a b iha ihb =>
    intro t ht
    simp only [nodes, List.mem_append] at ht
    simp only [cdRest, cdConst]
    split_ifs with h1 h2
    · rcases ht with ht | ht
      · right; simp [nodes, ht]
      · rcases ihb t ht with h | h
        · left; exact h
        · right; simp [nodes, h]
    · rcases ht with ht | ht
      · rcases iha t ht with h | h
        · left; exact h
        · right; simp [nodes, h]
      · right; simp [nodes, ht]
    · rcases ht with ht | ht
      · rcases iha t ht with h | h
        · left; simp [nodes, h]
        · right; simp [nodes, h]
      · rcases ihb t ht with h | h
        · left; simp [nodes, h]
        · right; simp [nodes, h]
  | _ => intro t ht; left; simpa [cdRest] using ht

lemma cd_val {E : Type*} [Field E] (x : E) (ρ : UE → E) :
    ∀ e : UE, UE.val x ρ (cdRest e) + UE.val x ρ (cdConst e) = UE.val x ρ e := by
  intro e
  induction e with
  | add a b iha ihb =>
    simp only [cdRest, cdConst]
    split_ifs with h1 h2
    · simp only [UE.val]; rw [← ihb]; ring
    · simp only [UE.val]; rw [← iha]; ring
    · simp only [UE.val]; rw [← iha, ← ihb]; ring
  | _ => simp [cdRest, cdConst, UE.val]

/-- **Constant summands dropped.** -/
def cdDecide (D : UE → Option Bool) (e : UE) : Option Bool :=
  if cdRest e == e then none else D (cdRest e)

theorem cdDecide_ok (D : UE → Option Bool) (hD : UOK D) : UOK (cdDecide D) := by
  intro e ans h K' F' _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold cdDecide at h
  split_ifs at h
  have hR' : Realizes x ρ (cdRest e) :=
    ⟨fun k a hn ↦ hR.1 k a (cd_nodes_rest e _ hn), fun a hn ↦ hR.2.1 a (cd_nodes_rest e _ hn),
      fun a hn ↦ hR.2.2.1 a (cd_nodes_rest e _ hn),
      fun a hn ↦ hR.2.2.2.1 a (cd_nodes_rest e _ hn),
      fun c hn ↦ hR.2.2.2.2 c (cd_nodes_rest e _ hn)⟩
  have hcd : (UE.val x ρ (cdConst e))′ = 0 :=
    akcC_deriv x ρ hR _ (cd_nodes_const e) (cdConst_akcC e)
  have hG' : Gen K' x ρ (cdRest e) := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    rintro w (rfl | ⟨t, ht, rfl⟩)
    · exact subset_adjoin K' _ (Set.mem_insert _ _)
    · rcases cd_nodes_cover e t ht with h1 | h1
      · exact subset_adjoin K' _ (Set.mem_insert_of_mem _ ⟨t, h1, rfl⟩)
      · have htK := akcC_node _ (cdConst_akcC e) h1
        have hd := akcC_deriv x ρ hR t (fun n hn ↦ akc_nodes_trans hn _ ht) htK
        rw [ls_val_node x ρ _ t h1] at hd
        obtain ⟨k, hk⟩ := hconst _ hd
        rw [← hk]
        exact IntermediateField.algebraMap_mem _ k
  have key := hD _ ans h K' F' hC hconst x ρ hx hR' hG'
  rw [key, ← cd_val x ρ e]
  have hc : HasElementaryIntegral (UE.val x ρ (cdConst e)) := by
    have := hasElementaryIntegral_of_deriv (UE.val x ρ (cdConst e) * x)
    rwa [Derivation.leibniz, hcd, hx, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
      add_zero] at this
  exact (hasElementaryIntegral_add_iff_left hc).symm

/-- `D₁`, else `D₂`. -/
def uOr (D₁ D₂ : UE → Option Bool) (e : UE) : Option Bool := (D₁ e).orElse fun _ ↦ D₂ e

theorem uOr_ok (D₁ D₂ : UE → Option Bool) (h₁ : UOK D₁) (h₂ : UOK D₂) : UOK (uOr D₁ D₂) := by
  intro e ans h
  unfold uOr at h
  cases h1 : D₁ e with
  | some b =>
    rw [h1] at h
    obtain rfl := Option.some.inj h
    exact h₁ e b h1
  | none =>
    rw [h1] at h
    exact h₂ e ans h

/-- **The routes for algebraic constants outside the radicals**, on `uDecideX`. -/
def acsDecide (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  let D₀ := uDecideX search cert
  let D₁ := uOr (csDecide D₀) (lsDecide D₀)
  uOr D₁ (uOr (cdDecide (uOr D₀ D₁)) prDecide)

/-- **`acsDecide` is correct**, for every search and every certificate function. -/
theorem acsDecide_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (acsDecide search cert) := by
  have h₀ := akzUX_ok search cert
  have h₁ := uOr_ok _ _ (csDecide_ok _ h₀) (lsDecide_ok _ h₀)
  exact uOr_ok _ _ h₁ (uOr_ok _ _ (cdDecide_ok _ (uOr_ok _ _ h₀ h₁)) prDecide_ok)

end Uni
