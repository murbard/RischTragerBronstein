import RischTragerBronstein.Mixed.ShiftRead

/-!
# Constant factors taken out, in the function semantics (a184)

`2^(1/3)/(2 sinh(x)^(2/3))` is a non-zero constant times `1/sinh(x)^(2/3)`. For the functions of
the expressions (`Mixed/RealModel.lean`: `gR z₀ ov e`, the germ at `z₀` in the differential field
`RF z₀ ov e` generated over `ℂ` by `z` and the germs of the node functions):

* `isCT a`: `a` is a non-zero constant tree (non-zero rationals, roots of non-zero rationals,
  products, inverses); its value is a non-zero complex constant and its nodes are constant germs
  (`isCT_spec`: `(c : ℂ) ^ (1/n) ≠ 0` for the principal power);
* `splitC e`: `e` without the constant-tree factors of its products (through products, inverses
  and negations); `splitC_spec`: the value of `e` is a non-zero constant times that of `splitC e`,
  the nodes of `splitC e` are nodes of `e`, and the other nodes of `e` are constant germs;
* **`hei_splitC`**: `∫` of the function of `e` is elementary at `z₁` iff `∫` of the function of
  `splitC e` is (the two differential fields are the same, `DS_eq_of_mem`; the germs differ by a
  non-zero constant, `hei_congr_DS`, `hei_const_mul_iff`). No condition on `e`.

No axiom: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter Topology Set Differential
open RTB.Germ RTB.Germ.Mer

set_option linter.unusedSectionVars false

namespace Uni

namespace RM

/-- The rational of a constant leaf. -/
def cstOf : UE → Option ℚ
  | .cst c => some c
  | _ => none

lemma cstOf_some {a : UE} {c : ℚ} (h : cstOf a = some c) : a = .cst c := by
  cases a with
  | cst q => simp only [cstOf, Option.some.injEq] at h; rw [h]
  | _ => simp [cstOf] at h

/-- A non-zero constant tree: non-zero rationals, roots of non-zero rationals, products,
inverses. -/
def isCT : UE → Bool
  | .x => false
  | .cst c => c != 0
  | .add _ _ => false
  | .mul a b => isCT a && isCT b
  | .neg _ => false
  | .inv a => isCT a
  | .root _ a =>
    match cstOf a with
    | some c => c != 0
    | none => false
  | .exp _ => false
  | .log _ => false
  | .atan _ => false

/-- The expression without the constant-tree factors of its products. -/
def splitC : UE → UE
  | .x => .x
  | .cst c => .cst c
  | .add a b => .add a b
  | .mul a b =>
    if isCT a then splitC b else if isCT b then splitC a else .mul (splitC a) (splitC b)
  | .neg a => .neg (splitC a)
  | .inv a => if isCT a then .inv a else .inv (splitC a)
  | .root n a => .root n a
  | .exp a => .exp a
  | .log a => .log a
  | .atan a => .atan a

noncomputable section

variable {z₀ : ℂ}

/-- **A constant tree is a non-zero constant, and its nodes are constant germs.** -/
lemma isCT_spec : ∀ a : UE, isCT a = true →
    (∃ γ : ℂ, γ ≠ 0 ∧ UE.val (xM z₀) (ρM z₀ ov0) a = algebraMap ℂ (Mer z₀) γ) ∧
      ∀ s ∈ a.nodes, ∃ c : ℂ, ρM z₀ ov0 s = algebraMap ℂ (Mer z₀) c
  | .x, h => by simp [isCT] at h
  | .cst c, h => by
    have hc : c ≠ 0 := by simpa [isCT] using h
    refine ⟨⟨(c : ℂ), Rat.cast_ne_zero.mpr hc, ?_⟩, fun s hs ↦ by simp [UE.nodes] at hs⟩
    simp only [UE.val, map_ratCast]
  | .add _ _, h => by simp [isCT] at h
  | .mul a b, h => by
    simp only [isCT, Bool.and_eq_true] at h
    obtain ⟨⟨γa, ha0, hva⟩, hna⟩ := isCT_spec a h.1
    obtain ⟨⟨γb, hb0, hvb⟩, hnb⟩ := isCT_spec b h.2
    refine ⟨⟨γa * γb, mul_ne_zero ha0 hb0, ?_⟩, fun s hs ↦ ?_⟩
    · simp only [UE.val, hva, hvb, map_mul]
    · rcases List.mem_append.mp hs with hs | hs
      · exact hna s hs
      · exact hnb s hs
  | .neg _, h => by simp [isCT] at h
  | .inv a, h => by
    simp only [isCT] at h
    obtain ⟨⟨γa, ha0, hva⟩, hna⟩ := isCT_spec a h
    refine ⟨⟨γa⁻¹, inv_ne_zero ha0, ?_⟩, fun s hs ↦ hna s hs⟩
    simp only [UE.val, hva, map_inv₀]
  | .root n a, h => by
    simp only [isCT] at h
    rcases hc : cstOf a with _ | c
    · simp [hc] at h
    · simp only [hc] at h
      have hc0 : c ≠ 0 := by simpa using h
      obtain rfl := cstOf_some hc
      have hcC : (c : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc0
      have hfv : fv ov0 (.root n (.cst c)) = fun _ ↦ (c : ℂ) ^ ((n : ℂ)⁻¹) := by
        funext z; simp [fv]
      have hρ : ρM z₀ ov0 (.root n (.cst c)) =
          algebraMap ℂ (Mer z₀) ((c : ℂ) ^ ((n : ℂ)⁻¹)) := by
        have hm : MeromorphicAt (fv ov0 (.root n (.cst c))) z₀ := by
          rw [hfv]; exact MeromorphicAt.const _ z₀
        rw [ρM_eq hm, algebraMap_eq, mk_eq_mk]
        exact Eventually.of_forall fun z ↦ by rw [hfv]
      have hγ : (c : ℂ) ^ ((n : ℂ)⁻¹) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hcC]; exact Complex.exp_ne_zero _
      refine ⟨⟨_, hγ, ?_⟩, fun s hs ↦ ?_⟩
      · simp only [UE.val]; exact hρ
      · simp only [UE.nodes, List.nil_append, List.mem_singleton] at hs
        rw [hs]; exact ⟨_, hρ⟩
  | .exp _, h => by simp [isCT] at h
  | .log _, h => by simp [isCT] at h
  | .atan _, h => by simp [isCT] at h

/-- **The constant factors taken out**: the value of `e` is a non-zero constant times the value
of `splitC e`; the nodes of `splitC e` are nodes of `e`; the other nodes of `e` are constants. -/
lemma splitC_spec : ∀ e : UE,
    ∃ γ : ℂ, γ ≠ 0 ∧
      UE.val (xM z₀) (ρM z₀ ov0) e =
        algebraMap ℂ (Mer z₀) γ * UE.val (xM z₀) (ρM z₀ ov0) (splitC e) ∧
      (∀ s ∈ (splitC e).nodes, s ∈ e.nodes) ∧
      ∀ s ∈ e.nodes, s ∈ (splitC e).nodes ∨ ∃ c : ℂ, ρM z₀ ov0 s = algebraMap ℂ (Mer z₀) c
  | .x => ⟨1, one_ne_zero, by simp [splitC], fun _ h ↦ h, fun _ h ↦ Or.inl h⟩
  | .cst c => ⟨1, one_ne_zero, by simp [splitC], fun _ h ↦ h, fun _ h ↦ Or.inl h⟩
  | .add a b => ⟨1, one_ne_zero, by simp [splitC], fun _ h ↦ h, fun _ h ↦ Or.inl h⟩
  | .root n a => ⟨1, one_ne_zero, by simp [splitC], fun _ h ↦ h, fun _ h ↦ Or.inl h⟩
  | .exp a => ⟨1, one_ne_zero, by simp [splitC], fun _ h ↦ h, fun _ h ↦ Or.inl h⟩
  | .log a => ⟨1, one_ne_zero, by simp [splitC], fun _ h ↦ h, fun _ h ↦ Or.inl h⟩
  | .atan a => ⟨1, one_ne_zero, by simp [splitC], fun _ h ↦ h, fun _ h ↦ Or.inl h⟩
  | .neg a => by
    obtain ⟨γ, hγ, hv, h2, h1⟩ := splitC_spec a
    refine ⟨γ, hγ, ?_, h2, h1⟩
    simp only [splitC, UE.val, hv, mul_neg]
  | .inv a => by
    by_cases hct : isCT a = true
    · refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩
      · simp [splitC, hct]
      · intro s hs; simpa [splitC, hct] using hs
      · intro s hs; left; simpa [splitC, hct] using hs
    · obtain ⟨γ, hγ, hv, h2, h1⟩ := splitC_spec a
      have hsp : splitC (.inv a) = .inv (splitC a) := by simp [splitC, hct]
      refine ⟨γ⁻¹, inv_ne_zero hγ, ?_, ?_, ?_⟩
      · rw [hsp]; simp only [UE.val, hv, mul_inv, map_inv₀]
      · rw [hsp]; exact h2
      · rw [hsp]; exact h1
  | .mul a b => by
    by_cases hcta : isCT a = true
    · obtain ⟨⟨γa, ha0, hva⟩, hna⟩ := isCT_spec (z₀ := z₀) a hcta
      obtain ⟨γ, hγ, hv, h2, h1⟩ := splitC_spec b
      have hsp : splitC (.mul a b) = splitC b := by simp [splitC, hcta]
      refine ⟨γa * γ, mul_ne_zero ha0 hγ, ?_, ?_, ?_⟩
      · rw [hsp]; simp only [UE.val, hva, hv, map_mul, mul_assoc]
      · rw [hsp]; exact fun s hs ↦ List.mem_append_right _ (h2 s hs)
      · rw [hsp]
        intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact Or.inr (hna s hs)
        · exact h1 s hs
    · by_cases hctb : isCT b = true
      · obtain ⟨⟨γb, hb0, hvb⟩, hnb⟩ := isCT_spec (z₀ := z₀) b hctb
        obtain ⟨γ, hγ, hv, h2, h1⟩ := splitC_spec a
        have hsp : splitC (.mul a b) = splitC a := by simp [splitC, hcta, hctb]
        refine ⟨γ * γb, mul_ne_zero hγ hb0, ?_, ?_, ?_⟩
        · rw [hsp]; simp only [UE.val, hvb, hv, map_mul]; ring
        · rw [hsp]; exact fun s hs ↦ List.mem_append_left _ (h2 s hs)
        · rw [hsp]
          intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · exact h1 s hs
          · exact Or.inr (hnb s hs)
      · obtain ⟨γa, ha0, hva, ha2, ha1⟩ := splitC_spec a
        obtain ⟨γb, hb0, hvb, hb2, hb1⟩ := splitC_spec b
        have hsp : splitC (.mul a b) = .mul (splitC a) (splitC b) := by
          simp [splitC, hcta, hctb]
        refine ⟨γa * γb, mul_ne_zero ha0 hb0, ?_, ?_, ?_⟩
        · rw [hsp]; simp only [UE.val, hva, hvb, map_mul]; ring
        · rw [hsp]
          intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · exact List.mem_append_left _ (ha2 s hs)
          · exact List.mem_append_right _ (hb2 s hs)
        · rw [hsp]
          intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · rcases ha1 s hs with h | h
            · exact Or.inl (List.mem_append_left _ h)
            · exact Or.inr h
          · rcases hb1 s hs with h | h
            · exact Or.inl (List.mem_append_right _ h)
            · exact Or.inr h

/-- **The constant factors keep the field of the functions and the decision**: `∫` of the
function of `e` is elementary at `z₁` iff `∫` of the function of `splitC e` is (the first is a
non-zero constant times the second; every generator of each field is a generator of the other or
a constant). -/
theorem hei_splitC (e : UE) (z₁ : ℂ) :
    HasElementaryIntegral (gR z₁ ov0 e) ↔ HasElementaryIntegral (gR z₁ ov0 (splitC e)) := by
  obtain ⟨γ, hγ, hval, hn₂, hn₁⟩ := splitC_spec (z₀ := z₁) e
  have h₁ : ∀ t ∈ T z₁ ov0 e, t ∈ DS (T z₁ ov0 (splitC e)) := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨s, hs, rfl⟩
    · exact subset_DS _ (Set.mem_insert _ _)
    · rcases hn₁ s hs with h | ⟨c, hc⟩
      · exact subset_DS _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ h))
      · rw [hc]; exact (DS (T z₁ ov0 (splitC e))).algebraMap_mem _
  have h₂ : ∀ t ∈ T z₁ ov0 (splitC e), t ∈ DS (T z₁ ov0 e) := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨s, hs, rfl⟩
    · exact subset_DS _ (Set.mem_insert _ _)
    · exact subset_DS _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hn₂ s hs)))
  have hDS := DS_eq_of_mem h₁ h₂
  have hc0 : algebraMap ℂ (RF z₁ ov0 (splitC e)) γ ≠ 0 := (_root_.map_ne_zero _).mpr hγ
  have hcd : (algebraMap ℂ (RF z₁ ov0 (splitC e)) γ)′ = 0 := by
    apply Subtype.ext; rw [DF_deriv]; exact deriv_algebraMap _
  rw [← hei_const_mul_iff hc0 hcd (gR z₁ ov0 (splitC e))]
  apply hei_congr_DS hDS
  change (gR z₁ ov0 e : Mer z₁) =
    algebraMap ℂ (Mer z₁) γ * (gR z₁ ov0 (splitC e) : Mer z₁)
  rw [gR, val_R_coe _ _ (fun _ h ↦ h), gR, val_R_coe _ _ (fun _ h ↦ h)]
  exact hval

end

end RM

end Uni
