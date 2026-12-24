import RischTragerBronstein.Mixed.Complete0K
import RischTragerBronstein.Mixed.CompleteRootG
import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.UnifiedTrigN
import RischTragerBronstein.Mixed.UnifiedAsinN
import RischTragerBronstein.Mixed.UnifiedDepAff

/-!
# Classes of readings: a reading answers wherever its decider does

The construction used by `Mixed/CompleteX.lean` to extend the total decision by *readings*
(changes of variable and rewritings `R : (UE → Option Bool) → UE → Option Bool`, each proved
correct for every correct decider, `UOK D → UOK (R D)`):

* `CX.ofCls C` — a class function `C : UE → Bool` as a decision function (`some true` on the
  class); `CX.clsOf R C e := (R (ofCls C) e).isSome` — **the class of the reading `R` over `C`**:
  the checks of the reading and `C` on the expression read, nothing of the integrator;
* `CX.Dom D₁ D₂` — `D₂` answers wherever `D₁` does; `CX.Mono R` — `Dom D₁ D₂ → Dom (R D₁) (R D₂)`;
* **`CX.clsOf_total`**: a monotone reading over a decider total on `C` is total on `clsOf R C`.

`Mono` is a property of the definition of the reading (guards, first answers, binds over data
that does not depend on the decider) and is proved here by unfolding for:

* `uDecideE0G`, `uDecideXE`, `uDecideLGw`, `twShiftG`, `twBase`, **`twrRead`** (`v = exp x`,
  `u = log x`, affine changes of variable);
* **`daPost`** (`cfRun`: a constant factor `log c`, `exp c`, `ⁿ√c` … taken out of the integrand);
* **`mrgRun`** (the exponentials of the terms of a sum merged into one);
* **`asRead`** (`uDecideConP`, `uDecideMobConP`: a line through a rational point of the conic
  `y² = q(x)` as the variable — square roots of quadratics, arcsines and arccosines —, also
  after a radical of a Möbius transformation as the variable, `uDecideMobG`);
* the trigonometric readings `runTrigN`, `runTrigG`, `hDecideG`, `tDecTanG` (`…_dom`).

Not monotone, and not used: `cfLin` and `sgnQDecide` compare the *values* of the answers of the
decider (`D r == some true`, two branches agreeing), so the class function cannot stand for it.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Uni

open UE Curves Curves.LT Curves.MT Curves.MT.Front Sup Biquad

namespace CX

/-! ### Classes of readings -/

/-- The first answer of two decision functions. -/
def orC (D₁ D₂ : UE → Option Bool) : UE → Option Bool := fun e ↦ (D₁ e).orElse fun _ ↦ D₂ e

/-- A class function as a decision function: an answer exactly on the class. -/
def ofCls (C : UE → Bool) : UE → Option Bool := fun e ↦ if C e then some true else none

/-- `D₂` answers wherever `D₁` does. -/
def Dom (D₁ D₂ : UE → Option Bool) : Prop := ∀ e, (D₁ e).isSome = true → (D₂ e).isSome = true

/-- A reading answers wherever its decider does. -/
def Mono (R : (UE → Option Bool) → UE → Option Bool) : Prop :=
  ∀ D₁ D₂, Dom D₁ D₂ → Dom (R D₁) (R D₂)

/-- **The class of a reading `R` over the class `C`**: the reading run with the class function
in place of the decider — its checks, and `C` on the expression read. -/
def clsOf (R : (UE → Option Bool) → UE → Option Bool) (C : UE → Bool) (e : UE) : Bool :=
  (R (ofCls C) e).isSome

lemma ofCls_isSome (C : UE → Bool) (e : UE) : (ofCls C e).isSome = C e := by
  unfold ofCls
  by_cases h : C e = true
  · rw [if_pos h, h]; rfl
  · rw [if_neg h]
    simp only [Bool.not_eq_true] at h
    rw [h]; rfl

lemma dom_ofCls {C : UE → Bool} {D : UE → Option Bool}
    (h : ∀ e, C e = true → (D e).isSome = true) : Dom (ofCls C) D := by
  intro e he
  rw [ofCls_isSome] at he
  exact h e he

/-- **A monotone reading over a decider total on `C` is total on its class.** -/
theorem clsOf_total {R : (UE → Option Bool) → UE → Option Bool} (hR : Mono R) {C : UE → Bool}
    {D : UE → Option Bool} (h : ∀ e, C e = true → (D e).isSome = true) (e : UE)
    (he : clsOf R C e = true) : (R D e).isSome = true :=
  hR _ _ (dom_ofCls h) e he

lemma orC_total {C₁ C₂ : UE → Bool} {D₁ D₂ : UE → Option Bool}
    (h₁ : ∀ e, C₁ e = true → (D₁ e).isSome = true)
    (h₂ : ∀ e, C₂ e = true → (D₂ e).isSome = true) (e : UE) (h : (C₁ e || C₂ e) = true) :
    (orC D₁ D₂ e).isSome = true := by
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact isSome_orElse_left (h₁ e h)
  · exact isSome_orElse_right (h₂ e h)

lemma orC_ok {D₁ D₂ : UE → Option Bool} (h₁ : UOK D₁) (h₂ : UOK D₂) : UOK (orC D₁ D₂) :=
  UOK.orElse h₁ h₂

lemma mono_or {R₁ R₂ : (UE → Option Bool) → UE → Option Bool} (h₁ : Mono R₁) (h₂ : Mono R₂) :
    Mono (fun D e ↦ (R₁ D e).orElse fun _ ↦ R₂ D e) := by
  intro D₁ D₂ hd e he
  dsimp only at he ⊢
  cases h1 : R₁ D₁ e with
  | some b => exact isSome_orElse_left (h₁ D₁ D₂ hd e (by rw [h1]; rfl))
  | none =>
    rw [h1] at he
    exact isSome_orElse_right (h₂ D₁ D₂ hd e he)

lemma mono_E0G : Mono uDecideE0G := by
  intro D₁ D₂ hd e he
  unfold uDecideE0G at he ⊢
  split_ifs at he ⊢
  · exact hd _ he
  · cases he

lemma mono_XE : Mono uDecideXE := by
  intro D₁ D₂ hd e he
  unfold uDecideXE at he ⊢
  split_ifs at he ⊢
  · exact hd _ he
  · cases he

lemma mono_LGw : Mono uDecideLGw := by
  intro D₁ D₂ hd e he
  unfold uDecideLGw at he ⊢
  split_ifs at he ⊢
  · exact hd _ he
  · cases he

lemma mono_shift (r : ℚ × ℚ) : Mono (fun D ↦ twShiftG D r) := by
  intro D₁ D₂ hd e he
  dsimp only at he ⊢
  unfold twShiftG at he ⊢
  split_ifs at he ⊢
  · exact hd _ he
  · cases he

lemma mono_twBase : Mono twBase := mono_or (mono_or mono_E0G mono_XE) mono_LGw

lemma mono_first {α : Type} (R : α → (UE → Option Bool) → UE → Option Bool)
    (hR : ∀ r, Mono (R r)) (L : UE → List α) :
    Mono (fun D e ↦ twFirst (fun r ↦ R r D e) (L e)) := by
  intro D₁ D₂ hd e he
  dsimp only at he ⊢
  generalize L e = l at he ⊢
  induction l with
  | nil => simp [twFirst] at he
  | cons r l ih =>
    simp only [twFirst] at he ⊢
    cases h1 : R r D₁ e with
    | some b => exact isSome_orElse_left (hR r D₁ D₂ hd e (by rw [h1]; rfl))
    | none =>
      rw [h1] at he
      exact isSome_orElse_right (ih he)

/-- **`twrRead` answers wherever its decider does.** -/
lemma mono_twrRead : Mono twrRead :=
  mono_or mono_twBase
    (mono_first (fun r D ↦ twShiftG (twBase D) r)
      (fun r D₁ D₂ hd ↦ mono_shift r _ _ (mono_twBase D₁ D₂ hd)) twShCands)

/-! ### The trigonometric readings -/

lemma runTrigN_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (bs : List UE) (e : UTN)
    (he : (runTrigN D₁ bs e).isSome = true) : (runTrigN D₂ bs e).isSome = true := by
  unfold runTrigN at he ⊢
  split_ifs at he ⊢
  · exact hd _ he
  · cases he

lemma runTrigG_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (b : UE) (e : UT)
    (he : (runTrigG D₁ b e).isSome = true) : (runTrigG D₂ b e).isSome = true := by
  unfold runTrigG at he ⊢
  split_ifs at he ⊢
  · exact hd _ he
  · cases he

lemma hDecideG_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (e : TE)
    (he : (hDecideG D₁ e).isSome = true) : (hDecideG D₂ e).isSome = true := by
  unfold hDecideG at he ⊢
  generalize TE.sig e = o at he ⊢
  rcases o with _ | e'
  · cases he
  · rw [Option.bind_some] at he ⊢
    split_ifs at he ⊢
    · exact hd _ he
    · cases he

lemma tDecTanG_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (e : TE)
    (he : (tDecTanG D₁ e).isSome = true) : (tDecTanG D₂ e).isSome = true := by
  unfold tDecTanG at he ⊢
  generalize tanSig e = o at he ⊢
  rcases o with _ | e'
  · cases he
  · rw [Option.bind_some] at he ⊢
    split_ifs at he ⊢
    · exact hd _ he
    · cases he


/-! ### Transfer of answers through the constructions of the readings -/

lemma dom_findSome {α : Type} {f₁ f₂ : α → Option Bool} (l : List α)
    (h : ∀ a, (f₁ a).isSome = true → (f₂ a).isSome = true)
    (he : (l.findSome? f₁).isSome = true) : (l.findSome? f₂).isSome = true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨a, ha, hab⟩ := List.exists_of_findSome?_eq_some hb
  have h2 := h a (by rw [hab]; rfl)
  rcases hf : l.findSome? f₂ with _ | c
  · rw [List.findSome?_eq_none_iff] at hf
    rw [hf a ha] at h2
    cases h2
  · rfl

lemma dom_orElse {a₁ a₂ : Option Bool} {b₁ b₂ : Unit → Option Bool}
    (ha : a₁.isSome = true → a₂.isSome = true)
    (hb : (b₁ ()).isSome = true → (b₂ ()).isSome = true)
    (he : (a₁.orElse b₁).isSome = true) : (a₂.orElse b₂).isSome = true := by
  cases a₁ with
  | some c => exact isSome_orElse_left (ha rfl)
  | none => exact isSome_orElse_right (hb he)

/-! ### Constant factors, merged exponentials -/

lemma cfRun_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (P : CFPlan) (e : UE)
    (he : (cfRun D₁ P e).isSome = true) : (cfRun D₂ P e).isSome = true := by
  unfold cfRun at he ⊢
  split_ifs at he ⊢
  · generalize P.sp e = o at he ⊢
    rcases o with _ | p
    · cases he
    · exact hd _ he
  · cases he

/-- **`daPost` answers wherever its decider does.** -/
lemma mono_daPost : Mono daPost := by
  intro D₁ D₂ hd e he
  unfold daPost at he ⊢
  refine dom_orElse (dom_orElse (cfRun_dom hd _ e) (cfRun_dom hd _ e)) ?_ he
  intro h
  split_ifs at h ⊢
  · cases h
  · exact hd _ h

/-- **`mrgRun` answers wherever its decider does.** -/
lemma mono_mrgRun : Mono mrgRun := by
  intro D₁ D₂ hd e he
  unfold mrgRun at he ⊢
  split_ifs at he ⊢
  · exact hd _ he
  · cases he

/-! ### A line of a conic as the variable -/

lemma conPTry_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (a₀ e X Y F : UE)
    (he : (conPTry D₁ a₀ e X Y F).isSome = true) : (conPTry D₂ a₀ e X Y F).isSome = true := by
  unfold conPTry at he ⊢
  split_ifs at he ⊢
  · exact hd _ he
  · cases he

lemma conInf_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (a₀ e : UE) (c₀ c₁ c₂ : ℚ)
    (he : (conInf D₁ a₀ e c₀ c₁ c₂).isSome = true) : (conInf D₂ a₀ e c₀ c₁ c₂).isSome = true := by
  unfold conInf at he ⊢
  generalize qSqrt? c₂ = o at he ⊢
  rcases o with _ | s
  · cases he
  · dsimp only at he ⊢
    split_ifs at he ⊢
    · exact conPTry_dom hd _ _ _ _ _ he
    · cases he

lemma conFin_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (a₀ e : UE) (c₀ c₁ c₂ : ℚ)
    (he : (conFin D₁ a₀ e c₀ c₁ c₂).isSome = true) : (conFin D₂ a₀ e c₀ c₁ c₂).isSome = true := by
  unfold conFin at he ⊢
  refine dom_findSome _ (fun pt h ↦ ?_) he
  split_ifs at h ⊢
  · exact conPTry_dom hd _ _ _ _ _ h
  · cases h

lemma uDecideConPG_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (a₀ e : UE)
    (he : (uDecideConPG D₁ a₀ e).isSome = true) : (uDecideConPG D₂ a₀ e).isSome = true := by
  unfold uDecideConPG at he ⊢
  generalize radPoly? a₀ = o at he ⊢
  rcases o with _ | (_ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, l⟩⟩⟩⟩)
  · cases he
  · cases he
  · cases he
  · cases he
  · dsimp only at he ⊢
    split_ifs at he ⊢
    · exact dom_orElse (conInf_dom hd _ _ _ _ _) (conFin_dom hd _ _ _ _ _) he
    · cases he
  · cases he

lemma uDecideConP_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) : Dom (uDecideConP D₁)
    (uDecideConP D₂) := by
  intro e he
  unfold uDecideConP at he ⊢
  refine dom_findSome _ (fun nd ↦ ?_) he
  split
  · exact uDecideConPG_dom hd _ _
  · exact id

lemma uDecideMobG_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) (k : ℕ) (a₀ e : UE)
    (he : (uDecideMobG D₁ k a₀ e).isSome = true) : (uDecideMobG D₂ k a₀ e).isSome = true := by
  unfold uDecideMobG at he ⊢
  generalize mobCoef a₀ = o at he ⊢
  rcases o with _ | ⟨α, β, γ, δ⟩
  · cases he
  · dsimp only at he ⊢
    split_ifs at he ⊢
    · exact hd _ he
    · cases he

lemma uDecideMobConP_dom {D₁ D₂ : UE → Option Bool} (hd : Dom D₁ D₂) : Dom (uDecideMobConP D₁)
    (uDecideMobConP D₂) := by
  intro e he
  unfold uDecideMobConP at he ⊢
  refine dom_findSome _ (fun nd ↦ ?_) he
  split
  · exact uDecideMobG_dom (uDecideConP_dom hd) _ _ _
  · exact id

/-- **`asRead` answers wherever its decider does.** -/
lemma mono_asRead : Mono asRead := by
  intro D₁ D₂ hd e he
  unfold asRead at he ⊢
  exact dom_orElse (uDecideConP_dom hd e) (uDecideMobConP_dom hd e) he

/-! ### The readings of `Mixed/CompleteX.lean`, in turn -/

/-- **The readings in turn**: `twrRead`, `daPost`, `mrgRun`, `asRead`. -/
def rdX (D : UE → Option Bool) (e : UE) : Option Bool :=
  (((twrRead D e).orElse fun _ ↦ daPost D e).orElse fun _ ↦ mrgRun D e).orElse fun _ ↦ asRead D e

/-- **`rdX` answers wherever its decider does.** -/
lemma mono_rdX : Mono rdX :=
  mono_or (mono_or (mono_or mono_twrRead mono_daPost) mono_mrgRun) mono_asRead

/-- **`rdX` is correct** for every correct decider. -/
lemma rdX_ok (D : UE → Option Bool) (hD : UOK D) : UOK (rdX D) :=
  (((twrRead_ok D hD).orElse (daPost_ok D hD)).orElse (mrgRun_ok D hD)).orElse (asRead_ok D hD)

end CX

end Uni
