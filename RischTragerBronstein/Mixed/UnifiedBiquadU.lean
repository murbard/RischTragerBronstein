import RischTragerBronstein.Mixed.UnifiedTwRead
import RischTragerBronstein.Mixed.UnifiedKumExact
import RischTragerBronstein.Mixed.OneRadX

/-!
# Two square roots split over the three quadratic subfields, the parts decided by any decider (a137)

`biquad_specG` (`Mixed/KumBiquad.lean`) splits an expression in `x`, `y₁ = √a`, `y₂ = √b`
(`a`, `b`, `ab/g²` squarefree of positive degree) as `(n₀ + n₁y₁ + n₂y₂ + n₃y₁y₂)/d` into three
parts on the curves `y₁² = a`, `y₂² = b`, `w² = ab/g²` (`w = y₁y₂/g`): the sum is elementary iff
every part is (the two square roots are independent, `biquad_indep`; the conjugations of the
biquadratic field). Its parts were decided by Kummer certificates only (`biquad_spec`), which do
not exist for curves of genus ≥ 1 with poles: `1/(√(x² − 3x − 3) + √(−x³ + 3x² + 2x + 3))` and
`1/(√(−x³ + 3x² + x − 1) + √(2x³ − 3x² + 2x − 1))` ran 20 s without an answer.

Here the parts are decided by **any decider `D` correct in the shape of `uDecideS_spec`**
(`UOK`): a part `t` on `y² = p` is read as the unified expression with `y = √p`
(`rawU D`, `rawU_sound`: `RawSound`), so `runBiquadU D` is correct (`runBiquadU_ok`). The
decider of the tool for the parts, `bqPartD`: an antiderivative checked on the curve
(`uDecideKA`), then the one-radical deciders `uDecideORX` (`bqPartD_ok`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE CPoly Biquad Curves.MT.Front

/-- A tree in `x`, `y` (no exponential or logarithm) as a unified expression with `y ↦ Y`. -/
def eeU (Y : UE) : EE → Option UE
  | .x => some .x
  | .y => some Y
  | .cst c => some (.cst c)
  | .add a b =>
    match eeU Y a, eeU Y b with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .mul a b =>
    match eeU Y a, eeU Y b with
    | some a', some b' => some (.mul a' b')
    | _, _ => none
  | .neg a => (eeU Y a).map .neg
  | .inv a => (eeU Y a).map .inv
  | .exp _ => none
  | .log _ => none

lemma eeU_nodes (Y : UE) : ∀ (t : EE) (u : UE), eeU Y t = some u → ∀ m ∈ u.nodes, m ∈ Y.nodes
  | .x, u, h, m, hm => by simp only [eeU, Option.some.injEq] at h; subst h; simp [UE.nodes] at hm
  | .y, u, h, m, hm => by simp only [eeU, Option.some.injEq] at h; subst h; exact hm
  | .cst _, u, h, m, hm => by
    simp only [eeU, Option.some.injEq] at h; subst h; simp [UE.nodes] at hm
  | .add a b, u, h, m, hm => by
    simp only [eeU] at h
    cases ha : eeU Y a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : eeU Y b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [UE.nodes, List.mem_append] at hm
        rcases hm with hm | hm
        · exact eeU_nodes Y a a' ha m hm
        · exact eeU_nodes Y b b' hb m hm
  | .mul a b, u, h, m, hm => by
    simp only [eeU] at h
    cases ha : eeU Y a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : eeU Y b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [UE.nodes, List.mem_append] at hm
        rcases hm with hm | hm
        · exact eeU_nodes Y a a' ha m hm
        · exact eeU_nodes Y b b' hb m hm
  | .neg a, u, h, m, hm => by
    simp only [eeU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact eeU_nodes Y a a' ha m hm
  | .inv a, u, h, m, hm => by
    simp only [eeU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact eeU_nodes Y a a' ha m hm
  | .exp _, u, h, _, _ => by simp [eeU] at h
  | .log _, u, h, _, _ => by simp [eeU] at h

lemma eeU_val {F : Type*} [Field F] (x : F) (ρ : UE → F) (Y : UE) (hY : ∃ n a, Y = .root n a) :
    ∀ (t : EE) (u : UE), eeU Y t = some u → UE.val x ρ u = evRaw x (ρ Y) t
  | .x, u, h => by simp only [eeU, Option.some.injEq] at h; subst h; rfl
  | .y, u, h => by
    simp only [eeU, Option.some.injEq] at h; subst h
    obtain ⟨n, a, rfl⟩ := hY; rfl
  | .cst _, u, h => by simp only [eeU, Option.some.injEq] at h; subst h; rfl
  | .add a b, u, h => by
    simp only [eeU] at h
    cases ha : eeU Y a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : eeU Y b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [UE.val, evRaw, eeU_val x ρ Y hY a a' ha, eeU_val x ρ Y hY b b' hb]
  | .mul a b, u, h => by
    simp only [eeU] at h
    cases ha : eeU Y a with
    | none => simp [ha] at h
    | some a' =>
      cases hb : eeU Y b with
      | none => simp [ha, hb] at h
      | some b' =>
        simp only [ha, hb, Option.some.injEq] at h
        subst h
        simp only [UE.val, evRaw, eeU_val x ρ Y hY a a' ha, eeU_val x ρ Y hY b b' hb]
  | .neg a, u, h => by
    simp only [eeU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, evRaw, eeU_val x ρ Y hY a a' ha]
  | .inv a, u, h => by
    simp only [eeU] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, evRaw, eeU_val x ρ Y hY a a' ha]
  | .exp _, u, h => by simp [eeU] at h
  | .log _, u, h => by simp [eeU] at h

/-- `√p` as a node. -/
def rawY (p : CPoly ℚ) : UE := .root 2 (twPolyUE (CPoly.trim p))

/-- A tree that is syntactically zero (a product with a zero factor, a sum of zeros). -/
def eeZero : EE → Bool
  | .cst c => decide (c = 0)
  | .add a b => eeZero a && eeZero b
  | .mul a b => eeZero a || eeZero b
  | .neg a => eeZero a
  | _ => false

lemma eeZero_val {F : Type*} [Field F] (x y : F) : ∀ t : EE, eeZero t = true → evRaw x y t = 0
  | .cst c, h => by simp only [eeZero, decide_eq_true_eq] at h; subst h; simp [evRaw]
  | .add a b, h => by
    simp only [eeZero, Bool.and_eq_true] at h
    simp [evRaw, eeZero_val x y a h.1, eeZero_val x y b h.2]
  | .mul a b, h => by
    simp only [eeZero, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [evRaw, eeZero_val x y a h]
    · simp [evRaw, eeZero_val x y b h]
  | .neg a, h => by simp only [eeZero] at h; simp [evRaw, eeZero_val x y a h]
  | .x, h => by simp [eeZero] at h
  | .y, h => by simp [eeZero] at h
  | .inv _, h => by simp [eeZero] at h
  | .exp _, h => by simp [eeZero] at h
  | .log _, h => by simp [eeZero] at h

/-- **A part on `y² = p` decided by `D`**: a zero part is elementary; otherwise the tree read with
`y = √p`, plus `0 · √p` (the node present, for the generation hypothesis). -/
def rawU (D : UE → Option Bool) (p : CPoly ℚ) (t : EE) : Option Bool :=
  if eeZero t then some true
  else (eeU (rawY p) t).bind fun u ↦ D (.add u (.mul (.cst 0) (rawY p)))

lemma rawY_nodes (p : CPoly ℚ) : (rawY p).nodes = [rawY p] := by
  simp [rawY, UE.nodes, twPolyUE_nodes]

/-- **`rawU D` is sound** when `D` is correct. -/
theorem rawU_sound (D : UE → Option Bool) (hD : UOK D) : RawSound.{0} (rawU D) := by
  intro p t d h K F _ _ _ _ _ _ _ _ hC hconst x y hx hy hgen
  unfold rawU at h
  split_ifs at h with hz
  · obtain rfl := Option.some.inj h
    rw [eeZero_val x y t hz]
    simpa using hasElementaryIntegral_of_deriv (0 : F)
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  set ρ : UE → F := fun _ ↦ y with hρ
  set e : UE := .add u (.mul (.cst 0) (rawY p)) with he
  have hnodes : ∀ m ∈ e.nodes, m = rawY p := by
    intro m hm
    simp only [he, UE.nodes, List.mem_append, List.nil_append] at hm
    rcases hm with hm | hm
    · have := eeU_nodes _ t u hu m hm
      rw [rawY_nodes] at this
      simpa using this
    · rw [rawY_nodes] at hm
      simpa using hm
  have hmem : rawY p ∈ e.nodes := by
    simp [he, UE.nodes, rawY_nodes]
  have hR : UE.Realizes x ρ e := by
    refine ⟨fun j a hm ↦ ?_, fun a hm ↦ ?_, fun a hm ↦ ?_, fun a hm ↦ ?_,
      fun q hm _ _ _ ↦ ?_⟩
    · have := hnodes _ hm
      simp only [rawY, UE.root.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      show y ^ 2 = _
      rw [twPolyUE_val, hy, aeval_map_algebraMap]
      unfold P
      rw [toPoly_trim]
    · exact absurd (hnodes _ hm) (by simp [rawY])
    · exact absurd (hnodes _ hm) (by simp [rawY])
    · exact absurd (hnodes _ hm) (by simp [rawY])
    · exact absurd (hnodes _ hm) (by simp [rawY])
  have hG : UE.Gen K x ρ e := by
    intro z
    have hz : z ∈ adjoin K ({x} ∪ {y} : Set F) := by
      rw [← adjoin_adjoin_left]; exact hgen z
    refine adjoin.mono K _ _ ?_ hz
    rintro v (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨rawY p, hmem, rfl⟩
  have hval : UE.val x ρ e = evRaw x y t := by
    simp only [he, UE.val]
    rw [eeU_val x ρ (rawY p) ⟨2, _, rfl⟩ t u hu]
    simp [hρ]
  rw [← hval]
  exact hD e d h K F hC hconst x ρ hx hR hG

/-- **Two square roots, the parts decided by `D`** (the data `cc`, `g` checked by
`biquadRunG`). -/
def runBiquadU (D : UE → Option Bool) (a₁ a₂ : UE) (cc g : CPoly ℚ) (e : UE) : Option Bool :=
  if nodesIn e [.root 2 a₁, .root 2 a₂] then
    (polyOf a₁).bind fun a ↦ (polyOf a₂).bind fun b ↦
      (toME (.root 2 a₁) (.root 2 a₂) e).bind fun t ↦
        biquadRunG (rawU D) (rawU D) (rawU D) (trim a) (trim b) cc g t
  else none

/-- **`runBiquadU D` is correct** for every correct `D`. -/
theorem runBiquadU_ok (D : UE → Option Bool) (hD : UOK D) (a₁ a₂ : UE) (cc g : CPoly ℚ) :
    UOK (runBiquadU D a₁ a₂ cc g) := by
  intro e ans h K F _ _ _ _ _ _ _ _ hC hconst x ρ hx hR hG
  unfold runBiquadU at h
  split_ifs at h with hN
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hsub, hmem⟩ := nodesIn_iff hN
  have hy₁ : ρ (.root 2 a₁) ^ 2 = aeval x (toPoly (trim a)) := by
    rw [toPoly_trim]
    exact (hR.1 2 a₁ (hmem _ (by simp))).trans (polyOf_val x ρ a₁ a ha)
  have hy₂ : ρ (.root 2 a₂) ^ 2 = aeval x (toPoly (trim b)) := by
    rw [toPoly_trim]
    exact (hR.1 2 a₂ (hmem _ (by simp))).trans (polyOf_val x ρ a₂ b hb)
  have hgen : ∀ z : F, z ∈ adjoin K ({x, ρ (.root 2 a₁), ρ (.root 2 a₂)} : Set F) :=
    gen_mono hG [.root 2 a₁, .root 2 a₂] hsub _ (Or.inl rfl) (fun s hs ↦ by
      rcases List.mem_pair.mp hs with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
  have hv := toME_val x ρ (.root 2 a₁) (.root 2 a₂)
    (fun i ↦ if i = 0 then x else if i = 1 then ρ (.root 2 a₁) else ρ (.root 2 a₂))
    rfl rfl rfl e t ht
  rw [← hv]
  exact biquad_specG (rawU D) (rawU D) (rawU D) (rawU_sound D hD) (rawU_sound D hD)
    (rawU_sound D hD) (trim a) (trim b) cc g t ans h hC hconst x _ _ hx hy₁ hy₂ hgen _
    rfl rfl rfl

/-- **`uDecideKA` in the form `UOK`.** -/
theorem uDecideKA_ok : UOK uDecideKA := fun e ans h _ _ _ _ _ _ _ _ _ _ hC hc x ρ hx hR hG ↦
  uDecideKA_spec e ans h hC hc x ρ hx hR hG

/-- **The decider of the parts**: an antiderivative checked on the curve (`uDecideKA`, fast on
the elementary parts), then `uDecideORX`. -/
def bqPartD (e : UE) : Option Bool := (uDecideKA e).orElse fun _ ↦ uDecideORX e

theorem bqPartD_ok : UOK bqPartD := UOK.orElse uDecideKA_ok uDecideORX_ok

end Uni
