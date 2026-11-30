import RischTragerBronstein.Mixed.UnifiedTrigRt
import RischTragerBronstein.Mixed.Biquad4

/-!
# Sines and cosines with a root of a linear polynomial: the variable `w = (α x + β)^(1/k)`

`√(1 + x) sin x`, `√(1 + x) sin(1 + x)`, `sin(x)/√(2x − 1)`: an expression in `x`,
`root(α x + β, k)` and the sine and cosine of an argument `b` in them. With
`w = root(α x + β, k)` as the variable (`x = (wᵏ − β)/α`, `dx = (k/α) w^{k−1} dw`) it is an
expression in `w`, `sin b`, `cos b` without nodes, decided by `tDecide`; the field and `S`, `C`
are the same, the derivation is `(k/α) w^{k−1} d/dx` (`tDecideRtL`, `tDecideRtL_spec`), as in
`tDecideRt` for the radicand `x`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `x ↦ (wᵏ − β)/α`, `root(r, k) ↦ w`: the expression in the variable `w`. -/
def rtSigL (r : UE) (k : ℕ) (α β : ℚ) : UE → Option UE
  | .x => some (.mul (.add (pw .x k) (.cst (-β))) (.cst (1 / α)))
  | .cst q => some (.cst q)
  | .add a b => (rtSigL r k α β a).bind fun a' ↦ (rtSigL r k α β b).map fun b' ↦ .add a' b'
  | .mul a b => (rtSigL r k α β a).bind fun a' ↦ (rtSigL r k α β b).map fun b' ↦ .mul a' b'
  | .neg a => (rtSigL r k α β a).map .neg
  | .inv a => (rtSigL r k α β a).map .inv
  | .root j a => if j = k ∧ a = r then some .x else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- The same on an expression with sines and cosines. -/
def rtSigLT (r : UE) (k : ℕ) (α β : ℚ) : UT → Option UT
  | .u e => (rtSigL r k α β e).map .u
  | .add a b => (rtSigLT r k α β a).bind fun a' ↦ (rtSigLT r k α β b).map fun b' ↦ .add a' b'
  | .mul a b => (rtSigLT r k α β a).bind fun a' ↦ (rtSigLT r k α β b).map fun b' ↦ .mul a' b'
  | .neg a => (rtSigLT r k α β a).map .neg
  | .inv a => (rtSigLT r k α β a).map .inv
  | .sinK j => some (.sinK j)
  | .cosK j => some (.cosK j)

section Val

variable {E : Type*} [Field E] [CharZero E] (r : UE) (k : ℕ) (α β : ℚ) (x w : E) (ρ ρ' : UE → E)

lemma rtSigL_val (hα : α ≠ 0) (hw : w ^ k = (α : E) * x + β) (hρ : ρ (.root k r) = w) :
    ∀ (m m' : UE), rtSigL r k α β m = some m' → UE.val w ρ' m' = UE.val x ρ m
  | .x, m', h => by
    obtain rfl := Option.some.inj h
    simp only [UE.val, val_pw, hw]
    have hα' : (α : E) ≠ 0 := Rat.cast_ne_zero.mpr hα
    push_cast
    field_simp
    ring
  | .cst q, m', h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, m', h => by
    simp only [rtSigL] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSigL_val hα hw hρ a a' ha, rtSigL_val hα hw hρ b b' hb]
  | .mul a b, m', h => by
    simp only [rtSigL] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSigL_val hα hw hρ a a' ha, rtSigL_val hα hw hρ b b' hb]
  | .neg a, m', h => by
    simp only [rtSigL] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSigL_val hα hw hρ a a' ha]
  | .inv a, m', h => by
    simp only [rtSigL] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSigL_val hα hw hρ a a' ha]
  | .root j a, m', h => by
    simp only [rtSigL] at h
    split_ifs at h with hj
    obtain rfl := Option.some.inj h
    obtain ⟨rfl, rfl⟩ := hj
    exact hρ.symm
  | .exp a, m', h => by simp [rtSigL] at h
  | .log a, m', h => by simp [rtSigL] at h
  | .atan a, m', h => by simp [rtSigL] at h

lemma rtSigLT_val (S C : E) (hα : α ≠ 0) (hw : w ^ k = (α : E) * x + β)
    (hρ : ρ (.root k r) = w) :
    ∀ (e e' : UT), rtSigLT r k α β e = some e' → e'.val w ρ' S C = e.val x ρ S C
  | .u m, e', h => by
    simp only [rtSigLT] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigL_val r k α β x w ρ ρ' hα hw hρ m m' hm
  | .add a b, e', h => by
    simp only [rtSigLT] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigLT_val S C hα hw hρ a a' ha, rtSigLT_val S C hα hw hρ b b' hb]
  | .mul a b, e', h => by
    simp only [rtSigLT] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigLT_val S C hα hw hρ a a' ha, rtSigLT_val S C hα hw hρ b b' hb]
  | .neg a, e', h => by
    simp only [rtSigLT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigLT_val S C hα hw hρ a a' ha]
  | .inv a, e', h => by
    simp only [rtSigLT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigLT_val S C hα hw hρ a a' ha]
  | .sinK j, e', h => by
    obtain rfl := Option.some.inj h
    rfl
  | .cosK j, e', h => by
    obtain rfl := Option.some.inj h
    rfl

end Val

/-- The coefficients `(β, α)` of a linear polynomial expression. -/
def linOf (r : UE) : Option (ℚ × ℚ) :=
  match (polyOf r).map trim with
  | some [β, α] => if α ≠ 0 then some (β, α) else none
  | _ => none

lemma linOf_val {E : Type*} [Field E] [CharZero E] (x : E) (ρ : UE → E) (r : UE) (β α : ℚ)
    (h : linOf r = some (β, α)) : UE.val x ρ r = (α : E) * x + β := by
  unfold linOf at h
  split at h
  · rename_i β' α' hp
    split_ifs at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    rw [polyOf_val x ρ r p hp1]
    have : P x p = P x (trim p) := by unfold P; rw [toPoly_trim]
    rw [this, hp2]
    simp [P, toPoly_cons]
    ring
  · cases h

/-- **The decision with `w = root(α x + β, k)` as the variable**: the nodes of the expression are
the root `root(r, k)` only, `r` a linear polynomial; `tDecide` on `(k/α) w^{k−1}` times the
expression in `w`. -/
def tDecideRtL (k : ℕ) (r : UE) (b : UE) (e : UT) : Option Bool :=
  (linOf r).bind fun (βα : ℚ × ℚ) ↦
    (rtSigL r k βα.2 βα.1 b).bind fun b' ↦
      (rtSigLT r k βα.2 βα.1 e).bind fun e' ↦
        if decide (0 < k) && decide (UE.root k r ∈ (e.shadow b).nodes) &&
            (e.shadow b).nodes.all (fun n ↦ decide (n = UE.root k r)) &&
            decide (((UT.mul (.u (.mul (.cst (k / βα.2)) (pw .x (k - 1)))) e').shadow b').nodes =
              []) then
          tDecide b' (UT.mul (.u (.mul (.cst (k / βα.2)) (pw .x (k - 1)))) e')
        else none

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the same field, the derivation rescaled
/-- **`tDecideRtL` is correct.** -/
theorem tDecideRtL_spec (k : ℕ) (r : UE) (b : UE) (e : UT) (ans : Bool)
    (h : tDecideRtL k r b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideRtL at h
  obtain ⟨⟨β, α⟩, hlin, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hb' he' h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨hk, hroot⟩, hall⟩, hnil⟩ := hchk
  have hα : α ≠ 0 := by
    unfold linOf at hlin
    split at hlin
    · split_ifs at hlin with hα'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hlin)
      exact hα'
    · cases hlin
  have hα' : (α : E) ≠ 0 := Rat.cast_ne_zero.mpr hα
  obtain ⟨w, hwd⟩ : ∃ w : E, w = ρ (.root k r) := ⟨_, rfl⟩
  have hw : w ^ k = (α : E) * x + β := by
    rw [hwd, hR.1 k r hroot, linOf_val x ρ r β α hlin]
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 : ((α : E) * x + β)′ = 0 := by
      rw [← hw, h0, zero_pow (Nat.pos_iff_ne_zero.mp hk), map_zero]
    rw [map_add, Derivation.leibniz, hx, Differential.deriv_ratCast_L,
      Differential.deriv_ratCast_L] at h1
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact hα' h1
  obtain ⟨c, hc⟩ : ∃ c : E, c = ((k / α : ℚ) : E) * w ^ (k - 1) := ⟨_, rfl⟩
  have hk0 : (k : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero ?_ (pow_ne_zero _ hw0)
    push_cast
    exact div_ne_zero hk0 hα'
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun a ↦ by
      change c * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hw1 : (rescale dE c).deriv w = 1 := by
    have h1 : (w ^ k)′ = α := by
      rw [hw, map_add, Derivation.leibniz, hx, Differential.deriv_ratCast_L,
        Differential.deriv_ratCast_L]
      simp
    rw [Derivation.leibniz_pow] at h1
    simp only [nsmul_eq_mul, smul_eq_mul] at h1
    rw [hd, hc]
    push_cast
    field_simp
    linear_combination h1
  have hvb : UE.val w ρ b' = UE.val x ρ b :=
    rtSigL_val r k α β x w ρ ρ hα hw hwd.symm b b' hb'
  have hve : e'.val w ρ S C = e.val x ρ S C :=
    rtSigLT_val r k α β x w ρ ρ S C hα hw hwd.symm e e' he'
  have hR' : @Realizes E _ _ (rescale dE c) w ρ
      ((UT.mul (.u (.mul (.cst (k / α)) (pw .x (k - 1)))) e').shadow b') := by
    refine ⟨fun j a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun q hn ↦ ?_⟩ <;>
    · rw [hnil] at hn
      cases hn
  have key := @tDecide_spec Kc E _ _ _ _ (rescale dE c) hDA _ _ b' _ ans h hC w ρ S C hw1 hR'
    (by
      change c * S′ = (rescale dE c).deriv (UE.val w ρ b') * C
      rw [hvb, hd, hS]
      ring)
    (by
      change c * C′ = -((rescale dE c).deriv (UE.val w ρ b') * S)
      rw [hvb, hd, hCd]
      ring)
    hSC
    (fun z ↦ by
      rw [hnil]
      refine (adjoin_le_iff.mpr ?_) (hG z)
      have hwM : w ∈ adjoin Kc (({w, S, C} : Set E) ∪ ρ '' {s | s ∈ ([] : List UE)}) :=
        subset_adjoin Kc _ (Or.inl (by simp))
      have hxe : x = (w ^ k - β) / α := by
        rw [hw]
        field_simp
        ring
      rintro v (hv | ⟨n, hn, rfl⟩)
      · rcases hv with rfl | rfl | rfl
        · rw [hxe]
          exact div_mem (sub_mem (pow_mem hwM k) (SubfieldClass.ratCast_mem _ β))
            (SubfieldClass.ratCast_mem _ α)
        · exact subset_adjoin Kc _ (Or.inl (by simp))
        · exact subset_adjoin Kc _ (Or.inl (by simp))
      · rw [hall n hn, ← hwd]
        exact hwM)
  have hval : (UT.mul (.u (.mul (.cst (k / α)) (pw .x (k - 1)))) e').val w ρ S C =
      c * e.val x ρ S C := by
    simp only [UT.val, UE.val, val_pw, hve, hc]
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0

end Uni
