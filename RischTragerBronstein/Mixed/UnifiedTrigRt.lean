import RischTragerBronstein.Mixed.UnifiedRepl
import RischTragerBronstein.Mixed.UnifiedTrig

/-!
# Sines and cosines with a root of `x`: the variable `w = x^(1/k)`

`√x sin x`, `sin x/√x`, `sin √x`, `cos(√x)/x`: an expression in `x`, `root(x, k)` and the sine
and cosine of an argument `b` in them. With `w = root(x, k)` as the variable (`x = wᵏ`,
`dx = k w^{k−1} dw`) it is an expression in `w`, `sin b`, `cos b` without nodes, decided by
`tDecide`; the field and `S`, `C` are the same, the derivation is `k w^{k−1} d/dx`
(`tDecideRt`, `tDecideRt_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- `x ↦ wᵏ`, `root(x, k) ↦ w`: the expression in the variable `w`. -/
def rtSig (k : ℕ) : UE → Option UE
  | .x => some (pw .x k)
  | .cst q => some (.cst q)
  | .add a b => (rtSig k a).bind fun a' ↦ (rtSig k b).map fun b' ↦ .add a' b'
  | .mul a b => (rtSig k a).bind fun a' ↦ (rtSig k b).map fun b' ↦ .mul a' b'
  | .neg a => (rtSig k a).map .neg
  | .inv a => (rtSig k a).map .inv
  | .root j a => if j = k ∧ a = .x then some .x else none
  | .exp _ => none
  | .log _ => none
  | .atan _ => none

/-- The same on an expression with sines and cosines. -/
def rtSigT (k : ℕ) : UT → Option UT
  | .u e => (rtSig k e).map .u
  | .add a b => (rtSigT k a).bind fun a' ↦ (rtSigT k b).map fun b' ↦ .add a' b'
  | .mul a b => (rtSigT k a).bind fun a' ↦ (rtSigT k b).map fun b' ↦ .mul a' b'
  | .neg a => (rtSigT k a).map .neg
  | .inv a => (rtSigT k a).map .inv
  | .sinK j => some (.sinK j)
  | .cosK j => some (.cosK j)

section Val

variable {E : Type*} [Field E] (k : ℕ) (x w : E) (ρ ρ' : UE → E)

lemma rtSig_val (hw : w ^ k = x) (hρ : ρ (.root k .x) = w) :
    ∀ (m m' : UE), rtSig k m = some m' → UE.val w ρ' m' = UE.val x ρ m
  | .x, m', h => by
    obtain rfl := Option.some.inj h
    rw [val_pw]
    exact hw
  | .cst q, m', h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, m', h => by
    simp only [rtSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSig_val hw hρ a a' ha, rtSig_val hw hρ b b' hb]
  | .mul a b, m', h => by
    simp only [rtSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSig_val hw hρ a a' ha, rtSig_val hw hρ b b' hb]
  | .neg a, m', h => by
    simp only [rtSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSig_val hw hρ a a' ha]
  | .inv a, m', h => by
    simp only [rtSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSig_val hw hρ a a' ha]
  | .root j a, m', h => by
    simp only [rtSig] at h
    split_ifs at h with hj
    obtain rfl := Option.some.inj h
    obtain ⟨rfl, rfl⟩ := hj
    exact hρ.symm
  | .exp a, m', h => by simp [rtSig] at h
  | .log a, m', h => by simp [rtSig] at h
  | .atan a, m', h => by simp [rtSig] at h

lemma rtSigT_val (S C : E) (hw : w ^ k = x) (hρ : ρ (.root k .x) = w) :
    ∀ (e e' : UT), rtSigT k e = some e' → e'.val w ρ' S C = e.val x ρ S C
  | .u m, e', h => by
    simp only [rtSigT] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSig_val k x w ρ ρ' hw hρ m m' hm
  | .add a b, e', h => by
    simp only [rtSigT] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigT_val S C hw hρ a a' ha, rtSigT_val S C hw hρ b b' hb]
  | .mul a b, e', h => by
    simp only [rtSigT] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigT_val S C hw hρ a a' ha, rtSigT_val S C hw hρ b b' hb]
  | .neg a, e', h => by
    simp only [rtSigT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigT_val S C hw hρ a a' ha]
  | .inv a, e', h => by
    simp only [rtSigT] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigT_val S C hw hρ a a' ha]
  | .sinK j, e', h => by
    obtain rfl := Option.some.inj h
    rfl
  | .cosK j, e', h => by
    obtain rfl := Option.some.inj h
    rfl

end Val

/-- **The decision with `w = root(x, k)` as the variable**: the nodes of the expression are the
root `root(x, k)` only, the expression in `w` has none; `tDecide` on `k w^{k−1}` times it. -/
def tDecideRt (k : ℕ) (b : UE) (e : UT) : Option Bool :=
  (rtSig k b).bind fun b' ↦
    (rtSigT k e).bind fun e' ↦
      if decide (0 < k) && decide (UE.root k .x ∈ (e.shadow b).nodes) &&
          (e.shadow b).nodes.all (fun n ↦ decide (n = UE.root k .x)) &&
          decide (((UT.mul (.u (.mul (.cst k) (pw .x (k - 1)))) e').shadow b').nodes = []) then
        tDecide b' (UT.mul (.u (.mul (.cst k) (pw .x (k - 1)))) e')
      else none

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 1600000 in
-- the same field, the derivation rescaled
/-- **`tDecideRt` is correct.** -/
theorem tDecideRt_spec (k : ℕ) (b : UE) (e : UT) (ans : Bool) (h : tDecideRt k b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideRt at h
  obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨hk, hroot⟩, hall⟩, hnil⟩ := hchk
  obtain ⟨w, hwd⟩ : ∃ w : E, w = ρ (.root k .x) := ⟨_, rfl⟩
  have hw : w ^ k = x := by rw [hwd]; exact hR.1 k .x hroot
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx; exact zero_ne_one hx
  have hw0 : w ≠ 0 := fun h0 ↦ hx0 (by rw [← hw, h0, zero_pow (Nat.pos_iff_ne_zero.mp hk)])
  obtain ⟨c, hc⟩ : ∃ c : E, c = (k : E) * w ^ (k - 1) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)) (pow_ne_zero _ hw0)
  have hd : ∀ z : E, (rescale dE c).deriv z = c * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE c) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE c) (fun a ↦ by
      change c * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hw1 : (rescale dE c).deriv w = 1 := by
    have h1 : (w ^ k)′ = 1 := by rw [hw, hx]
    rw [Derivation.leibniz_pow] at h1
    simp only [nsmul_eq_mul, smul_eq_mul] at h1
    rw [hd, hc]
    linear_combination h1
  have hvb : UE.val w ρ b' = UE.val x ρ b := rtSig_val k x w ρ ρ hw hwd.symm b b' hb'
  have hve : e'.val w ρ S C = e.val x ρ S C := rtSigT_val k x w ρ ρ S C hw hwd.symm e e' he'
  have hR' : @Realizes E _ _ (rescale dE c) w ρ
      ((UT.mul (.u (.mul (.cst k) (pw .x (k - 1)))) e').shadow b') := by
    refine ⟨fun j a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun a hn ↦ ?_, fun q hn ↦ ?_⟩ <;>
    · rw [hnil] at hn
      cases hn
  have key := @tDecide_spec Kc E _ _ _ _ (rescale dE c) hDA _ _ b' _ ans h hC w ρ S C hw1 hR'
    (by
      show c * S′ = (rescale dE c).deriv (UE.val w ρ b') * C
      rw [hvb, hd, hS]
      ring)
    (by
      show c * C′ = -((rescale dE c).deriv (UE.val w ρ b') * S)
      rw [hvb, hd, hCd]
      ring)
    hSC
    (fun z ↦ by
      rw [hnil]
      refine (adjoin_le_iff.mpr ?_) (hG z)
      have hwM : w ∈ adjoin Kc (({w, S, C} : Set E) ∪ ρ '' {s | s ∈ ([] : List UE)}) :=
        subset_adjoin Kc _ (Or.inl (by simp))
      rintro v (hv | ⟨n, hn, rfl⟩)
      · rcases hv with rfl | rfl | rfl
        · rw [← hw]
          exact pow_mem hwM k
        · exact subset_adjoin Kc _ (Or.inl (by simp))
        · exact subset_adjoin Kc _ (Or.inl (by simp))
      · rw [hall n hn, ← hwd]
        exact hwM)
  have hval : (UT.mul (.u (.mul (.cst k) (pw .x (k - 1)))) e').val w ρ S C =
      c * e.val x ρ S C := by
    simp only [UT.val, UE.val, val_pw, hve, hc]
    push_cast
    ring
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0

end Uni
