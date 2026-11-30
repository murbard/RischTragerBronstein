import RischTragerBronstein.Mixed.UnifiedTrigShiftR

/-!
# The reading `usOfN` preserves the value

For the expression `e : UTN` with the sines and cosines of the multiples of the arguments
`bⱼ = kⱼ β + nⱼ η`, the expression `u = usOfN ks e : US` has the same value when the sine and
the cosine of `bⱼ` are given by the addition formulas from `S = sin β`, `C = cos β`,
`P = cos η`, `Q = sin η` (`P² + Q² = 1`): `usOfN_val`. With `tDecideSN_spec` this gives the
decision for the value of the parsed expression itself (`tDecideSN_spec_val`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

namespace US

variable {E : Type*} [Field E]

/-- The product of two rotations `(cos, sin)`. -/
def mulP (a b : E × E) : E × E := (a.1 * b.1 - a.2 * b.2, a.2 * b.1 + a.1 * b.2)

/-- The conjugate rotation. -/
def cnj (a : E × E) : E × E := (a.1, -a.2)

lemma mulP_comm (a b : E × E) : mulP a b = mulP b a := by
  simp only [mulP, Prod.mk.injEq]; constructor <;> ring

lemma mulP_assoc (a b c : E × E) : mulP (mulP a b) c = mulP a (mulP b c) := by
  simp only [mulP, Prod.mk.injEq]; constructor <;> ring

lemma mulP_one (a : E × E) : mulP a (1, 0) = a := by
  simp only [mulP, mul_one, mul_zero, sub_zero, add_zero]

lemma cnj_mulP (a b : E × E) : cnj (mulP a b) = mulP (cnj a) (cnj b) := by
  simp only [cnj, mulP, Prod.mk.injEq]; constructor <;> ring

lemma csK_succ (S C : E) (k : ℕ) : UT.csK S C (k + 1) = mulP (UT.csK S C k) (C, S) := rfl

lemma csK_add (S C : E) (a : ℕ) : ∀ b : ℕ, UT.csK S C (a + b) = mulP (UT.csK S C a) (UT.csK S C b)
  | 0 => by simp [UT.csK, mulP]
  | b + 1 => by
    rw [← add_assoc, csK_succ, csK_add S C a b, csK_succ, mulP_assoc]

lemma csK_norm (S C : E) (h : S ^ 2 + C ^ 2 = 1) :
    ∀ k : ℕ, mulP (UT.csK S C k) (cnj (UT.csK S C k)) = (1, 0)
  | 0 => by simp [UT.csK, mulP, cnj]
  | k + 1 => by
    have ih := csK_norm S C h k
    simp only [mulP, cnj, Prod.mk.injEq] at ih ⊢
    simp only [UT.csK]
    constructor
    · linear_combination (S ^ 2 + C ^ 2) * ih.1 + h
    · ring

lemma csK_neg (S C : E) : ∀ m : ℕ, UT.csK (-S) C m = cnj (UT.csK S C m)
  | 0 => by simp [UT.csK, cnj]
  | m + 1 => by
    simp only [UT.csK, csK_neg S C m, cnj, Prod.mk.injEq]
    constructor <;> ring

lemma csZ_nat (P Q : E) (m : ℕ) : csZ P Q (m : ℤ) = UT.csK Q P m := rfl

lemma csZ_negNat (P Q : E) : ∀ m : ℕ, csZ P Q (-(m : ℤ)) = cnj (UT.csK Q P m)
  | 0 => by simp [csZ, UT.csK, cnj]
  | m + 1 => rfl

/-- **The addition formula for the multiples `n η`, `n ∈ ℤ`.** -/
lemma csZ_add (P Q : E) (hPQ : P ^ 2 + Q ^ 2 = 1) (a b : ℤ) :
    csZ P Q (a + b) = mulP (csZ P Q a) (csZ P Q b) := by
  have hn : Q ^ 2 + P ^ 2 = 1 := by rw [add_comm]; exact hPQ
  have hN := csK_norm Q P hn
  have key : ∀ (m₁ m₂ : ℕ), csZ P Q ((m₁ : ℤ) + -(m₂ : ℤ)) =
      mulP (csZ P Q m₁) (csZ P Q (-(m₂ : ℤ))) := by
    intro m₁ m₂
    rw [csZ_nat, csZ_negNat]
    rcases le_total m₂ m₁ with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have : ((m₂ + d : ℕ) : ℤ) + -(m₂ : ℤ) = (d : ℤ) := by push_cast; ring
      rw [this, csZ_nat, add_comm m₂ d, csK_add, mulP_assoc, hN, mulP_one]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have : (m₁ : ℤ) + -((m₁ + d : ℕ) : ℤ) = -(d : ℤ) := by push_cast; ring
      rw [this, csZ_negNat, csK_add, cnj_mulP, ← mulP_assoc, hN, mulP_comm, mulP_one]
  rcases Int.eq_nat_or_neg a with ⟨m₁, rfl | rfl⟩ <;>
    rcases Int.eq_nat_or_neg b with ⟨m₂, rfl | rfl⟩
  · rw [← Nat.cast_add, csZ_nat, csZ_nat, csZ_nat, csK_add]
  · exact key m₁ m₂
  · rw [add_comm, key, mulP_comm]
  · rw [← neg_add, ← Nat.cast_add, csZ_negNat, csZ_negNat, csZ_negNat, csK_add, cnj_mulP]

/-- `(cos(k β + n η), sin(k β + n η))`. -/
def rot (S C P Q : E) (k : ℕ) (n : ℤ) : E × E := mulP (UT.csK S C k) (csZ P Q n)

lemma val_sinK (x : E) (ρ : UE → E) (S C P Q : E) (k : ℕ) (n : ℤ) :
    (US.sinK k n).val x ρ S C P Q = (rot S C P Q k n).2 := by
  simp only [US.val, rot, mulP]

lemma val_cosK (x : E) (ρ : UE → E) (S C P Q : E) (k : ℕ) (n : ℤ) :
    (US.cosK k n).val x ρ S C P Q = (rot S C P Q k n).1 := by
  simp only [US.val, rot, mulP]

/-- **The multiples of a rotation**: `cos(m θ)`, `sin(m θ)` for `θ = k β + n η`. -/
lemma csK_rot (S C P Q : E) (hPQ : P ^ 2 + Q ^ 2 = 1) (k : ℕ) (n : ℤ) :
    ∀ m : ℕ, UT.csK (rot S C P Q k n).2 (rot S C P Q k n).1 m =
      rot S C P Q (m * k) ((m : ℤ) * n)
  | 0 => by simp [UT.csK, rot, csZ, mulP]
  | m + 1 => by
    rw [csK_succ, csK_rot S C P Q hPQ k n m]
    have h1 : (m + 1) * k = m * k + k := by ring
    have h2 : ((m + 1 : ℕ) : ℤ) * n = (m : ℤ) * n + n := by push_cast; ring
    rw [h1, h2, rot, rot, rot, csK_add, csZ_add P Q hPQ]
    simp only [mulP, Prod.mk.injEq]
    constructor <;> ring

end US

variable {E : Type*} [Field E]

/-- **The value is preserved**: when `S j`, `C j` are the sine and the cosine of
`kⱼ β + nⱼ η` by the addition formulas (`sin(−θ) = −sin θ` for `kⱼ < 0`). -/
theorem usOfN_val (ks : List (ℤ × ℤ)) (x : E) (ρ : UE → E) (S C P Q : E)
    (hPQ : P ^ 2 + Q ^ 2 = 1) (S' C' : ℕ → E)
    (hSC' : ∀ j (k n : ℤ), ks[j]? = some (k, n) →
      (0 < k → (C' j, S' j) = US.rot S C P Q k.toNat n) ∧
      (¬ 0 < k → (C' j, -S' j) = US.rot S C P Q (-k).toNat (-n))) :
    ∀ (e : UTN) (u : US), usOfN ks e = some u → e.val x ρ S' C' = u.val x ρ S C P Q
  | .u w, u, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a c, u, h => by
    simp only [usOfN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [UTN.val, US.val, usOfN_val ks x ρ S C P Q hPQ S' C' hSC' a a' ha,
      usOfN_val ks x ρ S C P Q hPQ S' C' hSC' c c' hc]
  | .mul a c, u, h => by
    simp only [usOfN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [UTN.val, US.val, usOfN_val ks x ρ S C P Q hPQ S' C' hSC' a a' ha,
      usOfN_val ks x ρ S C P Q hPQ S' C' hSC' c c' hc]
  | .neg a, u, h => by
    simp only [usOfN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [UTN.val, US.val, usOfN_val ks x ρ S C P Q hPQ S' C' hSC' a a' ha]
  | .inv a, u, h => by
    simp only [usOfN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    simp only [UTN.val, US.val, usOfN_val ks x ρ S C P Q hPQ S' C' hSC' a a' ha]
  | .sinK j m, u, h => by
    simp only [usOfN] at h
    obtain ⟨⟨k, n⟩, hkn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hpos, hneg⟩ := hSC' j k n hkn
    simp only at h
    split_ifs at h with hm hk
    · obtain rfl := Option.some.inj h
      have e1 := hpos hk
      have hS : S' j = (US.rot S C P Q k.toNat n).2 := by rw [← e1]
      have hC : C' j = (US.rot S C P Q k.toNat n).1 := by rw [← e1]
      simp only [UTN.val, US.val_sinK]
      rw [hS, hC, US.csK_rot S C P Q hPQ]
    · obtain rfl := Option.some.inj h
      have e1 := hneg hk
      have hS : S' j = -(US.rot S C P Q (-k).toNat (-n)).2 := by
        have := congrArg Prod.snd e1
        simp only at this
        rw [← this, neg_neg]
      have hC : C' j = (US.rot S C P Q (-k).toNat (-n)).1 := by rw [← e1]
      simp only [UTN.val, US.val, US.val_sinK]
      rw [hS, hC, US.csK_neg, US.csK_rot S C P Q hPQ]
      simp only [US.cnj, US.rot, US.mulP, mul_neg]
  | .cosK j m, u, h => by
    simp only [usOfN] at h
    obtain ⟨⟨k, n⟩, hkn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hpos, hneg⟩ := hSC' j k n hkn
    simp only at h
    split_ifs at h with hm hk
    · obtain rfl := Option.some.inj h
      have e1 := hpos hk
      have hS : S' j = (US.rot S C P Q k.toNat n).2 := by rw [← e1]
      have hC : C' j = (US.rot S C P Q k.toNat n).1 := by rw [← e1]
      simp only [UTN.val, US.val_cosK]
      rw [hS, hC, US.csK_rot S C P Q hPQ]
    · obtain rfl := Option.some.inj h
      have e1 := hneg hk
      have hS : S' j = -(US.rot S C P Q (-k).toNat (-n)).2 := by
        have := congrArg Prod.snd e1
        simp only at this
        rw [← this, neg_neg]
      have hC : C' j = (US.rot S C P Q (-k).toNat (-n)).1 := by rw [← e1]
      simp only [UTN.val, US.val_cosK]
      rw [hS, hC, US.csK_neg, US.csK_rot S C P Q hPQ]
      simp only [US.cnj, US.rot, US.mulP, mul_neg]

section Spec

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc] [Differential E]
  [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

/-- **The decision for the parsed expression itself**: an answer of `tDecideSN bs e` is the
decision for the value of `e : UTN` when the sine and the cosine of the argument `bⱼ` are those
of `kⱼ β + nⱼ η` (the reading `shiftRead bs`) by the addition formulas, from `S = sin β`,
`C = cos β` (`S′ = β′ C`, `C′ = −β′ S`, `S² + C² = 1`) and the constants `P = cos η`,
`Q = sin η` (`P² + Q² = 1`), `P` transcendental over `ℚ` (Lindemann–Weierstrass). -/
theorem tDecideSN_spec_val (bs : List UE) (e : UTN) (β : CPoly ℚ) (η : ℚ) (u : US) (ans : Bool)
    (h : tDecideSN bs e = some (β, η, u, ans)) (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C P Q : E) (hx : x′ = 1)
    (hR : Realizes x ρ (u.shadow (ueOfPoly β)))
    (hS : S′ = (UE.val x ρ (ueOfPoly β))′ * C) (hCd : C′ = -((UE.val x ρ (ueOfPoly β))′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hP' : P′ = 0) (hQ' : Q′ = 0) (hPQ : P ^ 2 + Q ^ 2 = 1)
    (hPt : Transcendental ℚ P)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪
      ρ '' {s | s ∈ (u.shadow (ueOfPoly β)).nodes}))
    (S' C' : ℕ → E)
    (hSC' : ∀ ks, shiftRead bs = some (β, η, ks) → ∀ j (k n : ℤ), ks[j]? = some (k, n) →
      (0 < k → (C' j, S' j) = US.rot S C P Q k.toNat n) ∧
      (¬ 0 < k → (C' j, -S' j) = US.rot S C P Q (-k).toNat (-n))) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S' C') := by
  have key := tDecideSN_spec bs e β η u ans h hC x ρ S C P Q hx hR hS hCd hSC hP' hQ' hPQ hPt hG
  unfold tDecideSN at h
  obtain ⟨⟨β', η', ks⟩, hks, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u', hu', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rw [usOfN_val ks x ρ S C P Q hPQ S' C' (hSC' ks hks) e u' hu']
  exact key

end Spec

end Uni
