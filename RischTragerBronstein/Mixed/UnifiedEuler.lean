import RischTragerBronstein.Mixed.UnifiedRoot2
import RischTragerBronstein.Mixed.UnifiedTrig
import RischTragerBronstein.Mixed.UnifiedRadNorm

/-!
# Euler's substitution `w = x + √(x² + c)`

`y = √(x² + c)`, `c ≠ 0`: `w = x + y` satisfies `x = (w² − c)/(2w)`, `y = (w² + c)/(2w)`, so
`ℚ(x, y) = ℚ(w)`, and for the derivation `D = (y/w) d/dx` we have `D w = 1`. An expression in
`x`, `y` and nodes over them (`√(x + √(x² + 1))`, `log(x + √(x²+1))/√(x²+1)`) is read in `w`
(`eSig`: `y` disappears, the other nodes are read structurally), times `dx/dw = y/w`, and
`uDecideS` decides it (`uDecideEuler_spec`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open Curves Curves.LT Curves.MT CPoly Curves.MT.Front GenAnti Biquad UE

/-- `(w² + k)/(2w)`. -/
def eulerQ (k : ℚ) : UE := .mul (.add (.mul .x .x) (.cst k)) (.inv (.mul (.cst 2) .x))

/-- **The reading in `w`**: `x ↦ (w² − c)/(2w)`, `y ↦ (w² + c)/(2w)`. -/
def eSig (a₀ : UE) (c : ℚ) : UE → Option UE
  | .x => some (eulerQ (-c))
  | .cst q => some (.cst q)
  | .add a b => (eSig a₀ c a).bind fun a' ↦ (eSig a₀ c b).map fun b' ↦ .add a' b'
  | .mul a b => (eSig a₀ c a).bind fun a' ↦ (eSig a₀ c b).map fun b' ↦ .mul a' b'
  | .neg a => (eSig a₀ c a).map .neg
  | .inv a => (eSig a₀ c a).map .inv
  | .root n a => if UE.root n a = .root 2 a₀ then some (eulerQ c) else (eSig a₀ c a).map (.root n)
  | .exp a => (eSig a₀ c a).map .exp
  | .log a => (eSig a₀ c a).map .log
  | .atan a => (eSig a₀ c a).map .atan

/-- The nodes of the image are images of nodes other than `y`. -/
lemma eSig_nodes (a₀ : UE) (c : ℚ) : ∀ (m m' : UE), eSig a₀ c m = some m' →
    ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, n ≠ .root 2 a₀ ∧ eSig a₀ c n = some n'
  | .x, m', h, n', hn => by
    obtain rfl := Option.some.inj h
    simp [eulerQ, UE.nodes] at hn
  | .cst q, m', h, n', hn => by
    obtain rfl := Option.some.inj h
    simp [UE.nodes] at hn
  | .add a b, m', h, n', hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := eSig_nodes a₀ c a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := eSig_nodes a₀ c b b' hb n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .mul a b, m', h, n', hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := eSig_nodes a₀ c a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := eSig_nodes a₀ c b b' hb n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .neg a, m', h, n', hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact eSig_nodes a₀ c a a' ha n' hn
  | .inv a, m', h, n', hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact eSig_nodes a₀ c a a' ha n' hn
  | .root k a, m', h, n', hn => by
    simp only [eSig] at h
    split_ifs at h with hy
    · obtain rfl := Option.some.inj h
      simp [eulerQ, UE.nodes] at hn
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := eSig_nodes a₀ c a a' ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.root k a, by simp [UE.nodes], hy, by simp [eSig, hy, ha]⟩
  | .exp a, m', h, n', hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := eSig_nodes a₀ c a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.exp a, by simp [UE.nodes], by simp, by simp [eSig, ha]⟩
  | .log a, m', h, n', hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := eSig_nodes a₀ c a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.log a, by simp [UE.nodes], by simp, by simp [eSig, ha]⟩
  | .atan a, m', h, n', hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := eSig_nodes a₀ c a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨.atan a, by simp [UE.nodes], by simp, by simp [eSig, ha]⟩

/-- Every node other than `y` has an image, a node of the image. -/
lemma eSig_nodes_fwd (a₀ : UE) (c : ℚ) (ha₀ : a₀.nodes = []) : ∀ (m m' : UE), eSig a₀ c m = some m' →
    ∀ n ∈ m.nodes, n ≠ .root 2 a₀ → ∃ n', eSig a₀ c n = some n' ∧ n' ∈ m'.nodes
  | .x, _, _, n, hn, _ => by simp [UE.nodes] at hn
  | .cst _, _, _, n, hn, _ => by simp [UE.nodes] at hn
  | .add a b, m', h, n, hn, hny => by
    simp only [eSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := eSig_nodes_fwd a₀ c ha₀ a a' ha n hn hny
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · obtain ⟨n', h1, h2⟩ := eSig_nodes_fwd a₀ c ha₀ b b' hb n hn hny
      exact ⟨n', h1, List.mem_append_right _ h2⟩
  | .mul a b, m', h, n, hn, hny => by
    simp only [eSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := eSig_nodes_fwd a₀ c ha₀ a a' ha n hn hny
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · obtain ⟨n', h1, h2⟩ := eSig_nodes_fwd a₀ c ha₀ b b' hb n hn hny
      exact ⟨n', h1, List.mem_append_right _ h2⟩
  | .neg a, m', h, n, hn, hny => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact eSig_nodes_fwd a₀ c ha₀ a a' ha n hn hny
  | .inv a, m', h, n, hn, hny => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact eSig_nodes_fwd a₀ c ha₀ a a' ha n hn hny
  | .root k a, m', h, n, hn, hny => by
    simp only [eSig] at h
    split_ifs at h with hy
    · -- `y` itself: its argument has no node other than ... (`x² + c` is a polynomial)
      obtain rfl := Option.some.inj h
      rcases List.mem_append.mp hn with hn | hn
      · injection hy with h1 h2
        rw [h2, ha₀] at hn
        cases hn
      · exact absurd (List.mem_singleton.mp hn ▸ hy) hny
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n', h1, h2⟩ := eSig_nodes_fwd a₀ c ha₀ a a' ha n hn hny
        exact ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨UE.root k a', by simp [eSig, hy, ha], by simp [UE.nodes]⟩
  | .exp a, m', h, n, hn, hny => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := eSig_nodes_fwd a₀ c ha₀ a a' ha n hn hny
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.exp a', by simp [eSig, ha], by simp [UE.nodes]⟩
  | .log a, m', h, n, hn, hny => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := eSig_nodes_fwd a₀ c ha₀ a a' ha n hn hny
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.log a', by simp [eSig, ha], by simp [UE.nodes]⟩
  | .atan a, m', h, n, hn, hny => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n', h1, h2⟩ := eSig_nodes_fwd a₀ c ha₀ a a' ha n hn hny
      exact ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨UE.atan a', by simp [eSig, ha], by simp [UE.nodes]⟩

lemma eSig_root {a₀ : UE} {c : ℚ} {m : UE} {k : ℕ} {a' : UE} (h : eSig a₀ c m = some (UE.root k a'))
    (hm : m ≠ .root 2 a₀) : ∃ a, m = UE.root k a ∧ eSig a₀ c a = some a' := by
  cases m with
  | root n a =>
    simp only [eSig, if_neg hm] at h
    obtain ⟨a₁, ha₁, h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1 h2
    subst h1 h2
    exact ⟨_, rfl, ha₁⟩
  | add a b =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | neg a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | inv a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | exp a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | log a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | atan a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | x => simp [eSig, eulerQ] at h
  | cst q => simp [eSig] at h

lemma eSig_exp {a₀ : UE} {c : ℚ} {m : UE} {a' : UE} (h : eSig a₀ c m = some (UE.exp a'))
    (hm : m ≠ .root 2 a₀) : ∃ a, m = UE.exp a ∧ eSig a₀ c a = some a' := by
  cases m with
  | exp a =>
    simp only [eSig] at h
    obtain ⟨a₁, ha₁, h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1
    subst h1
    exact ⟨_, rfl, ha₁⟩
  | add a b =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | neg a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | inv a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | root n a =>
    simp only [eSig] at h
    split_ifs at h with hy
    · simp [eulerQ] at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
  | log a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | atan a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | x => simp [eSig, eulerQ] at h
  | cst q => simp [eSig] at h

lemma eSig_log {a₀ : UE} {c : ℚ} {m : UE} {a' : UE} (h : eSig a₀ c m = some (UE.log a'))
    (hm : m ≠ .root 2 a₀) : ∃ a, m = UE.log a ∧ eSig a₀ c a = some a' := by
  cases m with
  | log a =>
    simp only [eSig] at h
    obtain ⟨a₁, ha₁, h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1
    subst h1
    exact ⟨_, rfl, ha₁⟩
  | add a b =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | neg a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | inv a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | root n a =>
    simp only [eSig] at h
    split_ifs at h with hy
    · simp [eulerQ] at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
  | exp a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | atan a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | x => simp [eSig, eulerQ] at h
  | cst q => simp [eSig] at h

lemma eSig_atan {a₀ : UE} {c : ℚ} {m : UE} {a' : UE} (h : eSig a₀ c m = some (UE.atan a'))
    (hm : m ≠ .root 2 a₀) : ∃ a, m = UE.atan a ∧ eSig a₀ c a = some a' := by
  cases m with
  | atan a =>
    simp only [eSig] at h
    obtain ⟨a₁, ha₁, h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1
    subst h1
    exact ⟨_, rfl, ha₁⟩
  | add a b =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | neg a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | inv a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | root n a =>
    simp only [eSig] at h
    split_ifs at h with hy
    · simp [eulerQ] at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
  | exp a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | log a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | x => simp [eSig, eulerQ] at h
  | cst q => simp [eSig] at h

lemma eSig_cst {a₀ : UE} {c : ℚ} {m : UE} {q : ℚ} (h : eSig a₀ c m = some (.cst q)) :
    m = .cst q := by
  cases m with
  | cst q' =>
    simp only [eSig, Option.some.injEq, UE.cst.injEq] at h
    rw [h]
  | add a b =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | neg a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | inv a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | root n a =>
    simp only [eSig] at h
    split_ifs at h with hy
    · simp [eulerQ] at h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
  | exp a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | log a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | atan a =>
    simp only [eSig] at h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | x => simp [eSig, eulerQ] at h

section Val

variable {E : Type*} [Field E] [CharZero E] (x w : E) (ρ ρ' : UE → E) (a₀ : UE) (c : ℚ)

lemma eSig_val (hx : (w * w + ((-c : ℚ) : E)) * (2 * w)⁻¹ = x)
    (hy : (w * w + (c : E)) * (2 * w)⁻¹ = ρ (.root 2 a₀)) :
    ∀ (m m' : UE), eSig a₀ c m = some m' →
      (∀ n ∈ m.nodes, n ≠ .root 2 a₀ → ∀ n', eSig a₀ c n = some n' → ρ' n' = ρ n) →
      UE.val w ρ' m' = UE.val x ρ m
  | .x, m', h, _ => by
    obtain rfl := Option.some.inj h
    simp only [eulerQ, UE.val]
    push_cast at hx ⊢
    exact hx
  | .cst q, m', h, _ => by obtain rfl := Option.some.inj h; rfl
  | .add a b, m', h, hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val,
      eSig_val hx hy a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      eSig_val hx hy b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a b, m', h, hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val,
      eSig_val hx hy a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      eSig_val hx hy b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .neg a, m', h, hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, eSig_val hx hy a a' ha hn]
  | .inv a, m', h, hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, eSig_val hx hy a a' ha hn]
  | .root k a, m', h, hn => by
    simp only [eSig] at h
    split_ifs at h with hk
    · obtain rfl := Option.some.inj h
      simp only [eulerQ, UE.val]
      rw [hk]
      push_cast at hy ⊢
      exact hy
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hn _ (by simp [UE.nodes]) hk _ (by simp [eSig, hk, ha])
  | .exp a, m', h, hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [UE.nodes]) (by simp) _ (by simp [eSig, ha])
  | .log a, m', h, hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [UE.nodes]) (by simp) _ (by simp [eSig, ha])
  | .atan a, m', h, hn => by
    simp only [eSig] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (by simp [UE.nodes]) (by simp) _ (by simp [eSig, ha])

end Val

/-- `dx/dw = y/w = (w² + c)/(2w²)`. -/
def dxdw (c : ℚ) : UE := .mul (eulerQ c) (.inv .x)

/-- The values of the nodes of the image. -/
noncomputable def eulerRho {E : Type*} [Field E] (a₀ : UE) (c : ℚ) (e : UE) (ρ : UE → E)
    (n' : UE) : E :=
  match e.nodes.find? (fun n ↦ decide (n ≠ .root 2 a₀) && decide (eSig a₀ c n = some n')) with
  | some n => ρ n
  | none => 0

/-- **The decision after Euler's substitution** for `y = √a₀`, `a₀ = x² + c`. -/
def uDecideEuler (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (c : ℚ)
    (a₀ e : UE) : Option Bool :=
  (polyOf a₀).bind fun p ↦
    (eSig a₀ c e).bind fun e' ↦
      if decide (CPoly.trim p = [c, 0, 1]) && decide (c ≠ 0) &&
          decide (UE.root 2 a₀ ∈ e.nodes) &&
          e.nodes.all (fun n ↦ e.nodes.all fun m ↦
            decide (n ≠ .root 2 a₀) → decide (m ≠ .root 2 a₀) →
              decide (eSig a₀ c n = eSig a₀ c m) → decide (n = m)) then
        uDecideX search cert (.mul (dxdw c) e')
      else none

universe u

variable {Kc E : Type u} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- the reading, the rescaled derivation
/-- **`uDecideEuler` is correct**, for every search. -/
theorem uDecideEuler_spec (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (c : ℚ)
    (a₀ e : UE) (ans : Bool) (h : uDecideEuler search cert c a₀ e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x : E) (ρ : UE → E) (hx : x′ = 1) (hR : Realizes x ρ e) (hG : Gen Kc x ρ e) :
    ans = true ↔ HasElementaryIntegral (UE.val x ρ e) := by
  classical
  unfold uDecideEuler at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨hp2, hc0⟩, hym⟩, hinj⟩ := hchk
  have ha₀ : a₀.nodes = [] := polyOf_nodes a₀ p hp
  -- `y² = x² + c`
  obtain ⟨y, hyd⟩ : ∃ y : E, y = ρ (.root 2 a₀) := ⟨_, rfl⟩
  have hy2 : y ^ 2 = x ^ 2 + (c : E) := by
    have h1 := hR.1 2 a₀ hym
    rw [polyOf_val x ρ a₀ p hp] at h1
    have h2 : P x p = P x (CPoly.trim p) := by unfold P; rw [toPoly_trim]
    rw [h2, hp2] at h1
    rw [hyd, h1]
    simp [P, CPoly.toPoly]
    ring
  have hcE : (c : E) ≠ 0 := by exact_mod_cast hc0
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy2
    have h3 : x ^ 2 = -(c : E) := by linear_combination -hy2
    have h4 : (x ^ 2)′ = 0 := by
      rw [h3, map_neg]
      simp [Differential.deriv_ratCast_L]
    rw [Derivation.leibniz_pow, hx] at h4
    simp only [nsmul_eq_mul, smul_eq_mul, mul_one] at h4
    have hx0 : x = 0 := by
      have : (2 : E) * x = 0 := by simpa using h4
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    rw [hx0] at h3
    exact hcE (by linear_combination h3)
  obtain ⟨w, hw⟩ : ∃ w : E, w = x + y := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    intro h0
    have : y = -x := by linear_combination h0 - hw
    rw [this] at hy2
    exact hcE (by linear_combination -hy2)
  have hwx : w * w + ((-c : ℚ) : E) = 2 * x * w := by
    rw [hw]
    push_cast
    linear_combination hy2
  have hwy : w * w + (c : E) = 2 * y * w := by
    rw [hw]
    linear_combination -hy2
  have hxw : (w * w + ((-c : ℚ) : E)) * (2 * w)⁻¹ = x := by
    rw [hwx]
    field_simp
  have hyw : (w * w + (c : E)) * (2 * w)⁻¹ = ρ (.root 2 a₀) := by
    rw [hwy, ← hyd]
    field_simp
  -- `y′ = x/y`, `w′ = w/y`
  have hy' : y′ = x / y := by
    have h1 : (y ^ 2)′ = (x ^ 2 + (c : E))′ := by rw [hy2]
    rw [Derivation.leibniz_pow, map_add, Derivation.leibniz_pow, hx,
      Differential.deriv_ratCast_L] at h1
    simp only [nsmul_eq_mul, smul_eq_mul, mul_one, add_zero] at h1
    field_simp
    linear_combination h1 / 2
  have hw' : w′ = w / y := by
    rw [hw, map_add, hx, hy']
    field_simp
    ring
  -- the rescaled derivation `D = (y/w) d/dx`
  obtain ⟨k, hk⟩ : ∃ k : E, k = y / w := ⟨_, rfl⟩
  have hk0 : k ≠ 0 := by rw [hk]; exact div_ne_zero hy0 hw0
  have hd : ∀ z : E, (rescale dE k).deriv z = k * z′ := fun z ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE k) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE k) (fun a ↦ by
      change k * dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′)
      rw [show dE.deriv (algebraMap Kc E a) = algebraMap Kc E (a′) from deriv_algebraMap a,
        hC a, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE k).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ by
      rw [hd] at hz
      exact hconst z ((mul_eq_zero.mp hz).resolve_left hk0)
  have hDw : (rescale dE k).deriv w = 1 := by
    rw [hd, hw', hk]
    field_simp
  -- the values of the nodes of the image
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = eulerRho a₀ c e ρ := ⟨_, rfl⟩
  have hρ'n : ∀ n ∈ e.nodes, n ≠ .root 2 a₀ → ∀ n', eSig a₀ c n = some n' → ρ' n' = ρ n := by
    intro n hn hny n' hsn
    rw [hρ', eulerRho]
    have hfind : (e.nodes.find? fun m ↦ decide (m ≠ .root 2 a₀) &&
        decide (eSig a₀ c m = some n')).isSome := by
      rw [List.find?_isSome]
      exact ⟨n, hn, by simp [hny, hsn]⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
    rw [hm]
    have hmm := List.mem_of_find?_eq_some hm
    have hsm := List.find?_some hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
    have := hinj m hmm n hn hsm.1 hny (by rw [hsm.2, hsn])
    rw [this]
  have hvsub : ∀ m : UE, (∀ s ∈ m.nodes, s ∈ e.nodes) → ∀ m', eSig a₀ c m = some m' →
      UE.val w ρ' m' = UE.val x ρ m := fun m hm m' hs ↦
    eSig_val x w ρ ρ' a₀ c hxw hyw m m' hs fun n hn hny n' hsn ↦
      hρ'n n (hm n hn) hny n' hsn
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) → f a ∈ e.nodes →
      ∀ s ∈ a.nodes, s ∈ e.nodes := fun f a hf hn s hs ↦ nodes_sub e _ hn s (hf s hs)
  obtain ⟨e'', he''⟩ : ∃ e'' : UE, e'' = .mul (dxdw c) e' := ⟨_, rfl⟩
  rw [← he''] at h
  have hn'' : ∀ n' ∈ e''.nodes, ∃ n ∈ e.nodes, n ≠ .root 2 a₀ ∧ eSig a₀ c n = some n' := by
    intro n' hn'
    rw [he''] at hn'
    simp only [UE.nodes, dxdw, eulerQ, List.nil_append, List.append_nil] at hn'
    exact eSig_nodes a₀ c e e' he' n' hn'
  have hval : UE.val w ρ' e'' = k * UE.val x ρ e := by
    rw [he'']
    show UE.val w ρ' (dxdw c) * UE.val w ρ' e' = _
    rw [hvsub e (fun _ hs ↦ hs) e' he']
    congr 1
    show UE.val w ρ' (eulerQ c) * w⁻¹ = k
    rw [show UE.val w ρ' (eulerQ c) = (w * w + (c : E)) * (2 * w)⁻¹ by
      simp only [eulerQ, UE.val]; push_cast; ring, hyw, ← hyd, hk]
    ring
  have hR' : @UE.Realizes E _ _ (rescale dE k) w ρ' e'' := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun j a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hn, hny, hsn⟩ := hn'' _ hn
      obtain ⟨a, rfl, ha₁⟩ := eSig_root hsn hny
      rw [hρ'n _ hn hny _ hsn, hvsub a (harg (UE.root j) a
        (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₁]
      exact hRr j a hn
    · obtain ⟨n, hn, hny, hsn⟩ := hn'' _ hn
      obtain ⟨a, rfl, ha₁⟩ := eSig_exp hsn hny
      have hv := hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₁
      rw [hρ'n _ hn hny _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hny, hsn⟩ := hn'' _ hn
      obtain ⟨a, rfl, ha₁⟩ := eSig_log hsn hny
      have hv := hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₁
      rw [hρ'n _ hn hny _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRl a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hny, hsn⟩ := hn'' _ hn
      obtain ⟨a, rfl, ha₁⟩ := eSig_atan hsn hny
      have hv := hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₁
      rw [hρ'n _ hn hny _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRa a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hny, hsn⟩ := hn'' _ hn
      obtain ⟨a, rfl, ha₁⟩ := eSig_log hsn hny
      obtain rfl := eSig_cst ha₁
      rw [hρ'n _ hn hny _ hsn]
      exact hRt q hn hq P hP
  have hG' : UE.Gen Kc w ρ' e'' := by
    intro z
    refine (adjoin_le_iff.mpr ?_) (hG z)
    have hwM : w ∈ adjoin Kc (insert w (ρ' '' {s | s ∈ e''.nodes})) :=
      subset_adjoin Kc _ (Or.inl rfl)
    have hcM : ∀ q : ℚ, (q : E) ∈ adjoin Kc (insert w (ρ' '' {s | s ∈ e''.nodes})) := fun q ↦ by
      rw [← map_ratCast (algebraMap Kc E) q]
      exact IntermediateField.algebraMap_mem _ _
    have hqM : ∀ k' : ℚ, (w * w + (k' : E)) * (2 * w)⁻¹ ∈
        adjoin Kc (insert w (ρ' '' {s | s ∈ e''.nodes})) := fun k' ↦
      mul_mem (add_mem (mul_mem hwM hwM) (hcM k'))
        (inv_mem (mul_mem (by simpa using hcM 2) hwM))
    rintro v (rfl | ⟨n, hn, rfl⟩)
    · rw [← hxw]
      exact hqM (-c)
    · by_cases hny : n = .root 2 a₀
      · rw [hny, ← hyw]
        exact hqM c
      · obtain ⟨n', hsn, hn'⟩ := eSig_nodes_fwd a₀ c ha₀ e e' he' n hn hny
        have hn3 : n' ∈ e''.nodes := by
          rw [he'']
          simp only [UE.nodes, dxdw, eulerQ, List.nil_append]
          exact hn'
        rw [← hρ'n n hn hny n' hsn]
        exact subset_adjoin Kc _ (Or.inr ⟨n', hn3, rfl⟩)
  have key := @uDecideX_spec Kc E _ _ _ _ (rescale dE k) hDA _ _ search cert e'' ans h hC
    hconst' w ρ' hDw hR' hG'
  rw [hval] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE k _ hk0)

end Uni
