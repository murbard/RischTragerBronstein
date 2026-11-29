import RischTragerBronstein.Mixed.UnifiedTrigRt
import RischTragerBronstein.Mixed.UnifiedExpPoly

/-!
# Sines and cosines with a root of `x` and other nodes: the variable `w = x^(1/k)`

`exp(√x) sin(√x)`, `log(x) cos(√x)`: an expression in `x`, `root(x, k)`, other nodes and the
sine and cosine of an argument `b`. With `w = root(x, k)` as the variable (`x = wᵏ`) the
expression is read in `w` (`rtSigN`: `x ↦ wᵏ`, `root(x, k) ↦ w`, the other nodes are carried
along, `exp(root(x, 2)) ↦ exp(w)`), the values of the new nodes being those of the original
nodes (an injectivity check on the nodes makes this well defined). The field and `S`, `C` are
the same, the derivation is `k w^{k−1} d/dx`; a decision of `k w^{k−1}` times the reading in the
shape of `tDecide_spec` is the decision for the expression (`tDecideRtG_spec`). With
`tDecide`, then `tDecideEP`: `tDecideRtN`, `tDecideRtN_spec`.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- `x ↦ wᵏ`, `root(x, k) ↦ w`, the other nodes carried along. -/
def rtSigN (k : ℕ) : UE → Option UE
  | .x => some (pw .x k)
  | .cst q => some (.cst q)
  | .add a b => (rtSigN k a).bind fun a' ↦ (rtSigN k b).map fun b' ↦ .add a' b'
  | .mul a b => (rtSigN k a).bind fun a' ↦ (rtSigN k b).map fun b' ↦ .mul a' b'
  | .neg a => (rtSigN k a).map .neg
  | .inv a => (rtSigN k a).map .inv
  | .root j a => if j = k ∧ a = .x then some .x else (rtSigN k a).map (.root j)
  | .exp a => (rtSigN k a).map .exp
  | .log a => (rtSigN k a).map .log
  | .atan a => (rtSigN k a).map .atan

/-- The same on an expression with sines and cosines. -/
def rtSigTN (k : ℕ) : UT → Option UT
  | .u e => (rtSigN k e).map .u
  | .add a b => (rtSigTN k a).bind fun a' ↦ (rtSigTN k b).map fun b' ↦ .add a' b'
  | .mul a b => (rtSigTN k a).bind fun a' ↦ (rtSigTN k b).map fun b' ↦ .mul a' b'
  | .neg a => (rtSigTN k a).map .neg
  | .inv a => (rtSigTN k a).map .inv
  | .sinK j => some (.sinK j)
  | .cosK j => some (.cosK j)

lemma pw_x_nodes : ∀ j : ℕ, (pw UE.x j).nodes = []
  | 0 => rfl
  | j + 1 => by simp [pw, UE.nodes, pw_x_nodes j]

lemma rtSigN_root_some {k j : ℕ} {a a' : UE} (hj : ¬(j = k ∧ a = .x))
    (ha : rtSigN k a = some a') : rtSigN k (.root j a) = some (.root j a') := by
  unfold rtSigN
  split_ifs
  simp [ha]

/-- The nodes of the image are images of nodes other than `root(x, k)`. -/
lemma rtSigN_nodes (k : ℕ) : ∀ (m m' : UE), rtSigN k m = some m' →
    ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, n ≠ .root k .x ∧ rtSigN k n = some n'
  | .x, m', h, n', hn => by
    obtain rfl := Option.some.inj h
    rw [pw_x_nodes] at hn
    cases hn
  | .cst q, m', h, n', hn => by
    obtain rfl := Option.some.inj h
    cases hn
  | .add a b, m', h, n', hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := rtSigN_nodes k a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := rtSigN_nodes k b b' hb n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .mul a b, m', h, n', hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := rtSigN_nodes k a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := rtSigN_nodes k b b' hb n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .neg a, m', h, n', hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigN_nodes k a a' ha n' hn
  | .inv a, m', h, n', hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigN_nodes k a a' ha n' hn
  | .root j a, m', h, n', hn => by
    simp only [rtSigN] at h
    split_ifs at h with hj
    · obtain rfl := Option.some.inj h
      cases hn
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := rtSigN_nodes k a a' ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl),
          fun h0 ↦ hj (UE.root.inj h0), rtSigN_root_some hj ha⟩
  | .exp a, m', h, n', hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := rtSigN_nodes k a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp,
        by simp [rtSigN, ha]⟩
  | .log a, m', h, n', hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := rtSigN_nodes k a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp,
        by simp [rtSigN, ha]⟩
  | .atan a, m', h, n', hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := rtSigN_nodes k a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp,
        by simp [rtSigN, ha]⟩

/-- The nodes other than `root(x, k)` have images among the nodes of the image. -/
lemma rtSigN_nodes_fwd (k : ℕ) : ∀ (m m' : UE), rtSigN k m = some m' →
    ∀ n ∈ m.nodes, n = .root k .x ∨ ∃ n', rtSigN k n = some n' ∧ n' ∈ m'.nodes
  | .x, _, _, n, hn => by cases hn
  | .cst q, _, _, n, hn => by cases hn
  | .add a b, m', h, n, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · exact (rtSigN_nodes_fwd k a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_left _ h2⟩
    · exact (rtSigN_nodes_fwd k b b' hb n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_right _ h2⟩
  | .mul a b, m', h, n, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · exact (rtSigN_nodes_fwd k a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_left _ h2⟩
    · exact (rtSigN_nodes_fwd k b b' hb n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_right _ h2⟩
  | .neg a, m', h, n, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigN_nodes_fwd k a a' ha n hn
  | .inv a, m', h, n, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigN_nodes_fwd k a a' ha n hn
  | .root j a, m', h, n, hn => by
    simp only [rtSigN] at h
    split_ifs at h with hj
    · obtain ⟨rfl, rfl⟩ := hj
      left
      simpa [UE.nodes] using hn
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_append.mp hn with hn | hn
      · exact (rtSigN_nodes_fwd k a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
          ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact Or.inr ⟨_, rtSigN_root_some hj ha,
          List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  | .exp a, m', h, n, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · exact (rtSigN_nodes_fwd k a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact Or.inr ⟨_, by simp [rtSigN, ha], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  | .log a, m', h, n, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · exact (rtSigN_nodes_fwd k a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact Or.inr ⟨_, by simp [rtSigN, ha], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  | .atan a, m', h, n, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · exact (rtSigN_nodes_fwd k a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact Or.inr ⟨_, by simp [rtSigN, ha], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩

/-! The shape of a preimage. -/

lemma rtSigN_pw_ne {k : ℕ} {m' : UE} (hk : 0 < k) (h : pw UE.x k = m') :
    (∀ j a, m' ≠ .root j a) ∧ (∀ a, m' ≠ .exp a) ∧ (∀ a, m' ≠ .log a) ∧ (∀ a, m' ≠ .atan a) ∧
      (∀ q, m' ≠ .cst q) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  subst h
  simp [pw]

lemma rtSigN_root {k j : ℕ} (hk : 0 < k) {m a' : UE} (h : rtSigN k m = some (.root j a')) :
    ∃ a, m = .root j a ∧ rtSigN k a = some a' ∧ ¬(j = k ∧ a = .x) := by
  cases m with
  | x => exact absurd rfl ((rtSigN_pw_ne hk (Option.some.inj h)).1 j a')
  | root i a =>
    simp only [rtSigN] at h
    split_ifs at h with hi
    · cases h
    · obtain ⟨a'', ha, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := UE.root.inj h
      exact ⟨a, rfl, ha, hi⟩
  | add a b =>
    simp only [rtSigN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [rtSigN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | _ => simp [rtSigN] at h

lemma rtSigN_exp {k : ℕ} (hk : 0 < k) {m a' : UE} (h : rtSigN k m = some (.exp a')) :
    ∃ a, m = .exp a ∧ rtSigN k a = some a' := by
  cases m with
  | x => exact absurd rfl ((rtSigN_pw_ne hk (Option.some.inj h)).2.1 a')
  | root i a =>
    simp only [rtSigN] at h
    split_ifs at h <;> simp at h
  | exp a =>
    simp only [rtSigN] at h
    obtain ⟨a'', ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := UE.exp.inj h
    exact ⟨a, rfl, ha⟩
  | add a b =>
    simp only [rtSigN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [rtSigN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | _ => simp [rtSigN] at h

lemma rtSigN_log {k : ℕ} (hk : 0 < k) {m a' : UE} (h : rtSigN k m = some (.log a')) :
    ∃ a, m = .log a ∧ rtSigN k a = some a' := by
  cases m with
  | x => exact absurd rfl ((rtSigN_pw_ne hk (Option.some.inj h)).2.2.1 a')
  | root i a =>
    simp only [rtSigN] at h
    split_ifs at h <;> simp at h
  | log a =>
    simp only [rtSigN] at h
    obtain ⟨a'', ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := UE.log.inj h
    exact ⟨a, rfl, ha⟩
  | add a b =>
    simp only [rtSigN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [rtSigN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | _ => simp [rtSigN] at h

lemma rtSigN_atan {k : ℕ} (hk : 0 < k) {m a' : UE} (h : rtSigN k m = some (.atan a')) :
    ∃ a, m = .atan a ∧ rtSigN k a = some a' := by
  cases m with
  | x => exact absurd rfl ((rtSigN_pw_ne hk (Option.some.inj h)).2.2.2.1 a')
  | root i a =>
    simp only [rtSigN] at h
    split_ifs at h <;> simp at h
  | atan a =>
    simp only [rtSigN] at h
    obtain ⟨a'', ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := UE.atan.inj h
    exact ⟨a, rfl, ha⟩
  | add a b =>
    simp only [rtSigN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [rtSigN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | _ => simp [rtSigN] at h

lemma rtSigN_cst {k : ℕ} (hk : 0 < k) {m : UE} {q : ℚ} (h : rtSigN k m = some (.cst q)) :
    m = .cst q := by
  cases m with
  | x => exact absurd rfl ((rtSigN_pw_ne hk (Option.some.inj h)).2.2.2.2 q)
  | cst r =>
    obtain rfl := UE.cst.inj (Option.some.inj h)
    rfl
  | root i a =>
    simp only [rtSigN] at h
    split_ifs at h <;> simp at h
  | add a b =>
    simp only [rtSigN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [rtSigN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | _ => simp [rtSigN] at h

/-- The parts without sine and cosine are read by `rtSigN`. -/
lemma rtSigTN_core (k : ℕ) : ∀ (e e' : UT), rtSigTN k e = some e' →
    rtSigN k e.core = some e'.core
  | .u m, e', h => by
    simp only [rtSigTN] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hm
  | .add a b, e', h => by
    simp only [rtSigTN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UT.core, rtSigN, rtSigTN_core k a a' ha, rtSigTN_core k b b' hb]
  | .mul a b, e', h => by
    simp only [rtSigTN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UT.core, rtSigN, rtSigTN_core k a a' ha, rtSigTN_core k b b' hb]
  | .neg a, e', h => by
    simp only [rtSigTN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigTN_core k a a' ha
  | .inv a, e', h => by
    simp only [rtSigTN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigTN_core k a a' ha
  | .sinK j, e', h => by
    obtain rfl := Option.some.inj h
    rfl
  | .cosK j, e', h => by
    obtain rfl := Option.some.inj h
    rfl

section Val

variable {E : Type*} [Field E] (k : ℕ) (x w : E) (ρ ρ' : UE → E)

lemma rtSigN_val (hw : w ^ k = x) (hρ : ρ (.root k .x) = w) :
    ∀ (m m' : UE), rtSigN k m = some m' →
      (∀ n ∈ m.nodes, n ≠ .root k .x → ∀ n', rtSigN k n = some n' → ρ' n' = ρ n) →
      UE.val w ρ' m' = UE.val x ρ m
  | .x, m', h, _ => by
    obtain rfl := Option.some.inj h
    rw [val_pw]
    exact hw
  | .cst q, m', h, _ => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, m', h, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val,
      rtSigN_val hw hρ a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigN_val hw hρ b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a b, m', h, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val,
      rtSigN_val hw hρ a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigN_val hw hρ b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .neg a, m', h, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSigN_val hw hρ a a' ha hn]
  | .inv a, m', h, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSigN_val hw hρ a a' ha hn]
  | .root j a, m', h, hn => by
    simp only [rtSigN] at h
    split_ifs at h with hj
    · obtain rfl := Option.some.inj h
      obtain ⟨rfl, rfl⟩ := hj
      exact hρ.symm
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        (fun h0 ↦ hj (UE.root.inj h0)) _ (rtSigN_root_some hj ha)
  | .exp a, m', h, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp) _
      (by simp [rtSigN, ha])
  | .log a, m', h, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp) _
      (by simp [rtSigN, ha])
  | .atan a, m', h, hn => by
    simp only [rtSigN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp) _
      (by simp [rtSigN, ha])

lemma rtSigTN_val (S C : E) (hw : w ^ k = x) (hρ : ρ (.root k .x) = w) :
    ∀ (e e' : UT), rtSigTN k e = some e' →
      (∀ n ∈ e.core.nodes, n ≠ .root k .x → ∀ n', rtSigN k n = some n' → ρ' n' = ρ n) →
      e'.val w ρ' S C = e.val x ρ S C
  | .u m, e', h, hn => by
    simp only [rtSigTN] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigN_val k x w ρ ρ' hw hρ m m' hm hn
  | .add a b, e', h, hn => by
    simp only [rtSigTN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val,
      rtSigTN_val S C hw hρ a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigTN_val S C hw hρ b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a b, e', h, hn => by
    simp only [rtSigTN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val,
      rtSigTN_val S C hw hρ a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigTN_val S C hw hρ b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .neg a, e', h, hn => by
    simp only [rtSigTN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigTN_val S C hw hρ a a' ha hn]
  | .inv a, e', h, hn => by
    simp only [rtSigTN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigTN_val S C hw hρ a a' ha hn]
  | .sinK j, e', h, _ => by
    obtain rfl := Option.some.inj h
    rfl
  | .cosK j, e', h, _ => by
    obtain rfl := Option.some.inj h
    rfl

end Val

/-- The values of the new nodes: those of their (unique) preimage among the nodes `ns`. -/
noncomputable def rtRho {E : Type*} [Field E] (k : ℕ) (ns : List UE) (ρ : UE → E) (n' : UE) :
    E :=
  match ns.find? (fun n ↦ decide (n ≠ .root k .x ∧ rtSigN k n = some n')) with
  | some n => ρ n
  | none => 0

lemma rtRho_spec {E : Type*} [Field E] (k : ℕ) (ns : List UE) (ρ : UE → E)
    (hinj : ∀ n ∈ ns, ∀ m ∈ ns, n ≠ .root k .x → m ≠ .root k .x →
      rtSigN k n = rtSigN k m → n = m) :
    ∀ n ∈ ns, n ≠ .root k .x → ∀ n', rtSigN k n = some n' → rtRho k ns ρ n' = ρ n := by
  intro n hn hnr n' hsn
  unfold rtRho
  have hfind : (ns.find? fun m ↦ decide (m ≠ .root k .x ∧ rtSigN k m = some n')).isSome := by
    rw [List.find?_isSome]
    exact ⟨n, hn, by simp [hnr, hsn]⟩
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
  rw [hm]
  have hmm := List.mem_of_find?_eq_some hm
  have hsm := List.find?_some hm
  simp only [decide_eq_true_eq] at hsm
  rw [hinj m hmm n hn hsm.1 hnr (by rw [hsm.2, hsn])]

/-- The checks of the reading: `0 < k`, `root(x, k)` is a node, the reading is injective on the
other nodes. -/
def rtOK (k : ℕ) (ns : List UE) : Bool :=
  decide (0 < k) && decide (UE.root k .x ∈ ns) &&
    ns.all fun n ↦ ns.all fun m ↦
      decide (n ≠ .root k .x → m ≠ .root k .x → rtSigN k n = rtSigN k m → n = m)

/-- The factor `dx/dw = k w^{k−1}`. -/
def rtFac (k : ℕ) : UE := .mul (.cst k) (pw .x (k - 1))

/-- **The decision with `w = root(x, k)` as the variable**, other nodes carried along, by a
decision function `D` of expressions with sines and cosines. -/
def tDecideRtG (D : UE → UT → Option Bool) (k : ℕ) (b : UE) (e : UT) : Option Bool :=
  (rtSigN k b).bind fun b' ↦
    (rtSigTN k e).bind fun e' ↦
      if rtOK k (e.shadow b).nodes then D b' (UT.mul (.u (rtFac k)) e') else none

/-- `tDecide`, then `tDecideEP`. -/
def tDecideTE (b : UE) (e : UT) : Option Bool := (tDecide b e).orElse fun _ ↦ tDecideEP b e

/-- `tDecideRtG` with `tDecide`, then `tDecideEP`. -/
def tDecideRtN (k : ℕ) (b : UE) (e : UT) : Option Bool := tDecideRtG tDecideTE k b e

set_option maxHeartbeats 3200000 in
-- the same field, the derivation rescaled
/-- **`tDecideRtG` is correct** for a decision function `D` correct in the shape of
`tDecide_spec`. -/
theorem tDecideRtG_spec (D : UE → UT → Option Bool)
    (hD : ∀ (b₀ : UE) (e₀ : UT) (ans : Bool), D b₀ e₀ = some ans →
      ∀ (K' F' : Type) [Field K'] [Field F'] [Algebra K' F'] [Differential K']
      [Differential F'] [DifferentialAlgebra K' F'] [CharZero K'] [CharZero F'],
      (∀ c : K', c′ = 0) →
      ∀ (x : F') (ρ : UE → F') (S C : F'), x′ = 1 → Realizes x ρ (e₀.shadow b₀) →
      S′ = (UE.val x ρ b₀)′ * C → C′ = -((UE.val x ρ b₀)′ * S) → S ^ 2 + C ^ 2 = 1 →
      (∀ z : F', z ∈ adjoin K' (({x, S, C} : Set F') ∪ ρ '' {s | s ∈ (e₀.shadow b₀).nodes})) →
      (ans = true ↔ HasElementaryIntegral (e₀.val x ρ S C)))
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (b : UE) (e : UT) (ans : Bool) (h : tDecideRtG D k b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  classical
  unfold tDecideRtG at h
  obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [rtOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hk, hroot⟩, hinj⟩ := hchk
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
  -- the values of the new nodes
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = rtRho k (e.shadow b).nodes ρ := ⟨_, rfl⟩
  have hρn : ∀ n ∈ (e.shadow b).nodes, n ≠ .root k .x → ∀ n', rtSigN k n = some n' →
      ρ' n' = ρ n := by
    rw [hρ']
    exact rtRho_spec k _ ρ hinj
  have hvsub : ∀ m : UE, (∀ s ∈ m.nodes, s ∈ (e.shadow b).nodes) → ∀ m',
      rtSigN k m = some m' → UE.val w ρ' m' = UE.val x ρ m := fun m hm m' hs ↦
    rtSigN_val k x w ρ ρ' hw hwd.symm m m' hs fun n hn ↦ hρn n (hm n hn)
  have hvb : UE.val w ρ' b' = UE.val x ρ b :=
    hvsub b (fun s hs ↦ List.mem_append_left _ hs) b' hb'
  have hve : e'.val w ρ' S C = e.val x ρ S C :=
    rtSigTN_val k x w ρ ρ' S C hw hwd.symm e e' he' fun n hn ↦
      hρn n (List.mem_append_right _ hn)
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) →
      f a ∈ (e.shadow b).nodes →
      ∀ s ∈ a.nodes, s ∈ (e.shadow b).nodes := fun f a hf hn s hs ↦
    nodes_sub _ _ hn s (hf s hs)
  -- the reading of the shadow
  have hsig : rtSigN k (e.shadow b) = some (e'.shadow b') := by
    simp [UT.shadow, rtSigN, hb', rtSigTN_core k e e' he']
  obtain ⟨e'', he''⟩ : ∃ e'' : UT, e'' = UT.mul (.u (rtFac k)) e' := ⟨_, rfl⟩
  rw [← he''] at h
  have hsh : (e''.shadow b').nodes = (e'.shadow b').nodes := by
    rw [he'']
    simp [UT.shadow, UT.core, UE.nodes, rtFac, pw_x_nodes]
  have hback : ∀ n' ∈ (e''.shadow b').nodes,
      ∃ n ∈ (e.shadow b).nodes, n ≠ .root k .x ∧ rtSigN k n = some n' :=
    fun n' hn' ↦ by
      rw [hsh] at hn'
      exact rtSigN_nodes k _ _ hsig n' hn'
  have hR' : @Realizes E _ _ (rescale dE c) w ρ' (e''.shadow b') := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun j a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀, -⟩ := rtSigN_root hk hsn
      rw [hρn _ hn hnr _ hsn, hvsub a (harg (UE.root j) a
        (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀]
      exact hRr j a hn
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_exp hk hsn
      have hv := hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_log hk hsn
      have hv := hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRl a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_atan hk hsn
      have hv := hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRa a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigN_log hk hsn
      obtain rfl := rtSigN_cst hk ha₀
      rw [hρn _ hn hnr _ hsn]
      exact hRt q hn hq P hP
  have key := @hD b' e'' ans h Kc E _ _ _ _ (rescale dE c) hDA _ _ hC w ρ' S C hw1 hR'
    (by
      change c * S′ = (rescale dE c).deriv (UE.val w ρ' b') * C
      rw [hvb, hd, hS]
      ring)
    (by
      change c * C′ = -((rescale dE c).deriv (UE.val w ρ' b') * S)
      rw [hvb, hd, hCd]
      ring)
    hSC
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      have hwM : w ∈ adjoin Kc (({w, S, C} : Set E) ∪ ρ' '' {s | s ∈ (e''.shadow b').nodes}) :=
        subset_adjoin Kc _ (Or.inl (by simp))
      rintro v (hv | ⟨n, hn, rfl⟩)
      · rcases hv with rfl | rfl | rfl
        · rw [← hw]
          exact pow_mem hwM k
        · exact subset_adjoin Kc _ (Or.inl (by simp))
        · exact subset_adjoin Kc _ (Or.inl (by simp))
      · by_cases hnr : n = .root k .x
        · rw [hnr, ← hwd]
          exact hwM
        · obtain ⟨n', hsn, hn'⟩ := (rtSigN_nodes_fwd k _ _ hsig n hn).resolve_left hnr
          rw [← hρn n hn hnr n' hsn]
          exact subset_adjoin Kc _ (Or.inr ⟨n', by rw [hsh]; exact hn', rfl⟩))
  have hval : e''.val w ρ' S C = c * e.val x ρ S C := by
    rw [he'']
    simp only [UT.val, UE.val, rtFac, val_pw, hve, hc]
    push_cast
    ring
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0

/-- `tDecideTE` is correct in the shape of `tDecide_spec`. -/
theorem tDecideTE_spec (b : UE) (e : UT) (ans : Bool) (h : tDecideTE b e = some ans)
    {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideTE at h
  rcases h1 : tDecide b e with _ | d
  · rw [h1] at h
    exact tDecideEP_spec b e ans h hC x ρ S C hx hR hS hCd hSC hG
  · rw [h1] at h
    obtain rfl := Option.some.inj h
    exact tDecide_spec b e _ h1 hC x ρ S C hx hR hS hCd hSC hG

/-- **`tDecideRtN` is correct**: in every differential field generated over its constants by
`x` (`x′ = 1`), `S`, `C` with `S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1` and the values of the
nodes. -/
theorem tDecideRtN_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (b : UE) (e : UT) (ans : Bool) (h : tDecideRtN k b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) :=
  tDecideRtG_spec tDecideTE
    (fun b₀ e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' x' ρ' S' C' hx' hR' hS' hC'' hSC' hG' ↦
      tDecideTE_spec b₀ e₀ ans h hC' x' ρ' S' C' hx' hR' hS' hC'' hSC' hG')
    k b e ans h hC x ρ S C hx hR hS hCd hSC hG

end Uni
