import RischTragerBronstein.Mixed.UnifiedTrigRtN
import RischTragerBronstein.Mixed.UnifiedTrigRtL
import RischTragerBronstein.Mixed.UnifiedRoot2

/-!
# Sines and cosines with a root of a linear polynomial and other nodes (a165)

`cos(√(2x + 3)) log x`, `exp(√(x + 1)) sin(√(x + 1))`: a161's survey cluster of trigonometric
functions of non-linear arguments beside other nodes, for the root of a linear polynomial.
`tDecideRtL` (the variable `w = root(α x + β, k)`) asks for no node but the root; `tDecideRtN`
carries the other nodes along but only for the radicand `x`. This file is `tDecideRtN` for the
radicand `r = α x + β` (`linOf r = some (β, α)`): `x ↦ (wᵏ − β)/α` (`xL`), `root(r, k) ↦ w`, the
other nodes carried along with their values (`rtSigLN`, `rtRhoL`, the injectivity check
`rtOKL`); the field and `S`, `C` are the same and the derivation is `(k/α) w^{k−1} d/dx`
(`tDecideRtLG_spec`). With `tDecide`, then `tDecideEP`: **`tDecideRtLN`**, **`tDecideRtLN_spec`**.
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

open UE

/-- `x = (wᵏ − β)/α` as an expression in `w`. -/
def xL (k : ℕ) (α β : ℚ) : UE := .mul (.add (pw .x k) (.cst (-β))) (.cst (1 / α))

lemma xL_nodes (k : ℕ) (α β : ℚ) : (xL k α β).nodes = [] := by
  simp [xL, UE.nodes, pw_x_nodes]

lemma linOf_nodes {r : UE} {β α : ℚ} (h : linOf r = some (β, α)) : r.nodes = [] := by
  unfold linOf at h
  rcases hp : polyOf r with _ | p
  · simp [hp] at h
  · exact polyOf_nodes r p hp

/-- `x ↦ wᵏ`, `root(x, k) ↦ w`, the other nodes carried along. -/
def rtSigLN (r : UE) (k : ℕ) (α β : ℚ) : UE → Option UE
  | .x => some (xL k α β)
  | .cst q => some (.cst q)
  | .add a b => (rtSigLN r k α β a).bind fun a' ↦ (rtSigLN r k α β b).map fun b' ↦ .add a' b'
  | .mul a b => (rtSigLN r k α β a).bind fun a' ↦ (rtSigLN r k α β b).map fun b' ↦ .mul a' b'
  | .neg a => (rtSigLN r k α β a).map .neg
  | .inv a => (rtSigLN r k α β a).map .inv
  | .root j a => if j = k ∧ a = r then some .x else (rtSigLN r k α β a).map (.root j)
  | .exp a => (rtSigLN r k α β a).map .exp
  | .log a => (rtSigLN r k α β a).map .log
  | .atan a => (rtSigLN r k α β a).map .atan

/-- The same on an expression with sines and cosines. -/
def rtSigTLN (r : UE) (k : ℕ) (α β : ℚ) : UT → Option UT
  | .u e => (rtSigLN r k α β e).map .u
  | .add a b => (rtSigTLN r k α β a).bind fun a' ↦ (rtSigTLN r k α β b).map fun b' ↦ .add a' b'
  | .mul a b => (rtSigTLN r k α β a).bind fun a' ↦ (rtSigTLN r k α β b).map fun b' ↦ .mul a' b'
  | .neg a => (rtSigTLN r k α β a).map .neg
  | .inv a => (rtSigTLN r k α β a).map .inv
  | .sinK j => some (.sinK j)
  | .cosK j => some (.cosK j)


lemma rtSigLN_root_some {r : UE} {α β : ℚ} {k j : ℕ} {a a' : UE} (hj : ¬(j = k ∧ a = r))
    (ha : rtSigLN r k α β a = some a') : rtSigLN r k α β (.root j a) = some (.root j a') := by
  unfold rtSigLN
  split_ifs
  simp [ha]

/-- The nodes of the image are images of nodes other than `root(x, k)`. -/
lemma rtSigLN_nodes (r : UE) (k : ℕ) (α β : ℚ) : ∀ (m m' : UE), rtSigLN r k α β m = some m' →
    ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, n ≠ .root k r ∧ rtSigLN r k α β n = some n'
  | .x, m', h, n', hn => by
    obtain rfl := Option.some.inj h
    rw [xL_nodes] at hn
    cases hn
  | .cst q, m', h, n', hn => by
    obtain rfl := Option.some.inj h
    cases hn
  | .add a b, m', h, n', hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := rtSigLN_nodes r k α β a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := rtSigLN_nodes r k α β b b' hb n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .mul a b, m', h, n', hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := rtSigLN_nodes r k α β a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := rtSigLN_nodes r k α β b b' hb n' hn
      exact ⟨n, List.mem_append_right _ h1, h2⟩
  | .neg a, m', h, n', hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigLN_nodes r k α β a a' ha n' hn
  | .inv a, m', h, n', hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigLN_nodes r k α β a a' ha n' hn
  | .root j a, m', h, n', hn => by
    simp only [rtSigLN] at h
    split_ifs at h with hj
    · obtain rfl := Option.some.inj h
      cases hn
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := rtSigLN_nodes r k α β a a' ha n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl),
          fun h0 ↦ hj (UE.root.inj h0), rtSigLN_root_some hj ha⟩
  | .exp a, m', h, n', hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := rtSigLN_nodes r k α β a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp,
        by simp [rtSigLN, ha]⟩
  | .log a, m', h, n', hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := rtSigLN_nodes r k α β a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp,
        by simp [rtSigLN, ha]⟩
  | .atan a, m', h, n', hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨n, h1, h2⟩ := rtSigLN_nodes r k α β a a' ha n' hn
      exact ⟨n, List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton.mp hn]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simp,
        by simp [rtSigLN, ha]⟩

/-- The nodes other than `root(x, k)` have images among the nodes of the image. -/
lemma rtSigLN_nodes_fwd (r : UE) (k : ℕ) (α β : ℚ) (hr : r.nodes = []) : ∀ (m m' : UE), rtSigLN r k α β m = some m' →
    ∀ n ∈ m.nodes, n = .root k r ∨ ∃ n', rtSigLN r k α β n = some n' ∧ n' ∈ m'.nodes
  | .x, _, _, n, hn => by cases hn
  | .cst q, _, _, n, hn => by cases hn
  | .add a b, m', h, n, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · exact (rtSigLN_nodes_fwd r k α β hr a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_left _ h2⟩
    · exact (rtSigLN_nodes_fwd r k α β hr b b' hb n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_right _ h2⟩
  | .mul a b, m', h, n, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · exact (rtSigLN_nodes_fwd r k α β hr a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_left _ h2⟩
    · exact (rtSigLN_nodes_fwd r k α β hr b b' hb n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_right _ h2⟩
  | .neg a, m', h, n, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigLN_nodes_fwd r k α β hr a a' ha n hn
  | .inv a, m', h, n, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigLN_nodes_fwd r k α β hr a a' ha n hn
  | .root j a, m', h, n, hn => by
    simp only [rtSigLN] at h
    split_ifs at h with hj
    · obtain ⟨rfl, rfl⟩ := hj
      left
      simpa [UE.nodes, hr] using hn
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_append.mp hn with hn | hn
      · exact (rtSigLN_nodes_fwd r k α β hr a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
          ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact Or.inr ⟨_, rtSigLN_root_some hj ha,
          List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  | .exp a, m', h, n, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · exact (rtSigLN_nodes_fwd r k α β hr a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact Or.inr ⟨_, by simp [rtSigLN, ha], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  | .log a, m', h, n, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · exact (rtSigLN_nodes_fwd r k α β hr a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact Or.inr ⟨_, by simp [rtSigLN, ha], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  | .atan a, m', h, n, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_append.mp hn with hn | hn
    · exact (rtSigLN_nodes_fwd r k α β hr a a' ha n hn).imp id fun ⟨n', h1, h2⟩ ↦
        ⟨n', h1, List.mem_append_left _ h2⟩
    · rw [List.mem_singleton.mp hn]
      exact Or.inr ⟨_, by simp [rtSigLN, ha], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩

/-! The shape of a preimage. -/

lemma rtSigLN_pw_ne {k : ℕ} {α β : ℚ} {m' : UE} (_hk : 0 < k) (h : xL k α β = m') :
    (∀ j a, m' ≠ .root j a) ∧ (∀ a, m' ≠ .exp a) ∧ (∀ a, m' ≠ .log a) ∧ (∀ a, m' ≠ .atan a) ∧
      (∀ q, m' ≠ .cst q) := by
  subst h
  simp [xL]

lemma rtSigLN_root {r : UE} {α β : ℚ} {k j : ℕ} (hk : 0 < k) {m a' : UE} (h : rtSigLN r k α β m = some (.root j a')) :
    ∃ a, m = .root j a ∧ rtSigLN r k α β a = some a' ∧ ¬(j = k ∧ a = r) := by
  cases m with
  | x => exact absurd rfl ((rtSigLN_pw_ne hk (Option.some.inj h)).1 j a')
  | root i a =>
    simp only [rtSigLN] at h
    split_ifs at h with hi
    · cases h
    · obtain ⟨a'', ha, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := UE.root.inj h
      exact ⟨a, rfl, ha, hi⟩
  | add a b =>
    simp only [rtSigLN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [rtSigLN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | _ => simp [rtSigLN] at h

lemma rtSigLN_exp {r : UE} {α β : ℚ} {k : ℕ} (hk : 0 < k) {m a' : UE} (h : rtSigLN r k α β m = some (.exp a')) :
    ∃ a, m = .exp a ∧ rtSigLN r k α β a = some a' := by
  cases m with
  | x => exact absurd rfl ((rtSigLN_pw_ne hk (Option.some.inj h)).2.1 a')
  | root i a =>
    simp only [rtSigLN] at h
    split_ifs at h <;> simp at h
  | exp a =>
    simp only [rtSigLN] at h
    obtain ⟨a'', ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := UE.exp.inj h
    exact ⟨a, rfl, ha⟩
  | add a b =>
    simp only [rtSigLN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [rtSigLN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | _ => simp [rtSigLN] at h

lemma rtSigLN_log {r : UE} {α β : ℚ} {k : ℕ} (hk : 0 < k) {m a' : UE} (h : rtSigLN r k α β m = some (.log a')) :
    ∃ a, m = .log a ∧ rtSigLN r k α β a = some a' := by
  cases m with
  | x => exact absurd rfl ((rtSigLN_pw_ne hk (Option.some.inj h)).2.2.1 a')
  | root i a =>
    simp only [rtSigLN] at h
    split_ifs at h <;> simp at h
  | log a =>
    simp only [rtSigLN] at h
    obtain ⟨a'', ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := UE.log.inj h
    exact ⟨a, rfl, ha⟩
  | add a b =>
    simp only [rtSigLN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [rtSigLN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | _ => simp [rtSigLN] at h

lemma rtSigLN_atan {r : UE} {α β : ℚ} {k : ℕ} (hk : 0 < k) {m a' : UE} (h : rtSigLN r k α β m = some (.atan a')) :
    ∃ a, m = .atan a ∧ rtSigLN r k α β a = some a' := by
  cases m with
  | x => exact absurd rfl ((rtSigLN_pw_ne hk (Option.some.inj h)).2.2.2.1 a')
  | root i a =>
    simp only [rtSigLN] at h
    split_ifs at h <;> simp at h
  | atan a =>
    simp only [rtSigLN] at h
    obtain ⟨a'', ha, h⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := UE.atan.inj h
    exact ⟨a, rfl, ha⟩
  | add a b =>
    simp only [rtSigLN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [rtSigLN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | _ => simp [rtSigLN] at h

lemma rtSigLN_cst {r : UE} {α β : ℚ} {k : ℕ} (hk : 0 < k) {m : UE} {q : ℚ} (h : rtSigLN r k α β m = some (.cst q)) :
    m = .cst q := by
  cases m with
  | x => exact absurd rfl ((rtSigLN_pw_ne hk (Option.some.inj h)).2.2.2.2 q)
  | cst r =>
    obtain rfl := UE.cst.inj (Option.some.inj h)
    rfl
  | root i a =>
    simp only [rtSigLN] at h
    split_ifs at h <;> simp at h
  | add a b =>
    simp only [rtSigLN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | mul a b =>
    simp only [rtSigLN] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  | _ => simp [rtSigLN] at h

/-- The parts without sine and cosine are read by `rtSigLN`. -/
lemma rtSigTLN_core (r : UE) (k : ℕ) (α β : ℚ) : ∀ (e e' : UT), rtSigTLN r k α β e = some e' →
    rtSigLN r k α β e.core = some e'.core
  | .u m, e', h => by
    simp only [rtSigTLN] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hm
  | .add a b, e', h => by
    simp only [rtSigTLN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UT.core, rtSigLN, rtSigTLN_core r k α β a a' ha, rtSigTLN_core r k α β b b' hb]
  | .mul a b, e', h => by
    simp only [rtSigTLN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [UT.core, rtSigLN, rtSigTLN_core r k α β a a' ha, rtSigTLN_core r k α β b b' hb]
  | .neg a, e', h => by
    simp only [rtSigTLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigTLN_core r k α β a a' ha
  | .inv a, e', h => by
    simp only [rtSigTLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigTLN_core r k α β a a' ha
  | .sinK j, e', h => by
    obtain rfl := Option.some.inj h
    rfl
  | .cosK j, e', h => by
    obtain rfl := Option.some.inj h
    rfl

section Val

variable {E : Type*} [Field E] [CharZero E] (r : UE) (k : ℕ) (α β : ℚ) (x w : E) (ρ ρ' : UE → E)

lemma rtSigLN_val (hα : α ≠ 0) (hw : w ^ k = (α : E) * x + β) (hρ : ρ (.root k r) = w) :
    ∀ (m m' : UE), rtSigLN r k α β m = some m' →
      (∀ n ∈ m.nodes, n ≠ .root k r → ∀ n', rtSigLN r k α β n = some n' → ρ' n' = ρ n) →
      UE.val w ρ' m' = UE.val x ρ m
  | .x, m', h, _ => by
    obtain rfl := Option.some.inj h
    simp only [xL, UE.val, val_pw, hw]
    have hα' : (α : E) ≠ 0 := Rat.cast_ne_zero.mpr hα
    push_cast
    field_simp
    ring
  | .cst q, m', h, _ => by
    obtain rfl := Option.some.inj h
    rfl
  | .add a b, m', h, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val,
      rtSigLN_val hα hw hρ a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigLN_val hα hw hρ b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a b, m', h, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val,
      rtSigLN_val hα hw hρ a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigLN_val hα hw hρ b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .neg a, m', h, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSigLN_val hα hw hρ a a' ha hn]
  | .inv a, m', h, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UE.val, rtSigLN_val hα hw hρ a a' ha hn]
  | .root j a, m', h, hn => by
    simp only [rtSigLN] at h
    split_ifs at h with hj
    · obtain rfl := Option.some.inj h
      obtain ⟨rfl, rfl⟩ := hj
      exact hρ.symm
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        (fun h0 ↦ hj (UE.root.inj h0)) _ (rtSigLN_root_some hj ha)
  | .exp a, m', h, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp) _
      (by simp [rtSigLN, ha])
  | .log a, m', h, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp) _
      (by simp [rtSigLN, ha])
  | .atan a, m', h, hn => by
    simp only [rtSigLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hn _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (by simp) _
      (by simp [rtSigLN, ha])

lemma rtSigTLN_val (S C : E) (hα : α ≠ 0) (hw : w ^ k = (α : E) * x + β)
    (hρ : ρ (.root k r) = w) :
    ∀ (e e' : UT), rtSigTLN r k α β e = some e' →
      (∀ n ∈ e.core.nodes, n ≠ .root k r → ∀ n', rtSigLN r k α β n = some n' → ρ' n' = ρ n) →
      e'.val w ρ' S C = e.val x ρ S C
  | .u m, e', h, hn => by
    simp only [rtSigTLN] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact rtSigLN_val r k α β x w ρ ρ' hα hw hρ m m' hm hn
  | .add a b, e', h, hn => by
    simp only [rtSigTLN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val,
      rtSigTLN_val S C hα hw hρ a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigTLN_val S C hα hw hρ b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .mul a b, e', h, hn => by
    simp only [rtSigTLN] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val,
      rtSigTLN_val S C hα hw hρ a a' ha fun n h1 ↦ hn n (List.mem_append_left _ h1),
      rtSigTLN_val S C hα hw hρ b b' hb fun n h1 ↦ hn n (List.mem_append_right _ h1)]
  | .neg a, e', h, hn => by
    simp only [rtSigTLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigTLN_val S C hα hw hρ a a' ha hn]
  | .inv a, e', h, hn => by
    simp only [rtSigTLN] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [UT.val, rtSigTLN_val S C hα hw hρ a a' ha hn]
  | .sinK j, e', h, _ => by
    obtain rfl := Option.some.inj h
    rfl
  | .cosK j, e', h, _ => by
    obtain rfl := Option.some.inj h
    rfl

end Val

/-- The values of the new nodes: those of their (unique) preimage among the nodes `ns`. -/
noncomputable def rtRhoL {E : Type*} [Field E] (r : UE) (k : ℕ) (α β : ℚ) (ns : List UE) (ρ : UE → E) (n' : UE) :
    E :=
  match ns.find? (fun n ↦ decide (n ≠ .root k r ∧ rtSigLN r k α β n = some n')) with
  | some n => ρ n
  | none => 0

lemma rtRhoL_spec {E : Type*} [Field E] (r : UE) (k : ℕ) (α β : ℚ) (ns : List UE) (ρ : UE → E)
    (hinj : ∀ n ∈ ns, ∀ m ∈ ns, n ≠ .root k r → m ≠ .root k r →
      rtSigLN r k α β n = rtSigLN r k α β m → n = m) :
    ∀ n ∈ ns, n ≠ .root k r → ∀ n', rtSigLN r k α β n = some n' → rtRhoL r k α β ns ρ n' = ρ n := by
  intro n hn hnr n' hsn
  unfold rtRhoL
  have hfind : (ns.find? fun m ↦ decide (m ≠ .root k r ∧ rtSigLN r k α β m = some n')).isSome := by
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
def rtOKL (r : UE) (k : ℕ) (α β : ℚ) (ns : List UE) : Bool :=
  decide (0 < k) && decide (UE.root k r ∈ ns) &&
    ns.all fun n ↦ ns.all fun m ↦
      decide (n ≠ .root k r → m ≠ .root k r → rtSigLN r k α β n = rtSigLN r k α β m → n = m)

/-- The factor `dx/dw = k w^{k−1}`. -/
def rtFacL (k : ℕ) (α : ℚ) : UE := .mul (.cst (k / α)) (pw .x (k - 1))

/-- **The decision with `w = root(x, k)` as the variable**, other nodes carried along, by a
decision function `D` of expressions with sines and cosines. -/
def tDecideRtLG (D : UE → UT → Option Bool) (r : UE) (k : ℕ) (α β : ℚ) (b : UE) (e : UT) : Option Bool :=
  (rtSigLN r k α β b).bind fun b' ↦
    (rtSigTLN r k α β e).bind fun e' ↦
      if rtOKL r k α β (e.shadow b).nodes then D b' (UT.mul (.u (rtFacL k α)) e') else none

set_option maxHeartbeats 3200000 in
-- the same field, the derivation rescaled
/-- **`tDecideRtLG` is correct** for a decision function `D` correct in the shape of
`tDecide_spec`. -/
theorem tDecideRtLG_spec (D : UE → UT → Option Bool)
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
    (r : UE) (k : ℕ) (α β : ℚ) (b : UE) (e : UT) (ans : Bool)
    (h : tDecideRtLG D r k α β b e = some ans) (hlin : linOf r = some (β, α))
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  classical
  unfold tDecideRtLG at h
  obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hchk
  simp only [rtOKL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hk, hroot⟩, hinj⟩ := hchk
  obtain ⟨w, hwd⟩ : ∃ w : E, w = ρ (.root k r) := ⟨_, rfl⟩
  have hα : α ≠ 0 := by
    unfold linOf at hlin
    split at hlin
    · split_ifs at hlin with hα'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hlin)
      exact hα'
    · cases hlin
  have hα' : (α : E) ≠ 0 := Rat.cast_ne_zero.mpr hα
  have hr0 : r.nodes = [] := linOf_nodes hlin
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
  -- the values of the new nodes
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : UE → E, ρ' = rtRhoL r k α β (e.shadow b).nodes ρ := ⟨_, rfl⟩
  have hρn : ∀ n ∈ (e.shadow b).nodes, n ≠ .root k r → ∀ n', rtSigLN r k α β n = some n' →
      ρ' n' = ρ n := by
    rw [hρ']
    exact rtRhoL_spec r k α β _ ρ hinj
  have hvsub : ∀ m : UE, (∀ s ∈ m.nodes, s ∈ (e.shadow b).nodes) → ∀ m',
      rtSigLN r k α β m = some m' → UE.val w ρ' m' = UE.val x ρ m := fun m hm m' hs ↦
    rtSigLN_val r k α β x w ρ ρ' hα hw hwd.symm m m' hs fun n hn ↦ hρn n (hm n hn)
  have hvb : UE.val w ρ' b' = UE.val x ρ b :=
    hvsub b (fun s hs ↦ List.mem_append_left _ hs) b' hb'
  have hve : e'.val w ρ' S C = e.val x ρ S C :=
    rtSigTLN_val r k α β x w ρ ρ' S C hα hw hwd.symm e e' he' fun n hn ↦
      hρn n (List.mem_append_right _ hn)
  have harg : ∀ (f : UE → UE) (a : UE), (∀ s ∈ a.nodes, s ∈ (f a).nodes) →
      f a ∈ (e.shadow b).nodes →
      ∀ s ∈ a.nodes, s ∈ (e.shadow b).nodes := fun f a hf hn s hs ↦
    nodes_sub _ _ hn s (hf s hs)
  -- the reading of the shadow
  have hsig : rtSigLN r k α β (e.shadow b) = some (e'.shadow b') := by
    simp [UT.shadow, rtSigLN, hb', rtSigTLN_core r k α β e e' he']
  obtain ⟨e'', he''⟩ : ∃ e'' : UT, e'' = UT.mul (.u (rtFacL k α)) e' := ⟨_, rfl⟩
  rw [← he''] at h
  have hsh : (e''.shadow b').nodes = (e'.shadow b').nodes := by
    rw [he'']
    simp [UT.shadow, UT.core, UE.nodes, rtFacL, pw_x_nodes]
  have hback : ∀ n' ∈ (e''.shadow b').nodes,
      ∃ n ∈ (e.shadow b).nodes, n ≠ .root k r ∧ rtSigLN r k α β n = some n' :=
    fun n' hn' ↦ by
      rw [hsh] at hn'
      exact rtSigLN_nodes r k α β _ _ hsig n' hn'
  have hR' : @Realizes E _ _ (rescale dE c) w ρ' (e''.shadow b') := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun j a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun q hn hq P hP ↦ ?_⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀, -⟩ := rtSigLN_root hk hsn
      rw [hρn _ hn hnr _ hsn, hvsub a (harg (UE.root j) a
        (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀]
      exact hRr j a hn
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigLN_exp hk hsn
      have hv := hvsub a (harg UE.exp a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRe a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigLN_log hk hsn
      have hv := hvsub a (harg UE.log a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRl a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigLN_atan hk hsn
      have hv := hvsub a (harg UE.atan a (fun s hs ↦ List.mem_append_left _ hs) hn) a' ha₀
      rw [hρn _ hn hnr _ hsn, hv, hd, hd]
      obtain ⟨h1, h2⟩ := hRa a hn
      exact ⟨by rw [h1]; ring, h2⟩
    · obtain ⟨n, hn, hnr, hsn⟩ := hback _ hn
      obtain ⟨a, rfl, ha₀⟩ := rtSigLN_log hk hsn
      obtain rfl := rtSigLN_cst hk ha₀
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
      · have hxe : x = (w ^ k - β) / α := by
          rw [hw]
          field_simp
          ring
        rcases hv with rfl | rfl | rfl
        · rw [hxe]
          exact div_mem (sub_mem (pow_mem hwM k) (SubfieldClass.ratCast_mem _ β))
            (SubfieldClass.ratCast_mem _ α)
        · exact subset_adjoin Kc _ (Or.inl (by simp))
        · exact subset_adjoin Kc _ (Or.inl (by simp))
      · by_cases hnr : n = .root k r
        · rw [hnr, ← hwd]
          exact hwM
        · obtain ⟨n', hsn, hn'⟩ := (rtSigLN_nodes_fwd r k α β hr0 _ _ hsig n hn).resolve_left hnr
          rw [← hρn n hn hnr n' hsn]
          exact subset_adjoin Kc _ (Or.inr ⟨n', by rw [hsh]; exact hn', rfl⟩))
  have hval : e''.val w ρ' S C = c * e.val x ρ S C := by
    rw [he'']
    simp only [UT.val, UE.val, rtFacL, val_pw, hve, hc]
  rw [hval] at key
  rw [key]
  exact hasElementaryIntegral_rescale_iff dE c _ hc0


/-- `tDecideRtLG` with `tDecide`, then `tDecideEP`, on the root `root(r, k)` of a linear `r`. -/
def tDecideRtLN (k : ℕ) (r : UE) (b : UE) (e : UT) : Option Bool :=
  (linOf r).bind fun (βα : ℚ × ℚ) ↦ tDecideRtLG tDecideTE r k βα.2 βα.1 b e

/-- **`tDecideRtLN` is correct**: in every differential field generated over its constants by
`x` (`x′ = 1`), `S`, `C` with `S′ = b′ C`, `C′ = −b′ S`, `S² + C² = 1` and the values of the
nodes. -/
theorem tDecideRtLN_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (k : ℕ) (r : UE) (b : UE) (e : UT) (ans : Bool) (h : tDecideRtLN k r b e = some ans)
    (hC : ∀ c : Kc, c′ = 0)
    (x : E) (ρ : UE → E) (S C : E) (hx : x′ = 1) (hR : Realizes x ρ (e.shadow b))
    (hS : S′ = (UE.val x ρ b)′ * C) (hCd : C′ = -((UE.val x ρ b)′ * S))
    (hSC : S ^ 2 + C ^ 2 = 1)
    (hG : ∀ z : E, z ∈ adjoin Kc (({x, S, C} : Set E) ∪ ρ '' {s | s ∈ (e.shadow b).nodes})) :
    ans = true ↔ HasElementaryIntegral (e.val x ρ S C) := by
  unfold tDecideRtLN at h
  obtain ⟨⟨β, α⟩, hlin, h⟩ := Option.bind_eq_some_iff.mp h
  exact tDecideRtLG_spec tDecideTE
    (fun b₀ e₀ ans h _ _ _ _ _ _ _ _ _ _ hC' x' ρ' S' C' hx' hR' hS' hC'' hSC' hG' ↦
      tDecideTE_spec b₀ e₀ ans h hC' x' ρ' S' C' hx' hR' hS' hC'' hSC' hG')
    r k α β b e ans h hlin hC x ρ S C hx hR hS hCd hSC hG

end Uni
