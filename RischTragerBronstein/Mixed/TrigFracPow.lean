import RischTragerBronstein.Mixed.TrigSinSub
import RischTragerBronstein.Mixed.LinRadMob
import RischTragerBronstein.Mixed.ConstFactor

/-!
# Fractional powers of `sin(a x + b)`, `cos(a x + b)`: the graded reading in `U`

`TrigSinSub.parV` reads a trigonometric expression in `U = sin(a x + b)` (or `cos`), tracking the
parity in the complementary function `V` (`V² = 1 − U²`), and `sinCosRead` answers when the
expression is odd in `V` (`g(U) V dx = ± g(U) dU / a`). This file generalizes the parity to a
grading by the powers of a root `r` of `V`:

* `gradV b q e = some (j, g)` means `val e = r ^ j · val_U g`, where `r ^ q = V` (`r = V` when
  `q = 1`; `r` the value of the node `root(V, q)` of the expression when `q ≥ 2`), so that
  `r ^ (2 q) = 1 − U²`; products add the degrees (reduced by `r ^ (2 q) = 1 − U²`), inverses
  negate them, sums need equal degrees;
* with `dx = dU / (± a V) = dU / (± a r ^ q)`, the integrand in `U` is
  `± a⁻¹ g(U) r ^ (j − q)`, and `r ^ s` is the power `s / gcd(s, 2 q)` of the root of order
  `2 q / gcd(s, 2 q)` of `1 − U²` (`fracE0`): one radical of `1 − u²` beside the nodes of `g`.

So `cos(x)^(1/3)` is read as `−u^(1/3)/√(1 − u²)` in `u = cos x` (`q = 1`, degree `0`), and
`cos(x)^(7/3)/√(2 sin x + 2)` as `(1 − u²)/((1 − u²)^(1/3) √(2 u + 2))` in `u = sin x` (`q = 3`,
degree `7`). The decision in `u` is the one of any `UOK` decider (`fracPowG_spec`): the field of
the expression is the field of the reading with `r` (a root of `1 − U²`) and `a x` (an
arctangent of `± U / V`) adjoined, two steps of `subG_spec`, under the derivation rescaled by
`(± a V)⁻¹` (`hasElementaryIntegral_rescale_iff`).
-/

open Polynomial Differential IntermediateField

set_option linter.unusedSectionVars false

namespace Uni

namespace TE

/-- The complementary function of `U`: `cos` for `U = sin` (`b = true`), `sin` for `U = cos`. -/
def vAtom (b : Bool) : TE := if b then .cos else .sin

lemma vAtom_nodes (b : Bool) : (vAtom b).nodes = [] := by cases b <;> rfl

/-- The power `z ^ k` as a product. -/
def powUE (z : UE) : ℕ → UE
  | 0 => .cst 1
  | k + 1 => .mul z (powUE z k)

lemma powUE_val {E : Type*} [Field E] (x : E) (ρ : UE → E) (z : UE) :
    ∀ k : ℕ, UE.val x ρ (powUE z k) = UE.val x ρ z ^ k
  | 0 => by simp [powUE, UE.val]
  | k + 1 => by simp only [powUE, UE.val, powUE_val x ρ z k, pow_succ]; ring

lemma powUE_nodes (z : UE) : ∀ (k : ℕ) (n : UE), n ∈ (powUE z k).nodes → n ∈ z.nodes
  | 0, n, hn => by simp [powUE, UE.nodes] at hn
  | k + 1, n, hn => by
    simp only [powUE, UE.nodes, List.mem_append] at hn
    rcases hn with hn | hn
    · exact hn
    · exact powUE_nodes z k n hn

/-- **The graded reading in `U = sin(a x + b)` (`b = true`) or `U = cos(a x + b)` (`b = false`)**:
`some (j, u)` means `val e = r ^ j · val_U u`, where `r ^ q` is the complementary function `V`
(`r ^ (2 q) = 1 − U²`) and, for `q ≥ 2`, `r` is the value of the node `root(V, q)`. -/
def gradV (b : Bool) (q : ℕ) : TE → Option (ℕ × UE)
  | .x => none
  | .cst c => some (0, .cst c)
  | .sin => if b then some (0, .x) else some (q, .cst 1)
  | .cos => if b then some (q, .cst 1) else some (0, .x)
  | .neg a =>
    match gradV b q a with
    | some (ja, ua) => some (ja, .neg ua)
    | none => none
  | .add a c =>
    match gradV b q a with
    | some (ja, ua) =>
      match gradV b q c with
      | some (jc, uc) => if ja = jc then some (ja, .add ua uc) else none
      | none => none
    | none => none
  | .mul a c =>
    match gradV b q a with
    | some (ja, ua) =>
      match gradV b q c with
      | some (jc, uc) =>
        if ja + jc < 2 * q then some (ja + jc, .mul ua uc)
        else some (ja + jc - 2 * q, .mul oneMinusSqU (.mul ua uc))
      | none => none
    | none => none
  | .inv a =>
    match gradV b q a with
    | some (ja, ua) =>
      if ja = 0 then some (0, .inv ua)
      else if ja ≤ 2 * q then some (2 * q - ja, .inv (.mul oneMinusSqU ua)) else none
    | none => none
  | .root n a =>
    if n = q ∧ 2 ≤ q ∧ a = vAtom b then some (1, .cst 1)
    else
      match gradV b q a with
      | some (ja, ua) => if ja = 0 then some (0, .root n ua) else none
      | none => none
  | .exp a =>
    match gradV b q a with
    | some (ja, ua) => if ja = 0 then some (0, .exp ua) else none
    | none => none
  | .log a =>
    match gradV b q a with
    | some (ja, ua) => if ja = 0 then some (0, .log ua) else none
    | none => none
  | .atan a =>
    match gradV b q a with
    | some (ja, ua) => if ja = 0 then some (0, .atan ua) else none
    | none => none

lemma gradV_nodes (b : Bool) (q : ℕ) : ∀ (m : TE) (j : ℕ) (m' : UE), gradV b q m = some (j, m') →
    ∀ n' ∈ m'.nodes, ∃ n ∈ m.nodes, gradV b q n = some (0, n')
  | .x, _, _, h, _, _ => by simp [gradV] at h
  | .cst _, _, _, h, _, hn => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [UE.nodes] at hn
  | .sin, _, _, h, _, hn => by
    cases b <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h) <;> simp [UE.nodes] at hn
  | .cos, _, _, h, _, hn => by
    cases b <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h) <;> simp [UE.nodes] at hn
  | .neg a, j, m', h, n', hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact gradV_nodes b q a ja ua hga n' hn
  | .add a c, j, m', h, n', hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    rcases hgc : gradV b q c with _ | ⟨jc, uc⟩
    · simp [gradV, hga, hgc] at h
    simp only [gradV, hga, hgc] at h
    by_cases hj : ja = jc
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradV_nodes b q a ja ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := gradV_nodes b q c jc uc hgc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    · rw [if_neg hj] at h; cases h
  | .mul a c, j, m', h, n', hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    rcases hgc : gradV b q c with _ | ⟨jc, uc⟩
    · simp [gradV, hga, hgc] at h
    simp only [gradV, hga, hgc] at h
    have key : ∀ n' : UE, n' ∈ ua.nodes ∨ n' ∈ uc.nodes →
        ∃ n ∈ (TE.mul a c).nodes, gradV b q n = some (0, n') := by
      intro n' hn
      rcases hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradV_nodes b q a ja ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · obtain ⟨n, h1, h2⟩ := gradV_nodes b q c jc uc hgc n' hn
        exact ⟨n, List.mem_append_right _ h1, h2⟩
    by_cases hj : ja + jc < 2 * q
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact key n' (List.mem_append.mp hn)
    · rw [if_neg hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [UE.nodes, oneMinusSqU_nodes, List.nil_append] at hn
      exact key n' (List.mem_append.mp hn)
  | .inv a, j, m', h, n', hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact gradV_nodes b q a ja ua hga n' hn
    · rw [if_neg hj] at h
      by_cases hj2 : ja ≤ 2 * q
      · rw [if_pos hj2] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [UE.nodes, oneMinusSqU_nodes, List.nil_append] at hn
        exact gradV_nodes b q a ja ua hga n' hn
      · rw [if_neg hj2] at h; cases h
  | .root k a, j, m', h, n', hn => by
    simp only [gradV] at h
    by_cases hsp : k = q ∧ 2 ≤ q ∧ a = vAtom b
    · rw [if_pos hsp] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [UE.nodes] at hn
    rw [if_neg hsp] at h
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [hga] at h
    simp only [hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradV_nodes b q a 0 ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.root k a, by simp [TE.nodes], by simp [gradV, hsp, hga]⟩
    · rw [if_neg hj] at h; cases h
  | .exp a, j, m', h, n', hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradV_nodes b q a 0 ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.exp a, by simp [TE.nodes], by simp [gradV, hga]⟩
    · rw [if_neg hj] at h; cases h
  | .log a, j, m', h, n', hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradV_nodes b q a 0 ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.log a, by simp [TE.nodes], by simp [gradV, hga]⟩
    · rw [if_neg hj] at h; cases h
  | .atan a, j, m', h, n', hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨n, h1, h2⟩ := gradV_nodes b q a 0 ua hga n' hn
        exact ⟨n, List.mem_append_left _ h1, h2⟩
      · rw [List.mem_singleton.mp hn]
        exact ⟨.atan a, by simp [TE.nodes], by simp [gradV, hga]⟩
    · rw [if_neg hj] at h; cases h

lemma gradV_nodes_fwd (b : Bool) (q : ℕ) :
    ∀ (m : TE) (j : ℕ) (m' : UE), gradV b q m = some (j, m') →
    ∀ n ∈ m.nodes, (n = .root q (vAtom b) ∧ 2 ≤ q) ∨
      ∃ n', gradV b q n = some (0, n') ∧ n' ∈ m'.nodes
  | .x, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .cst _, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .sin, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .cos, _, _, _, n, hn => by simp [TE.nodes] at hn
  | .neg a, j, m', h, n, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact gradV_nodes_fwd b q a ja ua hga n hn
  | .add a c, j, m', h, n, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    rcases hgc : gradV b q c with _ | ⟨jc, uc⟩
    · simp [gradV, hga, hgc] at h
    simp only [gradV, hga, hgc] at h
    by_cases hj : ja = jc
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradV_nodes_fwd b q a ja ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_left _ h2⟩
      · rcases gradV_nodes_fwd b q c jc uc hgc n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_right _ h2⟩
    · rw [if_neg hj] at h; cases h
  | .mul a c, j, m', h, n, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    rcases hgc : gradV b q c with _ | ⟨jc, uc⟩
    · simp [gradV, hga, hgc] at h
    simp only [gradV, hga, hgc] at h
    have key : (n = .root q (vAtom b) ∧ 2 ≤ q) ∨
        ∃ n', gradV b q n = some (0, n') ∧ (n' ∈ ua.nodes ∨ n' ∈ uc.nodes) := by
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradV_nodes_fwd b q a ja ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, Or.inl h2⟩
      · rcases gradV_nodes_fwd b q c jc uc hgc n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, Or.inr h2⟩
    rcases key with h0 | ⟨n', h1, h2⟩
    · exact Or.inl h0
    by_cases hj : ja + jc < 2 * q
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact Or.inr ⟨n', h1, List.mem_append.mpr h2⟩
    · rw [if_neg hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine Or.inr ⟨n', h1, ?_⟩
      simp only [UE.nodes, oneMinusSqU_nodes, List.nil_append]
      exact List.mem_append.mpr h2
  | .inv a, j, m', h, n, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact gradV_nodes_fwd b q a ja ua hga n hn
    · rw [if_neg hj] at h
      by_cases hj2 : ja ≤ 2 * q
      · rw [if_pos hj2] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rcases gradV_nodes_fwd b q a ja ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · refine Or.inr ⟨n', h1, ?_⟩
          simp only [UE.nodes, oneMinusSqU_nodes, List.nil_append]
          exact h2
      · rw [if_neg hj2] at h; cases h
  | .root k a, j, m', h, n, hn => by
    simp only [gradV] at h
    by_cases hsp : k = q ∧ 2 ≤ q ∧ a = vAtom b
    · obtain ⟨hk, hq2, ha⟩ := hsp
      simp only [TE.nodes, ha, vAtom_nodes, List.nil_append, List.mem_singleton] at hn
      exact Or.inl ⟨by rw [hn, hk], hq2⟩
    rw [if_neg hsp] at h
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [hga] at h
    simp only [hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradV_nodes_fwd b q a 0 ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact Or.inr ⟨.root k ua, by simp [gradV, hsp, hga], by simp [UE.nodes]⟩
    · rw [if_neg hj] at h; cases h
  | .exp a, j, m', h, n, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradV_nodes_fwd b q a 0 ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact Or.inr ⟨.exp ua, by simp [gradV, hga], by simp [UE.nodes]⟩
    · rw [if_neg hj] at h; cases h
  | .log a, j, m', h, n, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradV_nodes_fwd b q a 0 ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact Or.inr ⟨.log ua, by simp [gradV, hga], by simp [UE.nodes]⟩
    · rw [if_neg hj] at h; cases h
  | .atan a, j, m', h, n, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_append.mp hn with hn | hn
      · rcases gradV_nodes_fwd b q a 0 ua hga n hn with h0 | ⟨n', h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨n', h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton.mp hn]
        exact Or.inr ⟨.atan ua, by simp [gradV, hga], by simp [UE.nodes]⟩
    · rw [if_neg hj] at h; cases h

/-- The shape of a reading of degree `0`. -/
lemma gradV_node {b : Bool} {q : ℕ} (hq : 0 < q) {m : TE} {m' : UE}
    (h : gradV b q m = some (0, m')) :
    (∀ c : ℚ, m' = .cst c → m = .cst c) ∧
    (∀ k a', m' = .root k a' → ∃ a, m = .root k a ∧ gradV b q a = some (0, a')) ∧
    (∀ a', m' = .exp a' → ∃ a, m = .exp a ∧ gradV b q a = some (0, a')) ∧
    (∀ a', m' = .log a' → ∃ a, m = .log a ∧ gradV b q a = some (0, a')) ∧
    (∀ a', m' = .atan a' → ∃ a, m = .atan a ∧ gradV b q a = some (0, a')) := by
  cases m with
  | x => simp [gradV] at h
  | cst c0 =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      try cases hc
    rfl
  | sin =>
    cases b
    · obtain ⟨hq0, _⟩ := Prod.mk.inj (Option.some.inj h); omega
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
  | cos =>
    cases b
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
    · obtain ⟨hq0, _⟩ := Prod.mk.inj (Option.some.inj h); omega
  | neg a =>
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
      cases hc
  | add a c =>
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    rcases hgc : gradV b q c with _ | ⟨jc, uc⟩
    · simp [gradV, hga, hgc] at h
    simp only [gradV, hga, hgc] at h
    by_cases hj : ja = jc
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
    · rw [if_neg hj] at h; cases h
  | mul a c =>
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    rcases hgc : gradV b q c with _ | ⟨jc, uc⟩
    · simp [gradV, hga, hgc] at h
    simp only [gradV, hga, hgc] at h
    by_cases hj : ja + jc < 2 * q
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
    · rw [if_neg hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
  | inv a =>
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        cases hc
    · rw [if_neg hj] at h
      by_cases hj2 : ja ≤ 2 * q
      · rw [if_pos hj2] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
          cases hc
      · rw [if_neg hj2] at h; cases h
  | root k a =>
    simp only [gradV] at h
    by_cases hsp : k = q ∧ 2 ≤ q ∧ a = vAtom b
    · rw [if_pos hsp] at h
      obtain ⟨h10, _⟩ := Prod.mk.inj (Option.some.inj h); omega
    rw [if_neg hsp] at h
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [hga] at h
    simp only [hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun k' a' hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        try cases hc
      exact ⟨_, rfl, hga⟩
    · rw [if_neg hj] at h; cases h
  | exp a =>
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun a' hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        try cases hc
      exact ⟨_, rfl, hga⟩
    · rw [if_neg hj] at h; cases h
  | log a =>
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun a' hc ↦ ?_, fun _ hc ↦ ?_⟩ <;>
        try cases hc
      exact ⟨_, rfl, hga⟩
    · rw [if_neg hj] at h; cases h
  | atan a =>
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨fun c hc ↦ ?_, fun _ _ hc ↦ ?_, fun _ hc ↦ ?_, fun _ hc ↦ ?_, fun a' hc ↦ ?_⟩ <;>
        try cases hc
      exact ⟨_, rfl, hga⟩
    · rw [if_neg hj] at h; cases h

/-- **The value of a graded reading**: `val e = r ^ j · val_U u`. -/
lemma gradV_val {E : Type*} [Field E] [CharZero E] (x S C : E) (ρ : TE → E) (ρ' : UE → E)
    (b : Bool) (q : ℕ) (r : E) (hr0 : r ≠ 0)
    (hr2 : r ^ (2 * q) = 1 + -((if b then S else C) * (if b then S else C)))
    (hrq : r ^ q = (if b then C else S))
    (hsp : 2 ≤ q → ρ (.root q (vAtom b)) = r) :
    ∀ (m : TE) (j : ℕ) (m' : UE), gradV b q m = some (j, m') →
      (∀ n ∈ m.nodes, ∀ n', gradV b q n = some (0, n') → ρ' n' = ρ n) →
      TE.val x S C ρ m = r ^ j * UE.val (if b then S else C) ρ' m'
  | .x, _, _, h, _ => by simp [gradV] at h
  | .cst c, _, _, h, _ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [TE.val, UE.val]
  | .sin, _, _, h, _ => by
    cases b
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [TE.val, UE.val, hrq]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [TE.val, UE.val]
  | .cos, _, _, h, _ => by
    cases b
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [TE.val, UE.val]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [TE.val, UE.val, hrq]
  | .neg a, j, m', h, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [TE.val, UE.val, gradV_val x S C ρ ρ' b q r hr0 hr2 hrq hsp a ja ua hga hn, mul_neg]
  | .add a c, j, m', h, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    rcases hgc : gradV b q c with _ | ⟨jc, uc⟩
    · simp [gradV, hga, hgc] at h
    simp only [gradV, hga, hgc] at h
    by_cases hj : ja = jc
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val,
        gradV_val x S C ρ ρ' b q r hr0 hr2 hrq hsp a ja ua hga
          fun n h1 ↦ hn n (List.mem_append_left _ h1),
        gradV_val x S C ρ ρ' b q r hr0 hr2 hrq hsp c ja uc hgc
          fun n h1 ↦ hn n (List.mem_append_right _ h1)]
      ring
    · rw [if_neg hj] at h; cases h
  | .mul a c, j, m', h, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    rcases hgc : gradV b q c with _ | ⟨jc, uc⟩
    · simp [gradV, hga, hgc] at h
    simp only [gradV, hga, hgc] at h
    have iha := gradV_val x S C ρ ρ' b q r hr0 hr2 hrq hsp a ja ua hga
      fun n h1 ↦ hn n (List.mem_append_left _ h1)
    have ihc := gradV_val x S C ρ ρ' b q r hr0 hr2 hrq hsp c jc uc hgc
      fun n h1 ↦ hn n (List.mem_append_right _ h1)
    have h1v : UE.val (if b then S else C) ρ' oneMinusSqU = r ^ (2 * q) := by
      simp only [oneMinusSqU, UE.val, Rat.cast_one]; exact hr2.symm
    by_cases hj : ja + jc < 2 * q
    · rw [if_pos hj] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, iha, ihc]
      ring
    · rw [if_neg hj] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, iha, ihc, h1v]
      have hpw : r ^ ja * r ^ jc = r ^ (ja + jc - 2 * q) * r ^ (2 * q) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination
        (UE.val (if b then S else C) ρ' ua * UE.val (if b then S else C) ρ' uc) * hpw
  | .inv a, j, m', h, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    have iha := gradV_val x S C ρ ρ' b q r hr0 hr2 hrq hsp a ja ua hga hn
    have h1v : UE.val (if b then S else C) ρ' oneMinusSqU = r ^ (2 * q) := by
      simp only [oneMinusSqU, UE.val, Rat.cast_one]; exact hr2.symm
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, iha, pow_zero, one_mul]
    · rw [if_neg hj] at h
      by_cases hj2 : ja ≤ 2 * q
      · rw [if_pos hj2] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [TE.val, UE.val, iha, h1v]
        have hpw : r ^ (2 * q) = r ^ (2 * q - ja) * r ^ ja := by
          rw [← pow_add]; congr 1; omega
        have h1 : r ^ (2 * q - ja) ≠ 0 := pow_ne_zero _ hr0
        have h2 : r ^ ja ≠ 0 := pow_ne_zero _ hr0
        rw [hpw]
        by_cases hu : UE.val (if b then S else C) ρ' ua = 0
        · simp [hu]
        · rw [mul_inv, mul_inv, mul_inv]
          field_simp
      · rw [if_neg hj2] at h; cases h
  | .root k a, j, m', h, hn => by
    simp only [gradV] at h
    by_cases hsp' : k = q ∧ 2 ≤ q ∧ a = vAtom b
    · rw [if_pos hsp'] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, hsp'.1, hsp'.2.2, hsp hsp'.2.1, pow_one, Rat.cast_one, mul_one]
    rw [if_neg hsp'] at h
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [hga] at h
    simp only [hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, pow_zero, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [gradV, hsp', hga])).symm
    · rw [if_neg hj] at h; cases h
  | .exp a, j, m', h, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, pow_zero, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [gradV, hga])).symm
    · rw [if_neg hj] at h; cases h
  | .log a, j, m', h, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, pow_zero, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [gradV, hga])).symm
    · rw [if_neg hj] at h; cases h
  | .atan a, j, m', h, hn => by
    rcases hga : gradV b q a with _ | ⟨ja, ua⟩
    · simp [gradV, hga] at h
    simp only [gradV, hga] at h
    by_cases hj : ja = 0
    · rw [if_pos hj] at h
      subst hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [TE.val, UE.val, pow_zero, one_mul]
      exact (hn _ (by simp [TE.nodes]) _ (by simp [gradV, hga])).symm
    · rw [if_neg hj] at h; cases h

end TE

open TE

/-- The order `k` of a node `root(1 − u², k)` with `k ∣ 2 q` (realized by `r ^ (2 q / k)`). -/
def zOrd (q : ℕ) : UE → Option ℕ
  | .root k a => if a = oneMinusSqU ∧ k ∣ 2 * q then some k else none
  | _ => none

lemma zOrd_some {q : ℕ} {n : UE} {k : ℕ} (h : zOrd q n = some k) :
    n = .root k oneMinusSqU ∧ k ∣ 2 * q := by
  cases n with
  | root k' a =>
    simp only [zOrd] at h
    by_cases hc : a = oneMinusSqU ∧ k' ∣ 2 * q
    · rw [if_pos hc] at h
      obtain rfl := Option.some.inj h
      exact ⟨by rw [hc.1], hc.2⟩
    · rw [if_neg hc] at h; cases h
  | _ => simp [zOrd] at h

lemma zOrd_root {q k : ℕ} (hk : k ∣ 2 * q) : zOrd q (.root k oneMinusSqU) = some k := by
  simp [zOrd, hk]

/-- The node of `r ^ gcd(s, 2 q)`: the root of order `2 q / gcd(s, 2 q)` of `1 − u²`. -/
def zNode (q s : ℕ) : UE := .root (2 * q / Nat.gcd s (2 * q)) oneMinusSqU

lemma zNode_nodes (q s : ℕ) : (zNode q s).nodes = [zNode q s] := by
  simp [zNode, UE.nodes, oneMinusSqU_nodes]

/-- **The integrand in `U`**: `± a⁻¹ g(U) r ^ (j − q)`, the power of `r` written with the node
`zNode`. -/
def fracE0 (b : Bool) (q : ℕ) (a : ℚ) (j : ℕ) (g' : UE) : UE :=
  if q ≤ j then
    .mul (.cst (if b then a⁻¹ else -a⁻¹))
      (.mul g' (powUE (zNode q (j - q)) ((j - q) / Nat.gcd (j - q) (2 * q))))
  else
    .mul (.cst (if b then a⁻¹ else -a⁻¹))
      (.mul g' (.inv (powUE (zNode q (q - j)) ((q - j) / Nat.gcd (q - j) (2 * q)))))

lemma fracE0_nodes (b : Bool) (q : ℕ) (a : ℚ) (j : ℕ) (g' : UE) :
    ∀ n' ∈ (fracE0 b q a j g').nodes, n' ∈ g'.nodes ∨ ∃ s, n' = zNode q s := by
  intro n' hn
  unfold fracE0 at hn
  by_cases hj : q ≤ j
  · rw [if_pos hj] at hn
    simp only [UE.nodes, List.nil_append, List.mem_append] at hn
    rcases hn with hn | hn
    · exact Or.inl hn
    · have := powUE_nodes _ _ _ hn
      rw [zNode_nodes, List.mem_singleton] at this
      exact Or.inr ⟨_, this⟩
  · rw [if_neg hj] at hn
    simp only [UE.nodes, List.nil_append, List.mem_append] at hn
    rcases hn with hn | hn
    · exact Or.inl hn
    · have := powUE_nodes _ _ _ hn
      rw [zNode_nodes, List.mem_singleton] at this
      exact Or.inr ⟨_, this⟩

lemma fracE0_nodes_g (b : Bool) (q : ℕ) (a : ℚ) (j : ℕ) (g' : UE) :
    ∀ n' ∈ g'.nodes, n' ∈ (fracE0 b q a j g').nodes := by
  intro n' hn
  unfold fracE0
  by_cases hj : q ≤ j
  · rw [if_pos hj]
    simp only [UE.nodes, List.nil_append, List.mem_append]
    exact Or.inl hn
  · rw [if_neg hj]
    simp only [UE.nodes, List.nil_append, List.mem_append]
    exact Or.inl hn

lemma fracE0_val {E : Type*} [Field E] [CharZero E] (b : Bool) (q : ℕ) (a : ℚ) (j : ℕ) (g' : UE)
    (U r : E) (ρ' : UE → E) (hr0 : r ≠ 0)
    (hz : ∀ s : ℕ, ρ' (zNode q s) = r ^ Nat.gcd s (2 * q)) :
    UE.val U ρ' (fracE0 b q a j g') =
      ((if b then a⁻¹ else -a⁻¹ : ℚ) : E) * (UE.val U ρ' g' * r ^ j * (r ^ q)⁻¹) := by
  have hzv : ∀ s : ℕ, UE.val U ρ' (powUE (zNode q s) (s / Nat.gcd s (2 * q))) = r ^ s := by
    intro s
    rw [powUE_val, show UE.val U ρ' (zNode q s) = ρ' (zNode q s) from rfl, hz s, ← pow_mul,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left s (2 * q))]
  have hq0 : r ^ q ≠ 0 := pow_ne_zero _ hr0
  unfold fracE0
  by_cases hj : q ≤ j
  · rw [if_pos hj]
    simp only [UE.val, hzv]
    have hpw : r ^ (j - q) = r ^ j * (r ^ q)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hq0, ← pow_add]; congr 1; omega
    rw [hpw]; ring
  · rw [if_neg hj]
    simp only [UE.val, hzv]
    have hpw : (r ^ (q - j))⁻¹ = r ^ j * (r ^ q)⁻¹ := by
      have h3 : r ^ (q - j) * r ^ j = r ^ q := by rw [← pow_add]; congr 1; omega
      have h4 : r ^ (q - j) ≠ 0 := pow_ne_zero _ hr0
      rw [← h3]; field_simp
    rw [hpw]; ring

/-- The expression with the node `root(1 − u², 2 q)` (the value of `r`) added, with the
factor `0`. -/
def fracShadow (q : ℕ) (e₀ : UE) : UE := .add e₀ (.mul (.cst 0) (.root (2 * q) oneMinusSqU))

lemma fracShadow_nodes (q : ℕ) (e₀ : UE) (n : UE) :
    n ∈ (fracShadow q e₀).nodes ↔ n ∈ e₀.nodes ∨ n = .root (2 * q) oneMinusSqU := by
  simp [fracShadow, UE.nodes, oneMinusSqU_nodes]

/-- Node realization for `gradV`: the roots of `1 − u²` of order dividing `2 q` by the powers of
`r`, the other nodes by the nodes of `e` they read. -/
noncomputable def fracRho {E : Type*} [Field E] (b : Bool) (q : ℕ) (e : TE) (r : E) (ρ : TE → E)
    (n' : UE) : E :=
  match zOrd q n' with
  | some k => r ^ (2 * q / k)
  | none =>
    match e.nodes.find? (fun n ↦ decide (gradV b q n = some (0, n'))) with
    | some n => ρ n
    | none => 0

/-- Validity checks of the graded reading: `a ≠ 0`, `q ≥ 1`, the node `root(V, q)` present when
`q ≥ 2`, injectivity on the nodes, no node read as a root of `1 − u²` of order dividing `2 q`,
positive root orders. -/
def fracOK (b : Bool) (q : ℕ) (a : ℚ) (e : TE) (e₀ : UE) : Bool :=
  (a != 0) && decide (0 < q) &&
    (decide (q = 1) || decide (TE.root q (vAtom b) ∈ e.nodes)) &&
    e.nodes.all (fun n ↦ e.nodes.all fun m ↦
      decide (gradV b q n = gradV b q m) → decide (n = m)) &&
    e.nodes.all (fun n ↦ decide (((gradV b q n).bind fun p ↦
      if p.1 = 0 then zOrd q p.2 else none) = none)) &&
    rootsPos e₀ && rootsPos (fracShadow q e₀)

/-- **The substituted `UE`** for `u = sin(a x + b)` (`b = true`) or `u = cos(a x + b)`
(`b = false`), with the root `r` of order `q` of the complementary function. -/
def fracRead (b : Bool) (q : ℕ) (a : ℚ) (e : TE) : Option UE :=
  match gradV b q e with
  | some (j, g') =>
    if fracOK b q a e (fracE0 b q a j g') then some (fracE0 b q a j g') else none
  | none => none

/-- Decision by the graded reading. -/
def fracPowG (D : UE → Option Bool) (b : Bool) (q : ℕ) (a : ℚ) (e : TE) : Option Bool :=
  (fracRead b q a e).bind D

section Proofs

variable {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
  [dE : Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]

set_option maxHeartbeats 6400000 in
-- rescaled derivation and five realization clauses
/-- Core setup of the graded reading: the rescaled derivation `δ = ((±a) V)⁻¹ d/dx`, the
realization of `fracShadow q e₀` in `(E, δ)`, and its value. -/
private lemma fracRead_core (b : Bool) (q : ℕ) (a : ℚ) (e : TE) (e₀ : UE)
    (hr : fracRead b q a e = some e₀)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) :
    ∃ (U V r φ : E) (ρ' : UE → E),
      a ≠ 0 ∧ 0 < q ∧ U = (if b then S else C) ∧ V = (if b then C else S) ∧
      V ≠ 0 ∧ r ^ q = V ∧ φ ≠ 0 ∧
      rootsPos e₀ = true ∧ rootsPos (fracShadow q e₀) = true ∧
      (rescale dE φ).deriv U = 1 ∧
      (∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E)) ∧
      @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) ∧
      @UE.Realizes E _ _ (rescale dE φ) U ρ' (fracShadow q e₀) ∧
      UE.val U ρ' (fracShadow q e₀) = φ * TE.val x S C ρ e ∧
      ρ' (.root (2 * q) oneMinusSqU) = r ∧
      (∀ n ∈ e.nodes, ρ n = r ∨ ∃ n' ∈ (fracShadow q e₀).nodes, ρ' n' = ρ n) ∧
      (rescale dE φ).deriv ((a : E) * x) =
        (rescale dE φ).deriv (((if b then 1 else -1 : ℚ) : E) * U * V⁻¹) /
          (1 + (((if b then 1 else -1 : ℚ) : E) * U * V⁻¹) ^ 2) ∧
      1 + (((if b then 1 else -1 : ℚ) : E) * U * V⁻¹) ^ 2 ≠ 0 := by
  classical
  unfold fracRead at hr
  rcases hpv : gradV b q e with _ | ⟨j, g'⟩
  · rw [hpv] at hr; cases hr
  simp only [hpv] at hr
  have hok : fracOK b q a e (fracE0 b q a j g') = true := by
    by_contra hnot
    rw [if_neg hnot] at hr; cases hr
  rw [if_pos hok] at hr
  obtain rfl := Option.some.inj hr
  set e₀ : UE := fracE0 b q a j g' with he₀
  simp only [fracOK, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨ha0, hq0⟩, hspn⟩, hinj⟩, hnat⟩, hroots0⟩, hroots1⟩ := hok
  have haE0 : (a : E) ≠ 0 := Rat.cast_ne_zero.mpr ha0
  set U : E := if b then S else C with hU
  set V : E := if b then C else S with hV
  set τ : ℚ := if b then 1 else -1 with hτ
  set σ : ℚ := if b then a else -a with hσ
  have hττ : (τ : E) * τ = 1 := by rw [hτ]; cases b <;> norm_num
  have hτ0 : (τ : E) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hττ; exact zero_ne_one hττ
  have hσ_eq : (σ : E) = (τ : E) * (a : E) := by
    rw [hσ, hτ]; cases b <;> simp
  have hσ0 : (σ : E) ≠ 0 := by rw [hσ_eq]; exact mul_ne_zero hτ0 haE0
  have hU' : U′ = (σ : E) * V := by
    rw [hU, hV, hσ]; cases b <;> simp [hS, hCd]
  have hV' : V′ = -((σ : E) * U) := by
    rw [hU, hV, hσ]; cases b <;> simp [hS, hCd]
  have hUV : U ^ 2 + V ^ 2 = 1 := by
    rw [hU, hV]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linear_combination hSC
  have hV0 : V ≠ 0 := by
    intro h0
    have hU0 : U = 0 := by
      have : (σ : E) * U = 0 := by rw [← neg_eq_zero, ← hV', h0, map_zero]
      exact (mul_eq_zero.mp this).resolve_left hσ0
    rw [hU0, h0] at hUV; norm_num at hUV
  set φ : E := ((σ : E) * V)⁻¹ with hφ
  have hφ0 : φ ≠ 0 := by rw [hφ]; exact inv_ne_zero (mul_ne_zero hσ0 hV0)
  have hd : ∀ z : E, (rescale dE φ).deriv z = φ * z′ := fun _ ↦ rfl
  have hDA : @DifferentialAlgebra Kc E _ _ _ _ (rescale dE φ) :=
    @DifferentialAlgebra.mk Kc E _ _ _ _ (rescale dE φ) (fun k ↦ by
      change φ * dE.deriv (algebraMap Kc E k) = algebraMap Kc E (k′)
      rw [deriv_algebraMap k, hC k, map_zero, mul_zero])
  have hconst' : ∀ z : E, (rescale dE φ).deriv z = 0 → z ∈ Set.range (algebraMap Kc E) :=
    fun z hz ↦ hconst z ((mul_eq_zero.mp hz).resolve_left hφ0)
  have hDU : (rescale dE φ).deriv U = 1 := by rw [hd, hU', hφ]; field_simp
  set qq : E := (τ : E) * U * V⁻¹ with hqq
  have h1q : 1 + qq ^ 2 = (V ^ 2)⁻¹ := by
    rw [hqq]; field_simp; linear_combination (U ^ 2) * hττ + hUV
  have h1q0 : 1 + qq ^ 2 ≠ 0 := by rw [h1q]; exact inv_ne_zero (pow_ne_zero 2 hV0)
  have hτ' : ((τ : ℚ) : E)′ = 0 := by rw [hτ]; cases b <;> simp
  have ha' : ((a : ℚ) : E)′ = 0 := Differential.deriv_ratCast_L a
  have hdq : qq′ = (a : E) * (V ^ 2)⁻¹ := by
    have : qq′ = (τ : E) * σ * (U ^ 2 + V ^ 2) / V ^ 2 := by
      rw [hqq, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv, hτ', hU', hV']
      simp only [smul_eq_mul]; field_simp; ring
    rw [this, hσ_eq, hUV]
    have hτa : (τ : E) * ((τ : E) * (a : E)) = (a : E) := by
      calc (τ : E) * ((τ : E) * (a : E)) = ((τ : E) * τ) * (a : E) := by ring
        _ = (a : E) := by rw [hττ, one_mul]
    rw [hτa]; field_simp
  have hatan : (rescale dE φ).deriv ((a : E) * x) =
      (rescale dE φ).deriv qq / (1 + qq ^ 2) := by
    have hax : ((a : E) * x)′ = (a : E) := by
      rw [Derivation.leibniz, ha', hx]; simp
    rw [hd, hd, hax, hdq, h1q]; field_simp
  -- the root `r` of `V`
  set r : E := if 2 ≤ q then ρ (.root q (vAtom b)) else V with hr
  have hspR : 2 ≤ q → ρ (.root q (vAtom b)) = r := fun h2 ↦ by rw [hr, if_pos h2]
  have hrq : r ^ q = V := by
    by_cases h2 : 2 ≤ q
    · have hmem : TE.root q (vAtom b) ∈ e.nodes := by
        rcases hspn with h1 | h1
        · omega
        · exact h1
      have := hR.1 q (vAtom b) hmem
      rw [hr, if_pos h2, this, hV]
      cases b <;> rfl
    · have hq1 : q = 1 := by omega
      rw [hr, if_neg h2, hq1, pow_one]
  have hr0 : r ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp hq0)] at hrq; exact hV0 hrq.symm
  have hr2 : r ^ (2 * q) = 1 + -(U * U) := by
    rw [mul_comm, pow_mul, hrq]; linear_combination hUV
  set ρ' : UE → E := fracRho b q e r ρ with hρ'
  have hρ'z : ∀ k : ℕ, k ∣ 2 * q → ρ' (.root k oneMinusSqU) = r ^ (2 * q / k) := by
    intro k hk
    simp only [hρ', fracRho, zOrd_root hk]
  have hρ'w : ρ' (.root (2 * q) oneMinusSqU) = r := by
    rw [hρ'z _ dvd_rfl, Nat.div_self (by omega), pow_one]
  have h2q0 : 2 * q ≠ 0 := by omega
  have hρ'zn : ∀ s : ℕ, ρ' (zNode q s) = r ^ Nat.gcd s (2 * q) := by
    intro s
    have hd1 : 2 * q / Nat.gcd s (2 * q) ∣ 2 * q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    rw [zNode, hρ'z _ hd1, Nat.div_div_self (Nat.gcd_dvd_right _ _) h2q0]
  have hρ'n : ∀ n ∈ e.nodes, ∀ n', gradV b q n = some (0, n') → ρ' n' = ρ n := by
    intro n hn n' hsn
    have hz : zOrd q n' = none := by
      have := hnat n hn
      rw [hsn] at this
      simpa using this
    have hfind : (e.nodes.find? fun m ↦ decide (gradV b q m = some (0, n'))).isSome := by
      rw [List.find?_isSome]; exact ⟨n, hn, by simp [hsn]⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hfind
    have hmm := List.mem_of_find?_eq_some hm
    have hsm : gradV b q m = some (0, n') := by simpa using List.find?_some hm
    have hmn : m = n := hinj m hmm n hn (by rw [hsm, hsn])
    simp only [hρ', fracRho, hz, hm, hmn]
  have hvsub : ∀ m : TE, (∀ s ∈ m.nodes, s ∈ e.nodes) → ∀ jm m', gradV b q m = some (jm, m') →
      TE.val x S C ρ m = r ^ jm * UE.val U ρ' m' := fun m hm jm m' hs ↦
    gradV_val x S C ρ ρ' b q r hr0 hr2 hrq hspR m jm m' hs
      fun n hn n' hsn ↦ hρ'n n (hm n hn) n' hsn
  have harg : ∀ (f : TE → TE) (m : TE), (∀ s ∈ m.nodes, s ∈ (f m).nodes) → f m ∈ e.nodes →
      ∀ s ∈ m.nodes, s ∈ e.nodes := fun f m hf hn s hs ↦ TE.nodes_sub e _ hn s (hf s hs)
  have hσ_inv : ((if b then a⁻¹ else -a⁻¹ : ℚ) : E) = (σ : E)⁻¹ := by
    rw [hσ]; cases b <;> simp [inv_neg]
  have hval0 : UE.val U ρ' e₀ = φ * TE.val x S C ρ e := by
    rw [he₀, fracE0_val b q a j g' U r ρ' hr0 hρ'zn, hσ_inv,
      hvsub e (fun _ hs ↦ hs) j g' hpv, hφ, hrq]
    field_simp
  have hval1 : UE.val U ρ' (fracShadow q e₀) = φ * TE.val x S C ρ e := by
    simp only [fracShadow, UE.val, Rat.cast_zero, zero_mul, add_zero, hval0]
  have hcls : ∀ n' ∈ (fracShadow q e₀).nodes,
      (∃ k, k ∣ 2 * q ∧ n' = .root k oneMinusSqU) ∨
        ∃ n ∈ e.nodes, gradV b q n = some (0, n') := by
    intro n' hn'
    rcases (fracShadow_nodes q e₀ n').mp hn' with h1 | h1
    · rcases fracE0_nodes b q a j g' n' h1 with h2 | ⟨s, h2⟩
      · exact Or.inr (gradV_nodes b q e j g' hpv n' h2)
      · exact Or.inl ⟨_, Nat.div_dvd_of_dvd (Nat.gcd_dvd_right s (2 * q)), h2⟩
    · exact Or.inl ⟨_, dvd_rfl, h1⟩
  have hR₁ : @UE.Realizes E _ _ (rescale dE φ) U ρ' (fracShadow q e₀) := by
    obtain ⟨hRr, hRe, hRl, hRa, hRt⟩ := hR
    refine ⟨fun k a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_, fun a' hn ↦ ?_,
      fun c hn hcq P hP ↦ ?_⟩
    · rcases hcls _ hn with ⟨k₀, hk₀, h0⟩ | ⟨n, hn, hsn⟩
      · simp only [UE.root.injEq] at h0
        obtain ⟨rfl, rfl⟩ := h0
        rw [hρ'z k hk₀, ← pow_mul, Nat.div_mul_cancel hk₀, hr2]
        simp only [oneMinusSqU, UE.val, Rat.cast_one]
      · obtain ⟨m, rfl, hm₀⟩ := (gradV_node hq0 hsn).2.1 k a' rfl
        have hv := hvsub m (harg (TE.root k) m
          (fun s hs ↦ List.mem_append_left _ hs) hn) 0 a' hm₀
        rw [pow_zero, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv]; exact hRr k m hn
    · rcases hcls _ hn with ⟨k₀, hk₀, h0⟩ | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨m, rfl, hm₀⟩ := (gradV_node hq0 hsn).2.2.1 a' rfl
        have hv := hvsub m (harg TE.exp m (fun s hs ↦ List.mem_append_left _ hs) hn) 0 a' hm₀
        rw [pow_zero, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRe m hn; exact ⟨by rw [h1]; ring, h2⟩
    · rcases hcls _ hn with ⟨k₀, hk₀, h0⟩ | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨m, rfl, hm₀⟩ := (gradV_node hq0 hsn).2.2.2.1 a' rfl
        have hv := hvsub m (harg TE.log m (fun s hs ↦ List.mem_append_left _ hs) hn) 0 a' hm₀
        rw [pow_zero, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRl m hn; exact ⟨by rw [h1]; ring, h2⟩
    · rcases hcls _ hn with ⟨k₀, hk₀, h0⟩ | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨m, rfl, hm₀⟩ := (gradV_node hq0 hsn).2.2.2.2 a' rfl
        have hv := hvsub m (harg TE.atan m (fun s hs ↦ List.mem_append_left _ hs) hn) 0 a' hm₀
        rw [pow_zero, one_mul] at hv
        rw [hρ'n _ hn _ hsn, ← hv, hd, hd]
        obtain ⟨h1, h2⟩ := hRa m hn; exact ⟨by rw [h1]; ring, h2⟩
    · rcases hcls _ hn with ⟨k₀, hk₀, h0⟩ | ⟨n, hn, hsn⟩
      · cases h0
      · obtain ⟨m, rfl, hm₀⟩ := (gradV_node hq0 hsn).2.2.2.1 _ rfl
        obtain rfl := (gradV_node hq0 hm₀).1 c rfl
        rw [hρ'n _ hn _ hsn]; exact hRt c hn hcq P hP
  refine ⟨U, V, r, φ, ρ', ha0, hq0, rfl, rfl, hV0, hrq, hφ0, hroots0, hroots1, hDU,
    hconst', hDA, hR₁, hval1, hρ'w, fun n hn ↦ ?_, hatan, h1q0⟩
  rcases gradV_nodes_fwd b q e j g' hpv n hn with ⟨rfl, h2⟩ | ⟨n', hsn, hn'⟩
  · exact Or.inl (hspR h2)
  · exact Or.inr ⟨n', (fracShadow_nodes q e₀ n').mpr (Or.inl (fracE0_nodes_g b q a j g' n' hn')),
      hρ'n n hn n' hsn⟩

set_option maxHeartbeats 6400000 in
-- two subfield steps (root and arctangent) under the rescaled derivation
/-- **`fracPowG` is unconditionally correct** (`ans = true ↔ HasElementaryIntegral`) in every
differential field generated over its constants by `x` (`x′ = 1`), `S`, `C` with `S′ = a C`,
`C′ = −a S`, `S² + C² = 1`, and the values of the nodes: the field of the reading in
`U = S` or `C`, then `r` (a root of order `2 q` of `1 − U²`), then `a x` (an arctangent of
`± U / V`). -/
theorem fracPowG_spec {D : UE → Option Bool} (hD : UOK D) (b : Bool) (q : ℕ) (a : ℚ) (e : TE)
    (ans : Bool) (h : fracPowG D b q a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) := by
  classical
  obtain ⟨e₀, hr, hans⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨U, V, r, φ, ρ', ha0, hq0, hU, hV, hV0, hrq, hφ0, hroots0, hroots1, hDU, hconst',
    hDA, hR₁, hval1, hρ'w, hfwd, hatan, h1q0⟩ :=
    fracRead_core b q a e e₀ hr hC hconst x S C ρ hx hS hCd hSC hR
  set e₁ : UE := fracShadow q e₀ with he₁
  set wN : UE := .root (2 * q) oneMinusSqU with hwN
  have hn1 : ∀ n', n' ∈ e₁.nodes ↔ n' ∈ e₀.nodes ∨ n' = wN := fracShadow_nodes q e₀
  have hD₁ : UOK (fun m ↦ if m = e₁ then some ans else none) := by
    intro m ans' hm K' F' _ _ _ _ _ _ _ _ hC' hc' x' ρ₁ hx' hR' hG'
    dsimp only at hm
    split_ifs at hm with hme; subst hme
    obtain rfl := Option.some.inj hm
    have hv : UE.val x' ρ₁ e₁ = UE.val x' ρ₁ e₀ := by simp [he₁, fracShadow, UE.val]
    rw [hv]
    have hsub0 : ∀ n ∈ e₀.nodes, n ∈ e₁.nodes := fun n hn ↦ (hn1 n).mpr (Or.inl hn)
    have hrt : ρ₁ wN ^ (2 * q) = 1 + -(x' * x') := by
      have := hR'.1 (2 * q) oneMinusSqU ((hn1 wN).mpr (Or.inr rfl))
      rw [hwN, this]
      simp [oneMinusSqU, UE.val]
    have hxM : x' ∈ adjoin K' (insert x' (ρ₁ '' {s | s ∈ e₀.nodes})) :=
      subset_adjoin K' _ (Or.inl rfl)
    refine subG_spec e₀ ans (hD e₀ ans hans) hroots0 hC' hc' x' ρ₁ hx'
      (realizes_mono hsub0 hR') (ρ₁ wN) (1 + -(x' * x'))
      (add_mem (one_mem _) (neg_mem (mul_mem hxM hxM)))
      (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨2 * q, by omega, hrt⟩) (fun z ↦ ?_)
    refine (adjoin_le_iff.mpr ?_) (hG' z)
    rintro w (rfl | ⟨n, hn, rfl⟩)
    · exact subset_adjoin K' _ (Or.inr (Or.inl rfl))
    · rcases (hn1 n).mp hn with hn | rfl
      · exact subset_adjoin K' _ (Or.inr (Or.inr ⟨n, hn, rfl⟩))
      · exact subset_adjoin K' _ (Or.inl rfl)
  set qq : E := ((if b then 1 else -1 : ℚ) : E) * U * V⁻¹ with hqq
  have hrM : r ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) := by
    rw [← hρ'w]; exact subset_adjoin Kc _ (Or.inr ⟨wN, (hn1 _).mpr (Or.inr rfl), rfl⟩)
  have hVM : V ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) := by
    rw [← hrq]; exact pow_mem hrM q
  have hUM : U ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) :=
    subset_adjoin Kc _ (Or.inl rfl)
  have hqM : qq ∈ adjoin Kc (insert U (ρ' '' {s | s ∈ e₁.nodes})) := by
    rw [hqq]
    refine mul_mem (mul_mem ?_ hUM) (inv_mem hVM)
    cases b
    · simp [one_mem]
    · simp [one_mem]
  have key := @subG_spec Kc E _ _ _ _ (rescale dE φ) hDA _ _ e₁ ans
    (hD₁ e₁ ans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)) hroots1 hC hconst' U ρ' hDU hR₁
    ((a : E) * x) qq hqM (Or.inr <| Or.inr <| Or.inl ⟨hatan, h1q0⟩)
    (fun z ↦ by
      refine (adjoin_le_iff.mpr ?_) (hG z)
      set M := adjoin Kc (insert ((a : E) * x) (insert U (ρ' '' {s | s ∈ e₁.nodes})))
      have hwM : (a : E) * x ∈ M := subset_adjoin Kc _ (Or.inl rfl)
      have hU2 : U ∈ M := subset_adjoin Kc _ (Or.inr (Or.inl rfl))
      have hr2M : r ∈ M := by
        rw [← hρ'w]
        exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨wN, (hn1 _).mpr (Or.inr rfl), rfl⟩))
      have hV2 : V ∈ M := by rw [← hrq]; exact pow_mem hr2M q
      intro w hw
      rcases hw with hw | hw | hw | ⟨n, hn, rfl⟩
      · rw [hw]
        have hmem : algebraMap Kc E (a⁻¹ : ℚ) * ((a : E) * x) ∈ M :=
          mul_mem (IntermediateField.algebraMap_mem M (a⁻¹ : ℚ)) hwM
        have hxa : algebraMap Kc E (a⁻¹ : ℚ) * ((a : E) * x) = x := by
          rw [map_ratCast]; push_cast; field_simp [Rat.cast_ne_zero.mpr ha0]
        rwa [hxa] at hmem
      · rw [hw]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hV; rwa [← hV]
        · simp only [↓reduceIte] at hU; rwa [← hU]
      · rw [hw]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hU; rwa [← hU]
        · simp only [↓reduceIte] at hV; rwa [← hV]
      · rcases hfwd n hn with hρr | ⟨n', hn', hρeq⟩
        · change ρ n ∈ M
          rw [hρr]; exact hr2M
        · change ρ n ∈ M
          rw [← hρeq]
          exact subset_adjoin Kc _ (Or.inr (Or.inr ⟨n', hn', rfl⟩)))
  rw [hval1] at key
  exact key.trans (hasElementaryIntegral_rescale_iff dE φ _ hφ0)

end Proofs

/-- The `UE` decider after the graded reading: `linRadMobDecide` (two radicals, one of them
Möbius/linear), `trigSubUD` (`chebDecide`, `bqPartD`, `uDecideKX`, `RSQ.sqRun`), and both behind the
extraction of the constant nodes (`cfRun` with the plan `cfPlan`). -/
def fracPowUD (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) : UE → Option Bool :=
  let base : UE → Option Bool := fun e ↦
    (linRadMobDecide search cert e).orElse fun _ ↦ trigSubUD search cert e
  fun e ↦ (base e).orElse fun _ ↦ if cfHas e then cfRun base (cfPlan e) e else none

theorem fracPowUD_ok (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) :
    UOK (fracPowUD search cert) := by
  have hbase : UOK (fun e ↦
      (linRadMobDecide search cert e).orElse fun _ ↦ trigSubUD search cert e) :=
    UOK.orElse (linRadMobDecide_ok search cert) (trigSubUD_ok search cert)
  have hcf : UOK (fun e ↦ if cfHas e then
      cfRun (fun e ↦ (linRadMobDecide search cert e).orElse fun _ ↦ trigSubUD search cert e)
        (cfPlan e) e else none) := by
    intro e ans h
    dsimp only at h
    split_ifs at h
    exact cfRun_ok _ hbase (cfPlan e) e ans h
  exact UOK.orElse hbase hcf

/-- **The fractional-power decider**: the graded reading in `u = sin(a x + b)` (`b = true`) or
`u = cos(a x + b)` (`b = false`) with the root of order `q` of the complementary function, then
`fracPowUD`. -/
def trigFracPow (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE)) (b : Bool) (q : ℕ) (a : ℚ)
    (e : TE) : Option Bool :=
  fracPowG (fracPowUD search cert) b q a e

/-- **`trigFracPow` is unconditionally correct**, for every search and every certificate
function. -/
theorem trigFracPow_spec {Kc E : Type} [Field Kc] [Field E] [Algebra Kc E] [Differential Kc]
    [Differential E] [DifferentialAlgebra Kc E] [CharZero Kc] [CharZero E]
    (search : UE → (α : Type) → (UCert → Option α) → Option α)
    (cert : UE → Option (ℕ × CPoly ℚ × CPoly ℚ × CPoly ℚ × UE))
    (b : Bool) (q : ℕ) (a : ℚ) (e : TE) (ans : Bool)
    (h : trigFracPow search cert b q a e = some ans)
    (hC : ∀ c : Kc, c′ = 0) (hconst : ∀ z : E, z′ = 0 → z ∈ Set.range (algebraMap Kc E))
    (x S C : E) (ρ : TE → E) (hx : x′ = 1) (hS : S′ = (a : E) * C) (hCd : C′ = -((a : E) * S))
    (hSC : S ^ 2 + C ^ 2 = 1) (hR : TE.Realizes x S C ρ e) (hG : TE.Gen Kc x S C ρ e) :
    ans = true ↔ HasElementaryIntegral (TE.val x S C ρ e) :=
  fracPowG_spec (fracPowUD_ok search cert) b q a e ans h hC hconst x S C ρ hx hS hCd hSC hR hG

end Uni
